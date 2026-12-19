#| A solver as a persistent SMT-LIB 2.6 process (Proc::Async): request /
#| response pairing through print-success, soft and hard timeouts,
#| cancellation, crash and desynchronisation handling.  Composed by the
#| solver adapters, which supply the command line and capabilities.
use SExpression;
use SMT::LIB;
use SMT::Backend;
unit role SMT::Solver::Process does SMT::Backend::Backend;

method argv(--> List) { ... }          #= command line after the executable
method default-path(--> Str) { ... }
method solver-name(--> Str) { ... }

has Str  $.path = self.default-path;
has Real $.grace = 2;          #= seconds beyond a soft timeout before killing
has Proc::Async $!proc;
has Promise $!exited;
has SExpression::Parser $!parser;
has @!queue;                   # nodes received but not yet consumed
has @!waiters;                 # vows waiting for the next node
has Lock $!qlock = Lock.new;
has Lock $!send-lock = Lock.new;
has Str  $!stderr = '';
has Bool $!dead = False;
has Str  $!dead-reason = '';
has Str  $!version;
has SMT::Backend::Status $!dead-status = SMT::Backend::PROCESS-FAILURE;

method alive(--> Bool) { $!proc.defined && !$!dead }
method version(--> Str) { $!version // 'unknown' }

#| Write a command whose response the solver does not print (cvc5 `reset`
#| also resets print-success).
method write-only(Str $text --> SMT::Backend::Reply) {
    $!send-lock.protect: {
        return SMT::Backend::Reply.new(:status($!dead-status), :detail("session discarded: $!dead-reason")) if $!dead;
        my $w = try await $!proc.write(($text ~ "\n").encode);
        return SMT::Backend::Reply.new(:status(SMT::Backend::PROCESS-FAILURE), :detail("write failed: {$!.message}")) if $!;
        SMT::Backend::Reply.new
    }
}
method stderr(--> Str) { $!stderr }

method start() {
    return self if self.alive;
    die SMT::Backend::SessionError.new(:detail("session was discarded: $!dead-reason"), :status($!dead-status)) if $!dead;
    $!parser = SExpression::Parser.new(:dialect(SMT::LIB::DIALECT));
    $!proc = Proc::Async.new($!path, |self.argv, :w);
    $!proc.stdout.tap: -> $chunk { self!on-stdout($chunk) };
    $!proc.stderr.tap: -> $chunk { $!qlock.protect: { $!stderr ~= $chunk } };
    my $started = try $!proc.start;
    without $started {
        $!dead = True; $!dead-reason = "cannot start '$!path': {$!.message}";
        die SMT::Backend::SessionError.new(:detail($!dead-reason), :status(SMT::Backend::PROCESS-FAILURE));
    }
    $!exited = $started.then: -> $p {
        $!qlock.protect: {
            $!dead = True;
            $!dead-reason ||= 'solver process exited' ~ ($p.status ~~ Kept ?? " with code {$p.result.exitcode}" !! '');
            .break($!dead-reason) for @!waiters;
            @!waiters = ();
        }
    };
    # Every command answers: makes request/response pairing unambiguous.
    my $r = self.send(SMT::LIB::SetOption.new(:option<print-success>, :value(True)), :timeout(10));
    die SMT::Backend::SessionError.new(:detail("{self.solver-name} did not acknowledge print-success: {$r.detail}"))
        unless $r.response && $r.response.kind eq 'success';
    my $v = self.send(SMT::LIB::GetInfo.new(:key<version>), :timeout(10));
    $!version = $v.response && $v.response.payload ~~ SExpression::List && $v.response.payload.items[1] ~~ SExpression::String
        ?? $v.response.payload.items[1].value !! 'unknown';
    self
}

method !on-stdout(Str $chunk) {
    my @nodes = try { $!parser.feed($chunk) };
    if $! {
        self!fail("unparseable solver output: {$!.message}", SMT::Backend::ERROR);
        return;
    }
    $!qlock.protect: {
        for @nodes -> $n {
            if @!waiters { @!waiters.shift.keep($n) } else { @!queue.push($n) }
        }
    }
}

method !fail(Str $reason, $status) {
    $!qlock.protect: {
        $!dead = True;
        $!dead-reason ||= $reason;
        $!dead-status = $status;
        .break($reason) for @!waiters;
        @!waiters = ();
    }
    try $!proc.kill(SIGKILL) if $!proc;
}

method !next-node(--> Promise) {
    $!qlock.protect: {
        return Promise.broken($!dead-reason) if $!dead && !@!queue;
        return Promise.kept(@!queue.shift) if @!queue;
        my $p = Promise.new;
        @!waiters.push($p.vow);
        $p
    }
}

method send(SMT::LIB::Command:D $cmd, Real :$timeout --> SMT::Backend::Reply) {
    $!send-lock.protect: {
        return SMT::Backend::Reply.new(:status($!dead-status), :detail("session discarded: $!dead-reason")) if $!dead;
        my $text = $cmd.Str ~ "\n";
        my $w = try await $!proc.write($text.encode);
        return SMT::Backend::Reply.new(:status(SMT::Backend::PROCESS-FAILURE), :detail("write failed: {$!.message}")) if $!;
        my $p = self!next-node;
        my $limit = $timeout.defined ?? $timeout + $!grace !! Inf;
        my $deadline = $limit == Inf ?? Promise.new !! Promise.in($limit);
        await Promise.anyof($p, $deadline);
        if $p.status ~~ Planned {
            # The solver did not answer in time: its state is unknown, discard it.
            self!fail("no response within {$limit}s to {$cmd.Str.substr(0, 60)}", SMT::Backend::TIMEOUT);
            return SMT::Backend::Reply.new(:status(SMT::Backend::TIMEOUT), :detail("hard timeout after {$limit}s; session discarded"));
        }
        if $p.status ~~ Broken {
            my $st = $!dead-status;
            return SMT::Backend::Reply.new(:status($st), :detail(~$p.cause.message));
        }
        my $node = $p.result;
        my $resp = SMT::LIB::parse-response($node, $cmd.response-kind);
        given $resp.kind {
            when 'error'       { return SMT::Backend::Reply.new(:status(SMT::Backend::ERROR), :response($resp), :detail($resp.payload)) }
            when 'unsupported' { return SMT::Backend::Reply.new(:status(SMT::Backend::UNSUPPORTED), :response($resp), :detail("unsupported: {$cmd.Str}")) }
            when 'sat'         { return SMT::Backend::Reply.new(:status(SMT::Backend::SAT), :response($resp)) }
            when 'unsat'       { return SMT::Backend::Reply.new(:status(SMT::Backend::UNSAT), :response($resp)) }
            when 'unknown'     { return SMT::Backend::Reply.new(:status(SMT::Backend::UNKNOWN), :response($resp)) }
        }
        if $cmd.response-kind eq 'none' && $resp.kind ne 'success' {
            # Desynchronised stream: never guess, discard the session.
            self!fail("unexpected response {$node.gist} to {$cmd.Str}", SMT::Backend::ERROR);
            return SMT::Backend::Reply.new(:status(SMT::Backend::ERROR), :response($resp), :detail('protocol desynchronisation; session discarded'));
        }
        if $cmd.response-kind eq 'check-sat' {
            self!fail("unexpected response {$node.gist} to check-sat", SMT::Backend::ERROR);
            return SMT::Backend::Reply.new(:status(SMT::Backend::ERROR), :response($resp), :detail('unexpected check-sat response; session discarded'));
        }
        SMT::Backend::Reply.new(:response($resp))
    }
}

#| Abort: kill the process.  Pending and future requests fail with CANCELLED.
method cancel() {
    self!fail('cancelled', SMT::Backend::CANCELLED);
}

method stop() {
    return unless $!proc.defined;
    unless $!dead {
        try { await $!proc.write("(exit)\n".encode) };
        await Promise.anyof($!exited, Promise.in(2));
    }
    try $!proc.kill(SIGKILL);
    try $!proc.close-stdin;
    $!qlock.protect: { $!dead = True; $!dead-reason ||= 'stopped' };
}
