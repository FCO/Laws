#| Solver-independent backend interface.
use SMT::LIB;
unit module SMT::Backend;

#| Outcome classification for any solver interaction.
enum Status is export <SAT UNSAT UNKNOWN TIMEOUT CANCELLED UNSUPPORTED ERROR PROCESS-FAILURE>;

class SessionError is Exception {
    has Str    $.detail is required;
    has Status $.status = ERROR;
    method message() { "SMT session failure ({$!status}): $!detail" }
}

#| Result of a single exchange with the backend.
class Reply {
    has Status $.status;              #= set for failures and check-sat answers
    has SMT::LIB::Response $.response;
    has Str $.detail = '';
    method ok(--> Bool) { $!status.defined ?? $!status ~~ SAT | UNSAT | UNKNOWN !! True }
}

#| What a backend can do.  Do not assume every backend supports every theory
#| or proof format.
class Capabilities {
    has Str  $.backend is required;
    has Str  $.version = 'unknown';
    has Set  $.theories = set();     #= e.g. Core Ints Reals Arrays UF NIA quantifiers
    has Bool $.incremental = False;  #= push/pop
    has Bool $.models = False;
    has Bool $.unsat-cores = False;
    has Bool $.proofs = False;       #= can emit proof objects
    has Str  $.proof-format = '';    #= e.g. 'z3-native' (not independently checkable here)
    has Bool $.timeouts = False;
    method supports(Str $theory --> Bool) { $theory ∈ $!theories }
    method Hash() {
        %( :$!backend, :$!version, theories => $!theories.keys.sort.List, :$!incremental, :$!models,
           unsat-cores => $!unsat-cores, :$!proofs, proof-format => $!proof-format, :$!timeouts )
    }
}

role Backend is export {
    #| Start the solver (idempotent).
    method start() { ... }
    #| Send one command and wait for its response.  Must never report a
    #| check-sat result after its deadline has passed.
    method send(SMT::LIB::Command:D $cmd, Real :$timeout --> Reply) { ... }
    #| Abort the in-flight request; the session becomes unusable.
    method cancel() { ... }
    method stop() { ... }
    method alive(--> Bool) { ... }
    method capabilities(--> Capabilities) { ... }
    method stderr(--> Str) { '' }
    method identity(--> Str) { ... }   #= e.g. "z3 4.13.0"
}
