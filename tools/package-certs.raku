#!/usr/bin/env raku
#| Copy the certificates in certs/ into resources/certs/ and list them in
#| META6.json "resources", so that they are installed with the
#| distribution.  zef installs only lib/, bin/ and resources/ (META6
#| resource paths are relative to resources/), so certs/ itself is not
#| installed.  Stale copies (no longer in certs/) are removed.
#| Usage: raku tools/package-certs.raku [--check]
#|   --check: change nothing; exit 1 if resources/certs or META6.json is out of date.
use JSON::Fast;

sub MAIN(Bool :$check = False) {
    my $root = $*PROGRAM.parent.parent;
    my $src = $root.add('certs');
    my $dst = $root.add('resources/certs');
    my @certs = $src.d ?? $src.dir(test => *.ends-with('.rakucert')).sort(*.basename) !! ();
    my %want = @certs.map({ .basename => .slurp });
    my %have = $dst.d ?? $dst.dir(test => *.ends-with('.rakucert')).map({ .basename => .slurp }) !! ();
    my @changed = %want.keys.grep({ (%have{$_} // '') ne %want{$_} }).sort;
    my @stale = %have.keys.grep({ %want{$_}:!exists }).sort;

    my $meta-file = $root.add('META6.json');
    my %meta = from-json($meta-file.slurp);
    my @others = %meta<resources>.grep({ !.starts-with('certs/') });
    my @res = |@others, |%want.keys.sort.map({ "certs/$_" });
    my $meta-changed = @res !eqv %meta<resources>.Array;

    if $check {
        say "out of date: $_" for |@changed, |@stale.map({ "$_ (stale)" });
        say 'out of date: META6.json resources' if $meta-changed;
        exit (@changed || @stale || $meta-changed) ?? 1 !! 0;
    }
    $dst.mkdir;
    $dst.add($_).spurt(%want{$_}) for @changed;
    $dst.add($_).unlink for @stale;
    if $meta-changed {
        %meta<resources> = @res;
        $meta-file.spurt(to-json(%meta, :pretty, :sorted-keys) ~ "\n");
    }
    say "{%want.elems} certificate(s): {@changed.elems} written, {@stale.elems} removed{$meta-changed ?? ', META6.json updated' !! ''}";
}
