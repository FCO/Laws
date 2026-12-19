#| Distribution layer: law libraries and modules of installed distributions.
#|
#| Nothing here loads (runs) a distribution's code.  Sources are read
#| through the repository's Distribution objects (`.content`), exactly as
#| installed (see experiments/m6).  A distribution publishes laws with the
#| META6.json keys
#|     "provides-laws":   { "Unit::Name": "resources/laws/…rakulaw" }
#|     "provides-proofs": { "Unit::Name": "resources/proofs/…rakuproof" }
#|     "laws-evidence":   "resources/laws/EVIDENCE.json"      (optional)
#| and lists those files under "resources" so that zef installs them.
use JSON::Fast;
unit module Laws::Distribution;

#| A law or proof file of a library: its unit name, text and provenance.
class LibraryFile is export {
    has Str $.unit is required;
    has Str $.kind is required;        #= laws | proofs
    has Str $.source is required;
    has Str $.file is required;        #= display name, e.g. Demo:ver<0.1.0>/resources/laws/Demo.rakulaw
    has Str $.dist = '';               #= distribution identity ('' for the Laws standard library)
    has $.evidence;                    #= parsed EVIDENCE.json of the distribution, if any
    has Str $.path = '';               #= absolute path when the file is on disk (standard library)
}

sub dist-identity($meta --> Str) {
    my $s = $meta<name> // '?';
    $s ~= ":ver<{$meta<version>}>" if $meta<version>;
    $s ~= ":auth<{$meta<auth>}>" if $meta<auth>;
    $s
}

sub read-content($dist, Str $path --> Str) {
    my $h = try $dist.content($path);
    return Str unless $h;
    my $text = try $h.open(:r).slurp(:close);
    $text // Str
}

#| Law/proof files of every installed distribution that provides laws, in
#| the repositories of the current $*REPO chain (or the given ones).
our sub installed-law-files(:@repos = $*REPO.repo-chain --> List) is export {
    my @out;
    for @repos.grep(CompUnit::Repository::Installation) -> $repo {
        for $repo.installed -> $d {
            my $meta = $d.meta;
            next unless $meta<provides-laws> || $meta<provides-proofs>;
            my $id = dist-identity($meta);
            my $evidence;
            with $meta<laws-evidence> {
                my $t = read-content($d, $_);
                $evidence = try from-json($t) if $t;
            }
            for ('laws' => $meta<provides-laws>, 'proofs' => $meta<provides-proofs>) -> (:key($kind), :value($map)) {
                next unless $map ~~ Associative;
                for $map.sort(*.key) -> (:key($unit), :value($path)) {
                    my $src = read-content($d, $path) // next;
                    @out.push: LibraryFile.new(:$unit, :$kind, :source($src), :file("$id/$path"), :dist($id), :$evidence);
                }
            }
        }
    }
    @out.List
}

#| Source of an installed module, located with the compiler's own module
#| resolution but without loading it.
our sub installed-module(Str $name, :@repos = $*REPO.repo-chain --> Hash) is export {
    my $spec = CompUnit::DependencySpecification.new(:short-name($name));
    for @repos.grep(CompUnit::Repository::Installation) -> $repo {
        my $cu = try $repo.resolve($spec);
        next unless $cu;
        my $d = $cu.distribution // next;
        my $meta = $d.meta;
        my $path = $meta<provides>{$name};
        $path = $path.keys[0] if $path ~~ Associative;   # installed form: { "lib/X.rakumod" => {file, time} }
        next unless $path;
        my $src = read-content($d, $path) // next;
        return %( source => $src, file => "{dist-identity($meta)}/$path", dist => dist-identity($meta) );
    }
    Hash
}

#| Texts of the certificates installed with distributions (META6
#| "resources" entries certs/*.rakucert), including the standard library's.
#| They are used only as replay hints (Laws::ProofEngine %.hints): reading
#| a certificate never establishes anything.
our sub installed-certificates(:@repos = $*REPO.repo-chain --> List) is export {
    my @out;
    my sub from($d) {
        my $meta = $d.meta;
        for ($meta<resources> // ()).grep({ .starts-with('certs/') && .ends-with('.rakucert') }) -> $r {
            @out.push: $_ with read-content($d, "resources/$r");
        }
    }
    from($_) with $?DISTRIBUTION;
    for @repos.grep(CompUnit::Repository::Installation) -> $repo {
        for $repo.installed -> $d { from($d) }
    }
    @out.List
}
