# Q: after installation into a CompUnit::Repository::Installation, can the
#    verifier find a distribution's law files (resources) and module sources,
#    without loading (running) any of its code?
my $tmp = $*TMPDIR.add("laws-m6-{$*PID}");
my $dist = $tmp.add('dist'); my $repo = $tmp.add('repo');
$dist.add('lib').mkdir; $dist.add('resources/laws').mkdir;
$dist.add('META6.json').spurt: q:to/J/;
{ "name": "Demo", "version": "0.1.0", "auth": "zef:demo", "perl": "6.d",
  "provides": { "Demo": "lib/Demo.rakumod" },
  "resources": [ "laws/Demo.rakulaw" ],
  "provides-laws": { "Demo": "resources/laws/Demo.rakulaw" } }
J
$dist.add('lib/Demo.rakumod').spurt: "unit module Demo;\nsub twice(Int:D \$x --> Int:D) is export \{ \$x * 2 \}\n";
$dist.add('resources/laws/Demo.rakulaw').spurt: "unit laws Demo;\nuse Demo;\nlaw twice-even(Int:D \$x) is export \{ twice(\$x) %% 2 \}\n";
my $cur = CompUnit::Repository::Installation.new(:prefix($repo.absolute));
$cur.install(Distribution::Path.new($dist));
for $cur.installed -> $d {
    say 'dist: ', $d.meta<name>, ' provides-laws: ', $d.meta<provides-laws>.raku;
    say 'resource handle: ', $d.content('resources/laws/Demo.rakulaw').^name;
    say 'law text: ', $d.content('resources/laws/Demo.rakulaw').open.slurp(:close).lines[0];
    say 'module source: ', $d.content('lib/Demo.rakumod').open.slurp(:close).lines[0];
    say 'meta provides: ', $d.meta<provides>.raku;
}
run 'rm', '-rf', $tmp.absolute;
