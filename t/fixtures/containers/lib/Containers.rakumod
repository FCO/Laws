unit module Containers;
use Laws::Types;

sub pushed(IntList $xs, Int:D $x --> IntList) is export {
    my @a = $xs.List;
    @a.push($x);
    @a.List
}
sub bump-first(IntList $xs where *.elems > 0 --> Int:D) is export {
    my @a = $xs.List;
    @a[0] += 10;
    @a[0]
}
sub counts(IntHash $h, AsciiStr $k --> IntHash) is export {
    my %c = $h;
    %c{$k} = 0 unless %c{$k}:exists;
    %c{$k}++;
    %c
}
sub pop-all(IntList $xs --> Int:D) is export {
    my @a = $xs.List;
    @a.pop;
    @a.elems
}
# a slip shares the Array's element containers: it would see the push
sub aliased(IntList $xs --> IntList) is export {
    my @a = $xs.List;
    my $view = (|@a,);
    @a.push(1);
    $view
}
# element assignment inside an expression (a List parameter: dies)
sub sneaky(IntList $xs where *.elems > 0 --> Int:D) is export { ($xs[0] = 7) + 0 }
sub sneaky-local(IntList $xs --> Int:D) is export { my @a = $xs.List; (@a[0] = 7) + 0 }
sub param-push(IntArray $a --> Int:D) is export { $a.push(1); $a.elems }
