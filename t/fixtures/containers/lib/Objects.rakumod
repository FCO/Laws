unit module Objects;
use Laws::Types;
class Counter is export {
    has Int:D $.count is rw where * >= 0 = 0;
    has Int:D $.step = 1;
    method next(--> Int:D) { $!count + $!step }
}
class Box is rw is export { has Int:D $.w = 0; has Int:D $.h = 0; method area(--> Int:D) { $!w * $!h } }
sub bumped(Int:D $n where * >= 0 --> Int:D) is export {
    my $c = Counter.new(count => $n);
    $c.count++;
    $c.count += 2;
    $c.count
}
sub resized(Int:D $w, Int:D $h --> Int:D) is export {
    my $b = Box.new;
    $b.w = $w;
    $b.h = $h;
    $b.area
}
sub lowered(Int:D $n --> Int:D) is export {
    my $c = Counter.new;
    $c.count = $n;
    $c.count
}
sub shared(Counter:D $p where { .WHAT === Counter } --> Int:D) is export {
    my $q = $p;
    $q.count = 5;
    $p.count
}
sub copied(Int:D $n where * >= 0 --> Int:D) is export {
    my $c = Counter.new(count => $n);
    my $d = $c;
    $c.count = 0;
    $d.count
}
