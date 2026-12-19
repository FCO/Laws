#| Laws: formal verification and automated theorem proving for Raku.
#| `use Laws;` gives the programmatic interface (Laws::API): check,
#| theorems, verify-certificates, todo.  The command line is `laws`.
unit module Laws;
need Laws::API;

sub check(|c) is export { Laws::API::check(|c) }
sub theorems(|c) is export { Laws::API::theorems(|c) }
sub verify-certificates(|c) is export { Laws::API::verify-certificates(|c) }
sub todo(|c) is export { Laws::API::todo(|c) }

=begin pod

=head1 NAME

Laws - Formal verification and automated theorem proving for Raku: laws about Raku code, proved with SMT solvers

=head1 SYNOPSIS

=begin code :lang<raku>
use Laws;
my %report = check('.'.IO);
say .<identity>, ': ', .<status> for %report<results>.list;
=end code

=head1 DESCRIPTION

See README.md and docs/ in the distribution.

=head1 AUTHOR

FCO

=head1 LICENSE

Artistic License 2.0

=end pod
