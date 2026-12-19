#| Structured diagnostics shared by the frontend, verifier and CLI.
use Laws::IR;
unit module Laws::Diagnostic;

class Diagnostic is export {
    has Str $.severity = 'error';        #= error warning note
    has Str $.code is required;          #= e.g. unsupported-node, parse-error, prescreen
    has Str $.message is required;
    has Laws::IR::Loc $.loc = Laws::IR::NOWHERE;
    has Str $.capability = '';           #= what support would be needed
    has Str $.construct = '';            #= e.g. RakuAST node type
    method gist() {
        "{$!loc}: {$!severity}: {$!message}"
            ~ ($!construct ?? " [{$!construct}]" !! '')
            ~ ($!capability ?? "\n    requires: {$!capability}" !! '')
    }
    method Hash() {
        %( :$!severity, :$!code, :$!message, location => $!loc.Hash,
           |(:$!capability if $!capability), |(:$!construct if $!construct) )
    }
}

#| Thrown when a construct has no established semantics.  Carries enough to
#| report: the construct, where, why, and which capability would be required.
class UnsupportedError is Exception is export {
    has Str $.construct is required;
    has Str $.reason is required;
    has Laws::IR::Loc $.loc = Laws::IR::NOWHERE;
    has Str $.capability = '';
    method message() { "{$!loc}: unsupported {$!construct}: {$!reason}" }
    method diagnostic() {
        Diagnostic.new(:code<unsupported>, :message("unsupported {$!construct}: {$!reason}"),
            :$!loc, :$!capability, :$!construct)
    }
}

class FrontendError is Exception is export {
    has Str $.detail is required;
    has Laws::IR::Loc $.loc = Laws::IR::NOWHERE;
    has Str $.code = 'frontend';
    method message() { "{$!loc}: $!detail" }
    method diagnostic() { Diagnostic.new(:$!code, :message($!detail), :$!loc) }
}
