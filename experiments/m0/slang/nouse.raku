# without the slang, `smt` must not be special
sub smt(&b) { "plain sub" }
say smt { 42 };
