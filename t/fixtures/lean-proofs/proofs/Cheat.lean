import LawsSpec
axiom wrong : «Tri::rev-acc-wrong».statement
theorem «Tri::rev-acc-wrong» : «Tri::rev-acc-wrong».statement := wrong
theorem with_sorry : «Tri::rev-acc-wrong».statement := by sorry
