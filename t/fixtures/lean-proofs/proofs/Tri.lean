import LawsSpec

theorem rev_acc_gen : ∀ (xs acc : List Int), «Tri::rev-acc» xs acc = xs.reverse ++ acc := by
  intro xs
  induction xs with
  | nil => intro acc; unfold «Tri::rev-acc»; simp
  | cons h t ih => intro acc; unfold «Tri::rev-acc»; simp [Laws.drop, Laws.at, ih]; intro hc; omega

theorem «Tri::rev-acc-reverse» : «Tri::rev-acc-reverse».statement := by
  intro xs; simp [rev_acc_gen]

-- from another law (a hypothesis: that law must be PROVEN)
theorem «Tri::rev-acc-twice» (h : «Tri::rev-acc-reverse».statement) : «Tri::rev-acc-twice».statement := by
  intro xs; rw [h, h]; simp
