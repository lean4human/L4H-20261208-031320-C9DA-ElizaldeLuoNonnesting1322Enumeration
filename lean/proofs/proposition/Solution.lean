-- trureturing-ref: 16ce4fe3b8422b0542e46736327f4bcae9168545
import Target
import D5.S3.Combinatorics.Nonnesting.NonnestingOneThreeTwoTwo

open D5.S3.Combinatorics D5.S3.Combinatorics.Nonnesting

private theorem elizaldeLuoNestingEquivalence (word : List ℕ) :
    elizaldeLuoHasNesting word ↔
      NonnestingDefs.Occurs [1, 2, 2, 1] word ∨ NonnestingDefs.Occurs [2, 1, 1, 2] word := by
  change (∃ outer inner : ℕ, outer ≠ inner ∧ [outer, inner, inner, outer].Sublist word) ↔
    ArrowWilfDefs.Contains [1, 2, 2, 1] [] 2 word ∨
      ArrowWilfDefs.Contains [2, 1, 1, 2] [] 2 word
  constructor
  · rintro ⟨outer, inner, distinct, subword⟩
    rcases lt_or_gt_of_ne distinct with h | h
    · left
      refine ⟨fun i => if i = 1 then outer else inner, ?_, ?_, ?_, by simp⟩
      · intro i lower upper
        have hi : i = 1 := by omega
        subst i
        simpa using h
      · intro i lower upper
        have hi : i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl <;> simp <;> exact subword.subset (by simp)
      · simpa using subword
    · right
      refine ⟨fun i => if i = 1 then inner else outer, ?_, ?_, ?_, by simp⟩
      · intro i lower upper
        have hi : i = 1 := by omega
        subst i
        simpa using h
      · intro i lower upper
        have hi : i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl <;> simp <;> exact subword.subset (by simp)
      · simpa using subword
  · rintro (⟨labels, increasing, _, subword, _⟩ | ⟨labels, increasing, _, subword, _⟩)
    · exact ⟨labels 1, labels 2, (increasing 1 (by decide) (by decide)).ne, subword⟩
    · exact ⟨labels 2, labels 1, (increasing 1 (by decide) (by decide)).ne', subword⟩

private theorem elizaldeLuo1322Equivalence (word : List ℕ) :
    elizaldeLuoHas1322 word ↔ NonnestingDefs.Occurs [1, 3, 2, 2] word := by
  change (∃ a b c : ℕ, a < b ∧ b < c ∧ [a, c, b, b].Sublist word) ↔
    ArrowWilfDefs.Contains [1, 3, 2, 2] [] 3 word
  constructor
  · rintro ⟨a, b, c, ab, bc, subword⟩
    refine ⟨fun i => if i = 1 then a else if i = 2 then b else c, ?_, ?_, ?_, by simp⟩
    · intro i lower upper
      have hi : i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl
      · simpa using ab
      · simpa using bc
    · intro i lower upper
      have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl <;> simp <;> exact subword.subset (by simp)
    · simpa using subword
  · rintro ⟨labels, increasing, _, subword, _⟩
    exact ⟨labels 1, labels 2, labels 3, increasing 1 (by decide) (by decide),
      increasing 2 (by decide) (by decide), subword⟩

private theorem elizaldeLuoAvoidersEquivalence (n : ℕ) :
    elizaldeLuo1322Avoiders n = NonnestingDefs.avoiders n [[1, 3, 2, 2]] := by
  ext word
  simp [elizaldeLuo1322Avoiders, elizaldeLuoDoubledMultiset, NonnestingDefs.avoiders,
    elizaldeLuoNestingEquivalence, elizaldeLuo1322Equivalence, not_or, and_assoc]

theorem wishpool_solution : wishpool_target_prop := by
  intro n positive
  rw [elizaldeLuoAvoidersEquivalence n]
  exact NonnestingOneThreeTwoTwo.result n positive
