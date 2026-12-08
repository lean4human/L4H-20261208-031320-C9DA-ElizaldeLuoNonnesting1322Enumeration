import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card

open scoped BigOperators

/-- Each label from 1 through n appears twice. -/
def elizaldeLuoDoubledMultiset (n : ℕ) : List ℕ :=
  (List.range' 1 n).flatMap fun label => [label, label]

/-- An occurrence of either 1221 or 2112. The two labels are distinct. -/
def elizaldeLuoHasNesting (word : List ℕ) : Prop :=
  ∃ outer inner : ℕ, outer ≠ inner ∧ [outer, inner, inner, outer].Sublist word

/-- An occurrence of 1322 is a subsequence with values a, c, b, b for a < b < c. -/
def elizaldeLuoHas1322 (word : List ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ [a, c, b, b].Sublist word

def elizaldeLuo1322Avoiders (n : ℕ) : Set (List ℕ) :=
  {word | word.Perm (elizaldeLuoDoubledMultiset n) ∧
    ¬ elizaldeLuoHasNesting word ∧ ¬ elizaldeLuoHas1322 word}

/-- Elizalde–Luo, arXiv:2412.00336v6, Section 4, Table 4, first row.
The equality is multiplied by n, which is positive. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    n * (elizaldeLuo1322Avoiders n).ncard =
      ∑ k ∈ Finset.range n, (3 * n).choose k * (2 * n - k - 2).choose (n - 1)
