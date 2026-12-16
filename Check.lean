import Codes
import LipmConclusion

/-!
# Release checks

This file was added for the public release by Claude (Anthropic). It is not part
of the original development and none of the proofs in `H11/` or `LIPM/` depend on it.

It does three things.

1. It prints the axioms behind the three headline theorems.
2. It records two immediate corollaries of `H11.exact_length`: deleting columns
   keeps a column set admissible, so a code exists at a given length exactly when
   that length is at most `H11.bound b q`.
3. It evaluates the formula at the parameters discussed in the accompanying note,
   including the codes that Li, Yang, Rao and Fu (Finite Fields Appl. 72 (2021)
   101793, Theorem 3) list as not attaining the Cadambe-Mazumdar bound.

Notation: `H11.HasCode b q n` says that there is a binary linear code of length
`n`, redundancy at most `b`, minimum distance at least four, in which every
coordinate is determined by at most `q - 1` others. In coding-theory notation
that is an `[n, >= n - b, >= 4]` code with all-symbol locality `r = q - 1`.
-/

#print axioms H11.exact_length
#print axioms LIPM.counterexample
#print axioms LIPM.converse_false

namespace Release
open H11 Finset
open scoped Classical

/-- Deleting columns of a parity-check matrix keeps it admissible. -/
theorem possible_mono {b q n n' : ℕ} (h : Possible b q n) (hn : n' ≤ n) :
    Possible b q n' := by
  obtain ⟨a, d, e, C, hc, hsub, ht, hl⟩ := h
  have hle : n' ≤ C.card := by omega
  obtain ⟨C', hC', hcard⟩ := exists_subset_card_eq hle
  refine ⟨a, d, e, C', hcard, hC'.trans hsub, ?_, ?_⟩
  · intro x hx y hy hxy
    exact ht x (hC' hx) y (hC' hy) (hC' hxy)
  · intro x hx
    obtain ⟨f, ⟨hf, hw⟩, hfx⟩ := hl x (hC' hx)
    exact ⟨f, ⟨hf, (card_le_card (filter_subset_filter _ hC')).trans hw⟩, hfx⟩

/-- A code of length `n` with redundancy at most `b`, distance at least four and
repair sets of size at most `q` exists if and only if `n ≤ bound b q`. -/
theorem hasCode_iff {b q n : ℕ} (hb : 0 < b) (hq : 0 < q) :
    HasCode b q n ↔ n ≤ bound b q := by
  constructor
  · exact (exact_length hb hq).1 n
  · intro hn
    exact from_columns (possible_mono (to_columns hq (exact_length hb hq).2.1) hn)

/-! ## Values of the formula quoted in the note -/

example : bound 6 5 = 17 := by decide +kernel
example : bound 7 5 = 21 := by decide +kernel
example : bound 8 5 = 26 := by decide +kernel
example : bound 8 4 = 24 := by decide +kernel

/-! ## The seventeen codes of Li, Yang, Rao and Fu (2021), Theorem 3

Each line is `[n, k, 4; r]` in their notation, with `b = n - k` and `q = r + 1`.

Five of them have a strictly smaller locality: a code exists with the smaller
repair sets, and none exists with repair sets one smaller still. -/

/-- `[26,18,4]`: listed with locality 5; locality 4 is attainable and optimal. -/
example : HasCode 8 5 26 ∧ ¬ HasCode 8 4 26 := by
  rw [hasCode_iff (by decide) (by decide), hasCode_iff (by decide) (by decide)]
  decide +kernel

/-- `[65,54,4]`: listed with locality 9; locality 8 is attainable and optimal. -/
example : HasCode 11 9 65 ∧ ¬ HasCode 11 8 65 := by
  rw [hasCode_iff (by decide) (by decide), hasCode_iff (by decide) (by decide)]
  decide +kernel

/-- `[66,55,4]`: listed with locality 9; locality 8 is attainable and optimal. -/
example : HasCode 11 9 66 ∧ ¬ HasCode 11 8 66 := by
  rw [hasCode_iff (by decide) (by decide), hasCode_iff (by decide) (by decide)]
  decide +kernel

/-- `[145,132,4]`: listed with locality 18; locality 16 is attainable and optimal. -/
example : HasCode 13 17 145 ∧ ¬ HasCode 13 16 145 := by
  rw [hasCode_iff (by decide) (by decide), hasCode_iff (by decide) (by decide)]
  decide +kernel

/-- `[146,133,4]`: listed with locality 18; locality 16 is attainable and optimal. -/
example : HasCode 13 17 146 ∧ ¬ HasCode 13 16 146 := by
  rw [hasCode_iff (by decide) (by decide), hasCode_iff (by decide) (by decide)]
  decide +kernel

/-! The other twelve have exactly the listed locality: no code with repair sets
one smaller exists. For the first five (locality at most 3) the 2021 paper
already proves this; the last seven were left open there. -/

example : ¬ HasCode 7 2 13 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
example : ¬ HasCode 7 3 16 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
example : ¬ HasCode 8 3 19 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
example : ¬ HasCode 8 3 20 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
example : ¬ HasCode 9 3 24 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel

/-- `[31,22,4;5]` -/
example : ¬ HasCode 9 5 31 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
/-- `[32,23,4;5]` -/
example : ¬ HasCode 9 5 32 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
/-- `[36,26,4;5]` -/
example : ¬ HasCode 10 5 36 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
/-- `[37,27,4;5]` -/
example : ¬ HasCode 10 5 37 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
/-- `[38,28,4;5]` -/
example : ¬ HasCode 10 5 38 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
/-- `[43,33,4;6]` -/
example : ¬ HasCode 10 6 43 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel
/-- `[71,60,4;10]` -/
example : ¬ HasCode 11 10 71 := by rw [hasCode_iff (by decide) (by decide)]; decide +kernel

/-! Two further lengths at which the construction of the 2021 paper (its
Theorem 1) gives locality 5 and locality 4 is attainable and optimal. -/

/-- `[17,11,4]` -/
example : HasCode 6 5 17 ∧ ¬ HasCode 6 4 17 := by
  rw [hasCode_iff (by decide) (by decide), hasCode_iff (by decide) (by decide)]
  decide +kernel

/-- `[21,14,4]` -/
example : HasCode 7 5 21 ∧ ¬ HasCode 7 4 21 := by
  rw [hasCode_iff (by decide) (by decide), hasCode_iff (by decide) (by decide)]
  decide +kernel

end Release

#print axioms Release.hasCode_iff
