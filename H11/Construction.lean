import Columns
import Balance

/-! Lower bounds from visible units, with optional balanced triples. -/
namespace H11

open Finset
open scoped Classical symmDiff

private def oddVisible (x : V) : Prop := x.1.card % 2 = 1

private theorem oddLinear : LinearCheck oddVisible := by
  rintro ⟨x, _⟩ ⟨y, _⟩
  simp only [oddVisible, addV]
  have hd : Disjoint (x \ y) (y \ x) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have hc : (x ∆ y).card = (x \ y).card + (y \ x).card := card_union_of_disjoint hd
  have hx := card_sdiff_add_card_inter x y
  have hy := card_sdiff_add_card_inter y x
  rw [inter_comm y x] at hy
  omega

private def units (r : ℕ) (H : Finset (Finset ℕ)) : Finset V :=
  powersetCard 1 (range r) ×ˢ H

private theorem unitLoad (r : ℕ) (H : Finset (Finset ℕ)) (i : ℕ) :
    ((units r H).filter (fun z => i ∈ z.1)).card ≤ H.card := by
  apply card_le_card_of_surjOn (fun h => (({i} : Finset ℕ), h))
  rintro ⟨s, h⟩ hz
  obtain ⟨hu, hi⟩ := mem_filter.mp hz
  obtain ⟨hs, hh⟩ := mem_product.mp hu
  obtain ⟨j, hj⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
  change s = {j} at hj
  change i ∈ s at hi
  rw [hj, mem_singleton] at hi
  exact ⟨h, hh, by rw [hj, hi]⟩

private theorem assemble {b r q d : ℕ} (hr : r ≤ b)
    (H : Finset (Finset ℕ)) (hh : H ⊆ (range (b-r)).powerset)
    (T : Finset V) (ht : ∀ z ∈ T, z.1 ⊆ range r ∧ z.1.card = 3 ∧ z.2 ∈ H)
    (htLoad : ∀ i ∈ range r, (T.filter (fun z => i ∈ z.1)).card ≤ d)
    (hq : H.card + d ≤ q) :
    OddPossible b q (r * H.card + T.card) := by
  let C := units r H ∪ T
  have dis : Disjoint (units r H) T := by
    apply disjoint_left.mpr
    intro z hz ht'
    have h1 := (mem_powersetCard.mp (mem_product.mp hz).1).2
    have h3 := (ht z ht').2.1
    omega
  have shape : ∀ z ∈ C, z.1 ⊆ range r ∧ (z.1.card = 1 ∨ z.1.card = 3) ∧ z.2 ∈ H := by
    intro z hz
    rcases mem_union.mp hz with hu | ht'
    · obtain ⟨hs, hh'⟩ := mem_product.mp hu
      obtain ⟨hsub, h1⟩ := mem_powersetCard.mp hs
      exact ⟨hsub, Or.inl h1, hh'⟩
    · obtain ⟨hsub, h3, hh'⟩ := ht z ht'
      exact ⟨hsub, Or.inr h3, hh'⟩
  have odd : ∀ z ∈ C, oddVisible z := by
    intro z hz
    have h := (shape z hz).2.1
    unfold oddVisible
    omega
  refine ⟨r, b-r, by omega, C, ?_, ?_, ?_, ?_, oddVisible, oddLinear, odd⟩
  · dsimp only [C]
    rw [card_union_of_disjoint dis]
    simp [units]
  · intro z hz
    obtain ⟨hsub, _, hh'⟩ := shape z hz
    exact mem_product.mpr ⟨mem_powerset.mpr hsub, hh hh'⟩
  · intro x hx y hy hxy
    rcases (oddLinear x y).mp (odd _ hxy) with h | h
    · exact h.2 (odd y hy)
    · exact h.2 (odd x hx)
  · intro z hz
    obtain ⟨hsub, hc, _⟩ := shape z hz
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < z.1.card by omega)
    refine ⟨fun x => i ∈ x.1, ⟨fun x y => mem_symmDiff, ?_⟩, hi⟩
    have load := htLoad i (hsub hi)
    have bound := unitLoad r H i
    have hl : (C.filter (fun x => i ∈ x.1)).card ≤ q := by
      dsimp only [C]
      rw [filter_union]
      exact (card_union_le _ _).trans ((Nat.add_le_add bound load).trans hq)
    -- Light uses classical decidability while the membership filter computes.
    refine le_trans (card_le_card ?_) hl
    intro x hx
    exact mem_filter.mpr ((@mem_filter V (fun z => i ∈ z.1)
      (fun z => Classical.propDecidable (i ∈ z.1)) C x).mp hx)

/-- Pick the same q hidden labels above each singleton. -/
theorem unit_case {b r q : ℕ} (hr : r ≤ b) (hq : q ≤ 2^(b-r)) :
    OddPossible b q (r*q) := by
  have h : q ≤ (range (b-r)).powerset.card := by simpa using hq
  obtain ⟨H, hh, hc⟩ := exists_subset_card_eq h
  have out := assemble (q := q) (d := 0) hr H hh ∅
    (by simp) (by simp) (by omega)
  simpa only [hc, card_empty, Nat.add_zero] using out

/-- Fill all singleton fibres and use the remaining capacity on triples. -/
theorem triple_case {b r q : ℕ} (hr : r ≤ b) (hr3 : 3 ≤ r)
    (hl : 2^(b-r) ≤ q) (hq : q ≤ 2 * 2^(b-r)) :
    OddPossible b q (r * 2^(b-r) + r * (q-2^(b-r)) / 3) := by
  let H := (range (b-r)).powerset
  have hc : H.card = 2^(b-r) := by simp [H]
  obtain ⟨T, ht, hs, hload⟩ := balanced (d := q-2^(b-r)) hr3 H (by omega)
  have out := assemble (q := q) hr H (fun _ x => x) T hs hload (by omega)
  rwa [hc, ht] at out

end H11
