import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
For each of d rows, list coordinates 0 through r - 1 in order. Cut the
resulting stream into consecutive blocks of length three, discarding the
last incomplete block. Label each block by the row in which it starts.
-/

namespace H11

open Finset

private theorem rowLabels (d : ℕ) (H : Finset (Finset ℕ)) (hd : d ≤ H.card) :
    ∃ f : ℕ → Finset ℕ, (∀ i < d, f i ∈ H) ∧
      ∀ i < d, ∀ j < d, f i = f j → i = j := by
  induction d generalizing H with
  | zero => exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < H.card by omega)
    obtain ⟨f, hf, hinj⟩ := ih (H.erase x) (by rw [card_erase_of_mem hx]; omega)
    refine ⟨fun k => if k = d then x else f k, ?_, ?_⟩
    · intro i hi
      change (if i = d then x else f i) ∈ H
      split
      · exact hx
      · exact mem_of_mem_erase (hf i (by omega))
    · intro i hi j hj heq
      by_cases hi' : i = d
      · by_cases hj' : j = d
        · exact hi'.trans hj'.symm
        · simp only [if_pos hi', if_neg hj'] at heq
          exact ((mem_erase.mp (hf j (by omega))).1 heq.symm).elim
      · by_cases hj' : j = d
        · simp only [if_neg hi', if_pos hj'] at heq
          exact ((mem_erase.mp (hf i (by omega))).1 heq).elim
        · simp only [if_neg hi', if_neg hj'] at heq
          exact hinj i (by omega) j (by omega) heq

private def block (r m : ℕ) : Finset ℕ :=
  (range 3).image (fun j => (3*m+j) % r)

private theorem blockSize {r : ℕ} (hr : 3 ≤ r) (m : ℕ) :
    (block r m).card = 3 := by
  unfold block
  refine (card_image_of_injOn ?_).trans (card_range 3)
  intro j hj k hk h
  change (3*m+j) % r = (3*m+k) % r at h
  have hj' := mem_range.mp hj
  have hk' := mem_range.mp hk
  have sj := Nat.div_add_mod (3*m+j) r
  have sk := Nat.div_add_mod (3*m+k) r
  rcases Nat.lt_trichotomy ((3*m+j)/r) ((3*m+k)/r) with lt | eq | gt
  · have a := Nat.mul_le_mul_left r lt
    rw [Nat.mul_succ] at a
    omega
  · rw [eq] at sj
    omega
  · have a := Nat.mul_le_mul_left r gt
    rw [Nat.mul_succ] at a
    omega

/-- Two blocks starting in the same row are distinguished by the later start. -/
private theorem differentBlocks {r m n : ℕ} (hmn : m < n)
    (hrow : 3*m/r = 3*n/r) (hb : block r m = block r n) : False := by
  have h : (3*n) % r ∈ block r m := by
    rw [hb]
    exact mem_image.mpr ⟨0, mem_range.mpr (by decide), rfl⟩
  obtain ⟨j, hj, he⟩ := mem_image.mp h
  change (3*m+j) % r = (3*n) % r at he
  have hj' := mem_range.mp hj
  have lo : 3*m/r ≤ (3*m+j)/r := Nat.div_le_div_right (by omega)
  have hi : (3*m+j)/r ≤ 3*n/r := Nat.div_le_div_right (by omega)
  have eq : (3*m+j)/r = 3*n/r := by omega
  have a := Nat.div_add_mod (3*m+j) r
  rw [eq, he, Nat.div_add_mod] at a
  omega

private theorem rowBound {r d m j : ℕ} (hr : 3 ≤ r) (hm : m < r*d/3)
    (hj : j < 3) : (3*m+j)/r < d := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r), Nat.mul_comm d r]
  omega

/-- Each row supplies a given coordinate to at most one complete block. -/
private theorem blockLoad {r d : ℕ} (hr : 3 ≤ r) (i : ℕ) :
    ((range (r*d/3)).filter (fun m => i ∈ block r m)).card ≤ d := by
  apply le_trans _ (card_range d).le
  apply card_le_card_of_surjOn (fun q => (r*q+i)/3)
  intro m hm
  obtain ⟨hm', hb⟩ := mem_filter.mp hm
  obtain ⟨j, hj, he⟩ := mem_image.mp hb
  change (3*m+j) % r = i at he
  have hj' := mem_range.mp hj
  refine ⟨(3*m+j)/r, mem_range.mpr (rowBound hr (mem_range.mp hm') hj'), ?_⟩
  change (r * ((3*m+j)/r) + i)/3 = m
  rw [← he, Nat.div_add_mod]
  omega

/-- Distinct labelled triples with coordinate loads at most d. -/
theorem balanced {r d : ℕ} (hr : 3 ≤ r) (H : Finset (Finset ℕ)) (hd : d ≤ H.card) :
    ∃ T : Finset (Finset ℕ × Finset ℕ), T.card = r*d/3 ∧
      (∀ z ∈ T, z.1 ⊆ Finset.range r ∧ z.1.card = 3 ∧ z.2 ∈ H) ∧
      ∀ i ∈ Finset.range r, (T.filter (fun z => i ∈ z.1)).card ≤ d := by
  obtain ⟨f, hf, hinj⟩ := rowLabels d H hd
  let g := fun m => (block r m, f (3*m/r))
  have hrow : ∀ m ∈ range (r*d/3), 3*m/r < d := by
    intro m hm
    exact rowBound (j := 0) hr (mem_range.mp hm) (by decide)
  refine ⟨(range (r*d/3)).image g, ?_, ?_, ?_⟩
  · refine (card_image_of_injOn ?_).trans (card_range _)
    intro m hm n hn he
    have hq := hinj _ (hrow m hm) _ (hrow n hn) (congrArg Prod.snd he)
    have hb : block r m = block r n := congrArg Prod.fst he
    rcases Nat.lt_trichotomy m n with lt | eq | gt
    · exact (differentBlocks lt hq hb).elim
    · exact eq
    · exact (differentBlocks gt hq.symm hb.symm).elim
  · intro z hz
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
    refine ⟨?_, blockSize hr m, hf _ (hrow m hm)⟩
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by omega : 0 < r))
  · intro i _
    rw [filter_image]
    exact card_image_le.trans (blockLoad hr i)

end H11
