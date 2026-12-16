import Columns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The syndrome of a support is the coordinatewise parity of its columns. -/
namespace H11

open Finset
open scoped Classical symmDiff

private def paritySet (n : ℕ) (p : V → Finset ℕ) (x : Finset V) : Finset ℕ :=
  (range n).filter (fun i => (x.filter (fun z => i ∈ p z)).card % 2 = 1)

private theorem parityAdd (n : ℕ) (p : V → Finset ℕ) (x y : Finset V) :
    paritySet n p (x ∆ y) = paritySet n p x ∆ paritySet n p y := by
  ext i
  by_cases hi : i ∈ range n
  · simp only [paritySet, mem_symmDiff, mem_filter, hi, true_and]
    let s := x.filter (fun z => i ∈ p z)
    let t := y.filter (fun z => i ∈ p z)
    have eq : (x ∆ y).filter (fun z => i ∈ p z) = s ∆ t := by
      ext z
      by_cases hz : i ∈ p z <;> simp [s, t, mem_symmDiff, hz]
    rw [eq]
    change (s ∆ t).card % 2 = 1 ↔
      (s.card % 2 = 1 ∧ ¬ t.card % 2 = 1) ∨ (t.card % 2 = 1 ∧ ¬ s.card % 2 = 1)
    have hd : Disjoint (s \ t) (t \ s) :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
    have hc : (s ∆ t).card = (s \ t).card + (t \ s).card := card_union_of_disjoint hd
    have hs := card_sdiff_add_card_inter s t
    have ht := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at ht
    omega
  · simp [paritySet, mem_symmDiff, hi]

private theorem parityOne (n : ℕ) (p : V → Finset ℕ) (x : V)
    (hx : p x ⊆ range n) : paritySet n p {x} = p x := by
  ext i
  by_cases hi : i ∈ p x
  · simp [paritySet, filter_singleton, hi, hx hi]
  · simp [paritySet, filter_singleton, hi]

theorem word_sum {C : Finset V} {a h : ℕ} (hc : C ⊆ cube a h) :
    ∃ σ : Finset V → V, (∀ x ⊆ C, σ x ∈ cube a h) ∧
      (∀ x ⊆ C, ∀ y ⊆ C, σ (x ∆ y) = addV (σ x) (σ y)) ∧
      (∀ x ∈ C, σ {x} = x) := by
  refine ⟨fun x => (paritySet a Prod.fst x, paritySet h Prod.snd x), ?_, ?_, ?_⟩
  · intro x _
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      mem_powerset.mpr (filter_subset _ _)⟩
  · intro x _ y _
    exact Prod.ext (parityAdd a Prod.fst x y) (parityAdd h Prod.snd x y)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp (hc hx)
    exact Prod.ext (parityOne a Prod.fst x (mem_powerset.mp hx1))
      (parityOne h Prod.snd x (mem_powerset.mp hx2))

/-- Translate a nonempty fibre into the zero fibre by one of its members. -/
private theorem fibre_le {U : Finset V} (σ : Finset V → V)
    (ha : ∀ x ⊆ U, ∀ y ⊆ U, σ (x ∆ y) = addV (σ x) (σ y)) (v : V) :
    (U.powerset.filter (fun x => σ x = v)).card ≤
      (U.powerset.filter (fun x => σ x = (∅,∅))).card := by
  by_cases e : (U.powerset.filter (fun x => σ x = v)).Nonempty
  · obtain ⟨w, hw⟩ := e
    obtain ⟨hw', he⟩ := mem_filter.mp hw
    have sw := mem_powerset.mp hw'
    apply card_le_card_of_injOn (fun x => w ∆ x)
    · intro x hx
      obtain ⟨hx', hσ⟩ := mem_filter.mp hx
      have sx := mem_powerset.mp hx'
      apply mem_filter.mpr
      constructor
      · apply mem_powerset.mpr
        intro z hz
        exact (mem_symmDiff.mp hz).elim (fun g => sw g.1) (fun g => sx g.1)
      · change σ (w ∆ x) = (∅, ∅)
        rw [ha w sw x sx, he, hσ]
        simp [addV]
    · intro x _ y _ h
      have eq := congrArg (fun z => w ∆ z) h
      simpa only [symmDiff_symmDiff_cancel_left] using eq
  · rw [not_nonempty_iff_eq_empty.mp e, card_empty]
    exact Nat.zero_le _

theorem kernel_size {U : Finset V} {a h : ℕ} (σ : Finset V → V)
    (hc : ∀ x ⊆ U, σ x ∈ cube a h)
    (ha : ∀ x ⊆ U, ∀ y ⊆ U, σ (x ∆ y) = addV (σ x) (σ y)) :
    2^U.card ≤ 2^(a+h) * (U.powerset.filter (fun x => σ x = (∅,∅))).card := by
  have maps : Set.MapsTo σ (↑U.powerset) (↑(cube a h)) :=
    fun x hx => hc x (mem_powerset.mp hx)
  rw [← card_powerset, card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _v ∈ cube a h, (U.powerset.filter (fun x => σ x = (∅,∅))).card :=
      sum_le_sum (fun v _ => fibre_le σ ha v)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl), cube_card]

end H11
