import LipmDefs

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {C : Code} {A w z : Word}

theorem xor_size (w z : Word) :
    (w ∆ z).card + 2 * (w ∩ z).card = w.card + z.card := by
  have dis : Disjoint (w \ z) (z \ w) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  have count : (w ∆ z).card = (w \ z).card + (z \ w).card := card_union_of_disjoint dis
  have a := card_sdiff_add_card_inter w z
  have b := card_sdiff_add_card_inter z w
  rw [inter_comm z w] at b
  omega

theorem inter_xor (A w z : Word) :
    A ∩ (w ∆ z) = (A ∩ w) ∆ (A ∩ z) := by
  ext i
  by_cases h : i ∈ A <;> simp [mem_symmDiff,h]

theorem xor_sub (a : w ⊆ A) (b : z ⊆ A) : w ∆ z ⊆ A := by
  intro i hi
  exact (mem_symmDiff.mp hi).elim (fun h => a h.1) (fun h => b h.1)

def phase (w z : Word) : ℤ := if (w ∩ z).card % 2 = 0 then 1 else -1

theorem phase_comm (w z : Word) : phase w z = phase z w := by
  rw [phase,phase,inter_comm]

theorem phase_add (A w z : Word) : phase A (w ∆ z) = phase A w * phase A z := by
  have eq := xor_size (A ∩ w) (A ∩ z)
  unfold phase
  rw [inter_xor]
  split <;> split <;> split <;> first | rfl | omega

theorem cancel (w z : Word) : w ∆ (w ∆ z) = z := by
  rw [← symmDiff_assoc]
  simp

theorem orth_sum (lin : Linear C) (A : Word) :
    ∑ w ∈ C, phase A w =
    if ∀ w ∈ C, (A ∩ w).card % 2 = 0 then (C.card : ℤ) else 0 := by
  split
  · next h =>
      calc
        _ = ∑ _w ∈ C, (1:ℤ) := sum_congr rfl fun w hw => if_pos (h w hw)
        _ = _ := by simp
  next h =>
    push Not at h
    obtain ⟨v,hv,bad⟩ := h
    have neg : phase A v = -1 := if_neg bad
    have e : ∑ w ∈ C, phase A w = ∑ w ∈ C, phase A (v ∆ w) := by
      symm
      apply sum_bij (fun w _ => v ∆ w)
      · exact fun w hw => lin.2 v hv w hw
      · intro i _ j _ eq
        simpa only [cancel] using congrArg (fun x => v ∆ x) eq
      · exact fun i hi => ⟨v ∆ i,lin.2 v hv i hi,cancel v i⟩
      · exact fun _ _ => rfl
    simp only [phase_add,neg,neg_one_mul,sum_neg_distrib] at e
    omega

theorem subset_sum (A z : Word) :
    ∑ w ∈ A.powerset, phase w z =
      if Disjoint A z then (2:ℤ)^A.card else 0 := by
  have lin : Linear A.powerset :=
    ⟨mem_powerset.mpr (empty_subset _),fun _ a _ b =>
      mem_powerset.mpr (xor_sub (mem_powerset.mp a) (mem_powerset.mp b))⟩
  have good : (∀ w ∈ A.powerset, (z ∩ w).card % 2 = 0) ↔ Disjoint A z := by
    constructor
    · intro h
      apply disjoint_left.mpr
      intro i hi hz
      have bad := h {i} (mem_powerset.mpr (singleton_subset_iff.mpr hi))
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr hz),card_singleton] at bad
      contradiction
    intro h w hw
    have dz : Disjoint z w := h.symm.mono_right (mem_powerset.mp hw)
    simp [disjoint_iff_inter_eq_empty.mp dz]
  rw [sum_congr rfl (fun w _ => phase_comm w z),orth_sum lin]
  simp only [good]
  simp [card_powerset]

end LIPM
