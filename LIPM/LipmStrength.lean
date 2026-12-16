import LipmDual

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {C : Code} {A w z : Word}

def perp (C : Code) : Code :=
  U.powerset.filter fun A => ∀ w ∈ C, (A ∩ w).card % 2 = 0

theorem disjoint_zero (hw : w ⊆ U) : Disjoint U w ↔ w = ∅ := by
  rw [disjoint_iff_inter_eq_empty,inter_eq_right.mpr hw]

theorem perp_size (lin : Linear C) (fit : ∀ w ∈ C, w ⊆ U) :
    (perp C).card * C.card = 2^32 := by
  have e : ((perp C).card : ℤ) * C.card = (2:ℤ)^32 := by
    calc
      _ = ∑ _A ∈ perp C, (C.card:ℤ) := by simp
      _ = ∑ A ∈ U.powerset, ∑ w ∈ C, phase A w := by
          simp only [orth_sum lin,perp,sum_filter]
      _ = ∑ w ∈ C, if w = ∅ then (2:ℤ)^32 else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro w hw
          rw [subset_sum]
          simp only [disjoint_zero (fit w hw),show U.card = 32 from card_range _]
      _ = _ := by simp [lin.1]
  exact_mod_cast e

theorem dual_of_size (lin : Linear C) (fit : ∀ w ∈ C, w ⊆ U)
    (size : C.card = 65536) (wt : ∀ w ∈ C, allowed w.card) : SelfDual C := by
  have sub : C ⊆ perp C := by
    intro w hw
    refine mem_filter.mpr ⟨mem_powerset.mpr (fit w hw),?_⟩
    intro v hv
    have div (x) (hx : x ∈ C) : x.card % 4 = 0 := by
      have e := wt x hx
      unfold allowed at e
      omega
    have a := div w hw
    have b := div v hv
    have d := div (w ∆ v) (lin.2 w hw v hv)
    have e := xor_size w v
    omega
  have sz := perp_size lin fit
  rw [size] at sz
  have eq : C = perp C := eq_of_subset_of_card_le sub (by omega)
  intro w hw
  exact (iff_of_eq (congrArg (fun B => w ∈ B) eq)).trans
    (mem_filter.trans (and_iff_right (mem_powerset.mpr hw)))

theorem strength_of_dual (lin : Linear C) (sd : SelfDual C)
    (size : C.card = 65536) (wt : ∀ w ∈ C, allowed w.card) : Strength C := by
  intro A ha small
  have value (m : Word) (hm : m ∈ A.powerset) :
      ∑ w ∈ C, phase m (A ∆ w) = if m = ∅ then (65536:ℤ) else 0 := by
    have sub := mem_powerset.mp hm
    have empty : m ∈ C ↔ m = ∅ := by
      refine ⟨fun h => ?_,fun h => h.symm ▸ lin.1⟩
      have ok := wt m h
      unfold allowed at ok
      have := card_le_card sub
      exact card_eq_zero.mp (by omega)
    simp only [phase_add,← mul_sum,orth_sum lin,← sd m (sub.trans ha),empty]
    by_cases e : m = ∅
    · simp [e,size,phase]
    simp [e]
  have e : (2:ℤ)^A.card * ((C.filter fun w => A ⊆ w).card : ℤ) = 65536 := by
    calc
      _ = ∑ w ∈ C, if A ⊆ w then (2:ℤ)^A.card else 0 := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      _ = ∑ w ∈ C, ∑ m ∈ A.powerset, phase m (A ∆ w) := by
        apply sum_congr rfl
        intro w hw
        have iff : Disjoint A (A ∆ w) ↔ A ⊆ w := by
          rw [disjoint_left]
          constructor
          · intro h i hi
            by_contra hn
            exact h hi (mem_symmDiff.mpr (.inl ⟨hi,hn⟩))
          intro sub i hi bad
          exact (mem_symmDiff.mp bad).elim (fun q => q.2 (sub hi)) (fun q => q.2 hi)
        rw [subset_sum]
        simp only [iff]
      _ = ∑ m ∈ A.powerset, if m = ∅ then (65536:ℤ) else 0 := by
        rw [sum_comm]
        exact sum_congr rfl value
      _ = _ := by simp
  exact_mod_cast e

theorem ones_of_dual (sd : SelfDual C) (fit : ∀ w ∈ C, w ⊆ U)
    (wt : ∀ w ∈ C, allowed w.card) : U ∈ C := by
  apply (sd U (Subset.refl _)).mpr
  intro w hw
  rw [inter_eq_right.mpr (fit w hw)]
  have e := wt w hw
  unfold allowed at e
  omega

end LIPM
