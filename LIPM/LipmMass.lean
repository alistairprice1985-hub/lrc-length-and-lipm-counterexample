import LipmMasks

namespace LIPM
open Finset
open scoped symmDiff

theorem mask_fit (v : ℕ) : mask v ⊆ U := filter_subset _ _

theorem mask_zero : mask 0 = ∅ := by ext; simp [mask,bits]

theorem mask_add (v w : ℕ) : mask (v ^^^ w) = mask v ∆ mask w := by
  ext i
  by_cases hi : i < 32
  · cases hv : v.testBit i <;> cases hw : w.testBit i <;>
      simp [mask,bits,mem_symmDiff,hi,hv,hw]
  simp [mask,bits,mem_symmDiff,hi]

theorem mask_and (v w : ℕ) : mask (v &&& w) = mask v ∩ mask w := by
  ext i
  simp only [mask,bits,mem_inter,mem_filter,mem_range,Nat.testBit_and,Bool.and_eq_true]
  tauto

theorem mask_low (v : ℕ) (sub : range 4 ⊆ mask v) : v%16 = 15 := by
  have h : ∀ x : Fin 16, (∀ i : Fin 4, x.val.testBit i.val = true) → x.val = 15 := by decide
  refine h ⟨v%16, Nat.mod_lt _ (by decide)⟩ ?_
  intro i
  change (v % 2^4).testBit i.val = true
  rw [Nat.testBit_mod_two_pow]
  simp [i.isLt,(mem_filter.mp (sub (mem_range.mpr i.isLt))).2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem byte_ok (v : ℕ) : byteWeight v = (bits 8 v).card := by
  have h : ∀ x : Fin 256, (lookup >>> (4*x.val))%16 = (bits 8 x.val).card := by
    decide +kernel
  have e : bits 8 (v%256) = bits 8 v := by
    ext i
    rw [show 256 = (2:ℕ)^8 by decide]
    simp only [bits,mem_filter,mem_range,Nat.testBit_mod_two_pow,
      Bool.and_eq_true,decide_eq_true_eq]
    tauto
  exact (h ⟨v%256,Nat.mod_lt _ (by decide)⟩).trans (congrArg Finset.card e)

theorem bits_sum (m n v : ℕ) :
    (bits (m+n) v).card = (bits m v).card + (bits n (v >>> m)).card := by
  let f := fun i => i + m
  have inj : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
  have split : bits (m+n) v = bits m v ∪ (bits n (v >>> m)).image f := by
    ext i
    simp only [bits,mem_union,mem_filter,mem_range,mem_image,Nat.testBit_shiftRight,f]
    constructor
    · rintro ⟨hi,b⟩
      by_cases hm : i < m
      · exact .inl ⟨hm,b⟩
      exact .inr ⟨i-m,⟨by omega,by rwa [show m+(i-m)=i by omega]⟩,by omega⟩
    rintro (⟨h,b⟩|⟨j,⟨h,b⟩,rfl⟩)
    · exact ⟨by omega,b⟩
    exact ⟨by omega,by rwa [Nat.add_comm]⟩
  have dis : Disjoint (bits m v) ((bits n (v >>> m)).image f) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    exact (Nat.not_lt_of_le (Nat.le_add_left m j)) (mem_range.mp (mem_filter.mp hi).1)
  rw [split,card_union_of_disjoint dis,card_image_of_injective _ inj]

theorem mass_ok (v : ℕ) : mass v = (mask v).card := by
  unfold mass mask
  simp only [byte_ok]
  rw [bits_sum 24 8 v,bits_sum 16 8 v,bits_sum 8 8 v]

end LIPM
