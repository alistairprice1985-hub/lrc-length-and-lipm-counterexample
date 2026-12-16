import LipmDefs

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {C D : Code} {A : Word}

/-- The kth power counts ordered tuples of k positions with repetitions. -/
def moment (C : Code) (A : Word) (k : ℕ) : ℕ :=
  ∑ w ∈ C, if A ⊆ w then w.card ^ k else 0

theorem moment_succ (c : Good C) (A : Word) (k : ℕ) :
    moment C A (k+1) = ∑ i ∈ U, moment C (insert i A) k := by
  unfold moment
  rw [sum_comm (s := U)]
  refine sum_congr rfl ?_
  intro w hw
  by_cases sub : A ⊆ w
  · have cut : U.filter (fun i => i ∈ w) = w := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp (fun hi => c.fit w hw hi))
    simp only [insert_subset_iff, sub, and_true, if_true]
    rw [← sum_filter,cut,sum_const,Nat.nsmul_eq_mul,pow_succ']
  simp [insert_subset_iff,sub]

theorem moment_zero (C : Code) (A : Word) :
    moment C A 0 = (C.filter fun w => A ⊆ w).card := by
  simp only [moment,pow_zero]
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]

theorem moment_eq (c : Good C) (d : Good D) {k : ℕ}
    (sub : A ⊆ U) (size : k + A.card ≤ 7) :
    moment C A k = moment D A k := by
  induction k generalizing A with
  | zero =>
    have hi : A.card ≤ 7 := by omega
    rw [moment_zero,moment_zero]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) A.card)
      ((c.strength A sub hi).trans (d.strength A sub hi).symm)
  | succ k ih =>
    rw [moment_succ c,moment_succ d]
    refine sum_congr rfl ?_
    intro i hi
    exact ih (insert_subset_iff.mpr ⟨hi,sub⟩) (by have := card_insert_le i A; omega)

theorem count_term (C : Code) (A : Word) (s k : ℕ) :
    count C A s * s ^ k =
      ∑ w ∈ C, if A ⊆ w ∧ w.card = s then s ^ k else 0 := by
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
  rfl

theorem moment_by_weight (c : Good C) (lo : 1 ≤ A.card) (k : ℕ) :
    moment C A k = count C A 8 * 8^k + count C A 12 * 12^k +
      count C A 16 * 16^k + count C A 20 * 20^k +
      count C A 24 * 24^k + count C A 32 * 32^k := by
  simp only [moment,count_term,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w hw
  by_cases sub : A ⊆ w
  · have ge := card_le_card sub
    rcases c.weights w hw with h|h|h|h|h|h|h
    · omega
    all_goals simp [sub,h]
  simp [sub]

theorem count_top (c : Good C) (sub : A ⊆ U) : count C A 32 = 1 := by
  have top : C.filter (fun w => A ⊆ w ∧ w.card = 32) = {U} := by
    ext w
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hw,_,size⟩
      exact eq_of_subset_of_card_le (c.fit w hw) (by simp [U,size])
    rintro rfl
    exact ⟨c.ones,sub,by simp [U]⟩
  rw [count,top,card_singleton]

theorem count_possible (c : Good C) (lo : 1 ≤ A.card) {s : ℕ}
    (pos : 0 < count C A s) :
    s = 8 ∨ s = 12 ∨ s = 16 ∨ s = 20 ∨ s = 24 ∨ s = 32 := by
  obtain ⟨w,hw⟩ := card_pos.mp pos
  obtain ⟨mem,sub,rfl⟩ := mem_filter.mp hw
  exact (c.weights w mem).resolve_left (by have := card_le_card sub; omega)

/-- Triangular elimination with the shifted binomial polynomials
binom((s-8)/4,j), j = 1,2,3,4, after removing the forced all-one word. -/
theorem five_moments {a b c d e x y z u v : ℕ}
    (h0 : a + b + c + d + e = x + y + z + u + v)
    (h1 : a*8 + b*12 + c*16 + d*20 + e*24 = x*8 + y*12 + z*16 + u*20 + v*24)
    (h2 : a*64 + b*144 + c*256 + d*400 + e*576 =
      x*64 + y*144 + z*256 + u*400 + v*576)
    (h3 : a*512 + b*1728 + c*4096 + d*8000 + e*13824 =
      x*512 + y*1728 + z*4096 + u*8000 + v*13824)
    (h4 : a*4096 + b*20736 + c*65536 + d*160000 + e*331776 =
      x*4096 + y*20736 + z*65536 + u*160000 + v*331776) :
    a = x ∧ b = y ∧ c = z ∧ d = u ∧ e = v := by
  have h5 : b + 2*c + 3*d + 4*e = y + 2*z + 3*u + 4*v := by omega
  have h6 : c + 3*d + 6*e = z + 3*u + 6*v := by omega
  have h7 : d + 4*e = u + 4*v := by omega
  have h8 : e = v := by omega
  omega

/-- Strength seven fixes every through-weight on one, two or three
prescribed positions, without any assumptions on equivalence. -/
theorem common {C D : Code} (c : Good C) (d : Good D) {A : Word}
    (sub : A ⊆ U) (lo : 1 ≤ A.card) (hi : A.card ≤ 3) (s : ℕ) :
    count C A s = count D A s := by
  have moments (k : ℕ) (small : k ≤ 4) := (moment_by_weight c lo k).symm.trans
    ((moment_eq c d sub (k := k) (by omega)).trans (moment_by_weight d lo k))
  have h0 := moments 0 (by decide)
  have h1 := moments 1 (by decide)
  have h2 := moments 2 (by decide)
  have h3 := moments 3 (by decide)
  have h4 := moments 4 (by decide)
  norm_num [count_top c sub,count_top d sub] at h0 h1 h2 h3 h4
  obtain ⟨h8,h12,h16,h20,h24⟩ := five_moments h0 h1 h2 h3 h4
  have h32 := (count_top c sub).trans (count_top d sub).symm
  by_cases pos : 0 < count C A s ∨ 0 < count D A s
  · rcases pos.elim (count_possible c lo) (count_possible d lo) with
      rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  omega

end LIPM
