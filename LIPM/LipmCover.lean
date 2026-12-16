import LipmDefs

namespace LIPM
open Finset
open scoped Classical symmDiff

/-- Support of the coordinate monomial, with the diagonal giving a bit. -/
def quad (i j : ℕ) : Word :=
  U.filter fun x => x.testBit i = true ∧ x.testBit j = true

private theorem xor_back (x y : ℕ) : x ^^^ y ^^^ y = x := by
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

private theorem xor_fit {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) : x ^^^ y ∈ U :=
  mem_range.mpr (Nat.xor_lt_two_pow (n := 5) (mem_range.mp hx) (mem_range.mp hy))

private theorem xor_inj (t : ℕ) : Function.Injective (fun x : ℕ => x ^^^ t) := by
  intro x y e
  exact (xor_back x t).symm.trans ((congrArg (fun z => z ^^^ t) e).trans (xor_back y t))

private theorem avoid_pair {a b c d t : ℕ} (cd : c ≠ d)
    (total : t = (a ^^^ b) ^^^ (c ^^^ d)) : a ^^^ b ≠ t := by
  intro eq
  have zero : c ^^^ d = 0 := by
    apply xor_inj (a ^^^ b)
    change (c ^^^ d) ^^^ (a ^^^ b) = 0 ^^^ (a ^^^ b)
    rw [Nat.xor_comm,← total,← eq,Nat.zero_xor]
  exact cd ((xor_back c d).symm.trans (by rw [zero,Nat.zero_xor]))

/-- If the sum is nonzero, it cannot be a difference of two points in
the set. When it is zero, at most sixteen differences have to be avoided. -/
private theorem choose_shift {a b c d : ℕ}
    (sub : ({a,b,c,d} : Word) ⊆ U) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ t ∈ U, (a ^^^ b ^^^ c ^^^ d = 0 ∨ a ^^^ b ^^^ c ^^^ d = t) ∧
      ∀ x ∈ ({a,b,c,d} : Word), ∀ y ∈ ({a,b,c,d} : Word), x ^^^ y ≠ t := by
  let A : Word := {a,b,c,d}
  let s := a ^^^ b ^^^ c ^^^ d
  by_cases zero : s = 0
  · let delta := (A ×ˢ A).image (fun p => p.1 ^^^ p.2)
    have size : A.card = 4 := card_eq_four.mpr ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩
    have small : delta.card < U.card := by
      refine lt_of_le_of_lt card_image_le ?_
      rw [card_product,size,U,card_range]
      decide
    obtain ⟨t,ht,miss⟩ := exists_mem_notMem_of_card_lt_card small
    refine ⟨t,ht,.inl zero,?_⟩
    intro x hx y hy eq
    exact miss (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,eq⟩)
  have fs : s ∈ U := xor_fit (xor_fit (xor_fit (sub (by simp)) (sub (by simp)))
    (sub (by simp))) (sub (by simp))
  refine ⟨s,fs,.inr rfl,?_⟩
  have ab' : a ^^^ b ≠ s := avoid_pair cd (by unfold s; ac_rfl)
  have ac' : a ^^^ c ≠ s := avoid_pair bd (by unfold s; ac_rfl)
  have ad' : a ^^^ d ≠ s := avoid_pair bc (by unfold s; ac_rfl)
  have bc' : b ^^^ c ≠ s := avoid_pair ad (by unfold s; ac_rfl)
  have bd' : b ^^^ d ≠ s := avoid_pair ac (by unfold s; ac_rfl)
  have cd' : c ^^^ d ≠ s := avoid_pair ab (by unfold s; ac_rfl)
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    first | assumption | rw [Nat.xor_self]; exact Ne.symm zero | rw [Nat.xor_comm]; assumption

private def bitPair (a b : Bool) : ℕ := if a = true ∧ b = true then 1 else 0

/-- Two-bit calculation of the derivative of a quadratic monomial.
The sum of the original four projected points is zero or the translation. -/
private theorem bit_parity :
    ∀ a b c d e f g h t u : Bool,
    (((a ^^ b ^^ c ^^ d) = false ∧ (e ^^ f ^^ g ^^ h) = false) ∨
     ((a ^^ b ^^ c ^^ d) = t ∧ (e ^^ f ^^ g ^^ h) = u)) →
    (bitPair a e + (bitPair b f + (bitPair c g + bitPair d h)) +
      (bitPair (a ^^ t) (e ^^ u) + (bitPair (b ^^ t) (f ^^ u) +
      (bitPair (c ^^ t) (g ^^ u) + bitPair (d ^^ t) (h ^^ u))))) % 2 = 0 := by
  decide +kernel

private theorem quad_card {w : Word} (sub : w ⊆ U) (i j : ℕ) :
    (w ∩ quad i j).card = ∑ x ∈ w, bitPair (x.testBit i) (x.testBit j) := by
  have cut : w ∩ quad i j = w.filter (fun x => x.testBit i = true ∧ x.testBit j = true) := by
    ext x
    rw [mem_inter,quad,mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  unfold bitPair
  rw [cut,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]

/-- Every four points are contained in eight points on which each
quadratic monomial has even weight. Orthogonality to the constant and
quadratic monomials suffices to deduce a covering word. -/
theorem covers {C : Code}
    (span : ∀ v ⊆ U, v.card % 2 = 0 →
      (∀ i < 5, ∀ j < 5, (v ∩ quad i j).card % 2 = 0) → v ∈ C) : Covered C := by
  intro A sub size
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp size
  obtain ⟨t,ht,choice,avoid⟩ := choose_shift sub ab ac ad bc bd cd
  let A : Word := {a,b,c,d}
  let B := A.image (fun x => x ^^^ t)
  have inj := (xor_inj t).injOn (s := (↑A : Set ℕ))
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact avoid _ hx _ hy (by rw [Nat.xor_comm y t,xor_back])
  have fit : A ∪ B ⊆ U := by
    apply union_subset sub
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact xor_fit (sub hy) ht
  have eight : (A ∪ B).card = 8 := by
    rw [card_union_of_disjoint dis,show B.card = A.card from card_image_of_injOn inj]
    change A.card = 4 at size
    rw [size]
  refine ⟨A ∪ B,span _ fit (by rw [eight]) ?_,eight,subset_union_left⟩
  intro i _ j _
  rw [quad_card fit,sum_union dis]
  unfold B
  rw [sum_image inj]
  have step := bit_parity (a.testBit i) (b.testBit i) (c.testBit i) (d.testBit i)
    (a.testBit j) (b.testBit j) (c.testBit j) (d.testBit j) (t.testBit i) (t.testBit j)
  have bits (k : ℕ) : (a ^^^ b ^^^ c ^^^ d).testBit k =
      (a.testBit k ^^ b.testBit k ^^ c.testBit k ^^ d.testBit k) := by
    simp only [Nat.testBit_xor]
  have condition :
      (((a ^^^ b ^^^ c ^^^ d).testBit i = false ∧ (a ^^^ b ^^^ c ^^^ d).testBit j = false) ∨
       ((a ^^^ b ^^^ c ^^^ d).testBit i = t.testBit i ∧
        (a ^^^ b ^^^ c ^^^ d).testBit j = t.testBit j)) := by
    rcases choice with zero|eq
    · exact .inl (by simp [zero])
    exact .inr (by rw [eq]; exact ⟨rfl,rfl⟩)
  rw [bits,bits] at condition
  simpa [A,ab,ac,ad,bc,bd,cd] using step condition

end LIPM
