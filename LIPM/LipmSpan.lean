import LipmMass
import LipmDual

namespace LIPM
open Finset
open scoped Classical symmDiff

/-- Binary span, with a word represented by its support. -/
def space : List ℕ → Code
  | [] => {∅}
  | h :: t => space t ∪ (space t).image (fun w => mask h ∆ w)

variable {L : List ℕ} {v w z : Word} {h : ℕ}

theorem split : w ∈ space (h::L) ↔
    w ∈ space L ∨ ∃ y ∈ space L, mask h ∆ y = w := by
  rw [space,mem_union,mem_image]

theorem fit_space (hw : w ∈ space L) : w ⊆ U := by
  induction L generalizing w with
  | nil =>
    rw [space,mem_singleton] at hw
    exact hw.symm ▸ empty_subset _
  | cons h L ih =>
    rcases split.mp hw with old|⟨y,hy,rfl⟩
    · exact ih old
    exact xor_sub (mask_fit _) (ih hy)

theorem zero_space (L : List ℕ) : ∅ ∈ space L := by
  induction L with
  | nil => simp [space]
  | cons h L ih => exact split.mpr (.inl ih)

theorem row_mem (mem : h ∈ L) : mask h ∈ space L := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rcases List.mem_cons.mp mem with rfl|old
    · exact split.mpr (.inr ⟨∅,zero_space _,by simp⟩)
    exact split.mpr (.inl (ih old))

theorem cross (v w z : Word) : w ∆ (v ∆ z) = v ∆ (w ∆ z) := by
  rw [← symmDiff_assoc,symmDiff_comm w v,symmDiff_assoc]

theorem linear_space (L : List ℕ) : Linear (space L) := by
  refine ⟨zero_space _,?_⟩
  induction L with
  | nil => simp [space]
  | cons h L ih =>
    intro w hw z hz
    rw [split] at hw hz ⊢
    rcases hw with a|⟨x,a,rfl⟩ <;> rcases hz with b|⟨y,b,rfl⟩
    · exact .inl (ih _ a _ b)
    · exact .inr ⟨_,ih _ a _ b,(cross _ _ _).symm⟩
    · exact .inr ⟨_,ih _ a _ b,(symmDiff_assoc _ _ _).symm⟩
    · rw [symmDiff_assoc,cross (mask h) x,cancel]
      exact .inl (ih _ a _ b)

theorem rows_generate {B : Code} (lin : Linear B) (inc : ∀ n ∈ L, mask n ∈ B) :
    space L ⊆ B := by
  induction L with
  | nil => simpa [space] using lin.1
  | cons h L ih =>
    have old := ih (fun n hn => inc n (List.mem_cons_of_mem _ hn))
    intro w hw
    rcases split.mp hw with a|⟨x,hx,rfl⟩
    · exact old a
    exact lin.2 _ (inc h (List.mem_cons_self ..)) _ (old hx)

/-- To test orthogonality it suffices to test the given list. -/
theorem perp_rows (v : Word) (agree : ∀ n ∈ L, (v ∩ mask n).card % 2 = 0) :
    ∀ w ∈ space L, (v ∩ w).card % 2 = 0 := by
  induction L with
  | nil => simp [space]
  | cons h L ih =>
    have old := ih (fun n hn => agree n (List.mem_cons_of_mem _ hn))
    intro w hw
    rcases split.mp hw with a|⟨x,hx,rfl⟩
    · exact old _ a
    rw [inter_xor]
    have p := agree h (List.mem_cons_self ..)
    have b := old x hx
    have e := xor_size (v ∩ mask h) (v ∩ x)
    omega

end LIPM
