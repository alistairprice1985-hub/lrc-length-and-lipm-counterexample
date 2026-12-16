import LipmSpan
import LipmStrength

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {P : ℕ → Bool} {L : List ℕ} {n : ℕ} {qr : Bool} {w : Word}

/-- A Boolean traversal of a coset covers every word in it. -/
theorem check_sound (pass : check P L n = true) (hw : w ∈ space L) :
    ∃ a, mask a = mask n ∆ w ∧ P a = true := by
  induction L generalizing n w with
  | nil =>
    rw [space,mem_singleton] at hw
    exact ⟨n,by rw [hw]; exact (symmDiff_bot _).symm,pass⟩
  | cons h L ih =>
    rw [check,Bool.and_eq_true] at pass
    rcases split.mp hw with old|⟨z,hz,rfl⟩
    · exact ih pass.1 old
    obtain ⟨a,e,ok⟩ := ih pass.2 hz
    exact ⟨a,by rw [e,mask_add,symmDiff_assoc],ok⟩

/-- A nonempty subset of the rows is split at its first selected row. -/
theorem audit_sound (pass : audit P L = true) (hw : w ∈ space L) (ne : w ≠ ∅) :
    ∃ a, mask a = w ∧ P a = true := by
  induction L with
  | nil => simp [space,ne] at hw
  | cons h L ih =>
    rw [audit,Bool.and_eq_true] at pass
    rcases split.mp hw with old|⟨z,hz,rfl⟩
    · exact ih pass.1 old
    exact check_sound pass.2 hz

theorem test_sound (pass : test qr n = true) :
    allowed (mask n).card ∧ mask n ≠ ∅ ∧
      (qr = true → (mask n).card = 8 → ¬range 4 ⊆ mask n) := by
  simp only [test,mass_ok,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    bne_iff_ne,Bool.not_eq_true'] at pass
  refine ⟨?_,?_,?_⟩
  · unfold allowed
    omega
  · intro e
    rw [e,card_empty] at pass
    omega
  intro eq eight sub
  have h := mask_low n sub
  simp [eq,eight,h] at pass

theorem weight_space (pass : audit (test qr) L = true) :
    ∀ w ∈ space L, allowed w.card := by
  intro w hw
  by_cases e : w = ∅
  · exact Or.inl (by simp [e])
  obtain ⟨a,rfl,p⟩ := audit_sound pass hw e
  exact (test_sound p).1

theorem size_space (pass : audit (test qr) L = true) :
    (space L).card = 2^L.length := by
  induction L with
  | nil => simp [space]
  | cons h L ih =>
    rw [audit,Bool.and_eq_true] at pass
    have inj : Function.Injective (fun w : Word => mask h ∆ w) := by
      intro v w e
      simpa only [cancel] using congrArg (fun x => mask h ∆ x) e
    have dis : Disjoint (space L) ((space L).image (fun w => mask h ∆ w)) := by
      apply disjoint_left.mpr
      intro v hv mem
      obtain ⟨w,hw,rfl⟩ := mem_image.mp mem
      have present : mask h ∈ space L := by
        have eq := (linear_space L).2 _ hv _ hw
        simpa only [symmDiff_assoc,symmDiff_self,symmDiff_bot] using eq
      obtain ⟨a,e,p⟩ := check_sound pass.2 present
      exact (test_sound p).2.1 (by rw [e]; simp)
    rw [space,card_union_of_disjoint dis,card_image_of_injective _ inj,ih pass.1,
      List.length_cons,pow_succ,mul_two]

theorem certificates (pass : audit (test qr) L = true) (len : L.length = 16) :
    Good (space L) ∧ Linear (space L) ∧ SelfDual (space L) := by
  have size : (space L).card = 65536 := by rw [size_space pass,len]; decide
  have wt := weight_space pass
  have fit : ∀ w ∈ space L, w ⊆ U := fun _ hw => fit_space hw
  have lin := linear_space L
  have sd := dual_of_size lin fit size wt
  exact ⟨⟨fit,wt,ones_of_dual sd fit wt,strength_of_dual lin sd size wt⟩,lin,sd⟩

end LIPM
