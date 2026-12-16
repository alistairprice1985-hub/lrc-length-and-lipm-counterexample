import LipmCheck
import LipmGenerators
import LipmAuditResidue
import LipmAuditReed

namespace LIPM
open Finset
open scoped Classical symmDiff

/-- A basis-free specification of the binary span of the indicated family. -/
def Generates (G : Word → Prop) (C : Code) : Prop :=
  Linear C ∧ (∀ w, G w → w ∈ C) ∧
    ∀ B : Code, Linear B → (∀ w, G w → w ∈ B) → C ⊆ B

def polynomial (w : Word) : Prop := w = U ∨ ∃ i < 5, ∃ j < 5, quad i j = w
def cyclic (w : Word) : Prop := ∃ a < 31, residue a = w

def RM : Code := space rmRows
def QR : Code := space qrRows

theorem rm_facts : Good RM ∧ Linear RM ∧ SelfDual RM :=
  certificates rm_audit (by decide)

theorem qr_facts : Good QR ∧ Linear QR ∧ SelfDual QR :=
  certificates qr_audit (by decide)

theorem rm_generated : Generates polynomial RM := by
  refine ⟨rm_facts.2.1,?_,?_⟩
  · intro w hw
    obtain ⟨n,mem,rfl⟩ := (rm_rows w).mpr hw
    exact row_mem mem
  intro B lin inc
  exact rows_generate lin fun n hn => inc _ ((rm_rows _).mp ⟨n,hn,rfl⟩)

theorem qr_generated : Generates cyclic QR := by
  refine ⟨qr_facts.2.1,?_,?_⟩
  · intro w hw
    obtain ⟨n,mem,rfl⟩ := (residue_rows w).mpr hw
    rcases List.mem_append.mp mem with first|later
    · exact row_mem first
    apply (qr_facts.2.2 _ (mask_fit n)).mpr
    exact perp_rows (mask n) (extra_orthogonal n later)
  intro B lin inc
  exact rows_generate lin fun n hn =>
    inc _ ((residue_rows _).mp ⟨n,List.mem_append.mpr (.inl hn),rfl⟩)

theorem rm_covers : Covered RM := by
  apply covers
  intro v sub even vanish
  apply (rm_facts.2.2 v sub).mpr
  apply perp_rows
  intro n hn
  rcases (rm_rows _).mp ⟨n,hn,rfl⟩ with top|⟨i,hi,j,hj,e⟩
  · rw [top,inter_eq_left.mpr sub]
    exact even
  rw [← e]
  exact vanish i hi j hj

/-- The four specified finite residue points are in no weight-eight word. -/
theorem qr_misses (w : Word) (hw : w ∈ QR) (eight : w.card = 8) : ¬range 4 ⊆ w := by
  have ne : w ≠ ∅ := fun e => by simp [e] at eight
  obtain ⟨a,rfl,p⟩ := audit_sound qr_audit hw ne
  exact (test_sound p).2.2 rfl eight

theorem qr_uncovered : ¬Covered QR := by
  intro covered
  obtain ⟨w,hw,sz,sub⟩ := covered (range 4) (range_mono (by decide : 4 ≤ 32)) (card_range _)
  exact qr_misses w hw sz sub

end LIPM
