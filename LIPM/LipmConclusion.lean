import LipmExamples
import LipmMoment
import LipmDesign

namespace LIPM
open Finset
open scoped Classical symmDiff

/-- The same simultaneous permutation is used at every word length. -/
def Congruent (R S : Code) : Prop :=
  ∃ p : ℕ → ℕ, Set.BijOn p ↑U ↑U ∧
    ∀ i ∈ U, ∀ j ∈ U, ∀ s, entry R i j s = entry S (p i) (p j) s

def ResolutionEight (R : Code) : Prop :=
  (∀ w ∈ DCS R, w ≠ ∅ → 8 ≤ w.card) ∧ ∃ w ∈ DCS R, w.card = 8

theorem necessary {R S : Code} (iso : Iso R S) : Congruent R S := entry_transport iso

theorem groups : DCS RM = RM ∧ DCS QR = QR := by
  obtain ⟨g,l,d⟩ := rm_facts
  obtain ⟨g',l',d'⟩ := qr_facts
  exact ⟨dcs_eq g l d,dcs_eq g' l' d'⟩

/-- Equality also holds for all named triples in the defining groups. -/
theorem agreement {A : Word} (sub : A ⊆ U) (lo : 1 ≤ A.card) (hi : A.card ≤ 3) (s : ℕ) :
    count (DCS RM) A s = count (DCS QR) A s := by
  rw [groups.1,groups.2]
  exact common rm_facts.1 qr_facts.1 sub lo hi s

theorem identical : ∀ i ∈ U, ∀ j ∈ U, ∀ s, entry RM i j s = entry QR i j s := by
  intro i hi j hj s
  have sub : ({i,j} : Word) ⊆ U := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have small := card_insert_le i ({j} : Word)
  rw [card_singleton] at small
  exact agreement sub (card_pos.mpr ⟨i,by simp⟩) (by omega) s

theorem congruent : Congruent RM QR :=
  ⟨id,Set.bijOn_id _,identical⟩

theorem resolution : ResolutionEight RM ∧ ResolutionEight QR := by
  have lower (C : Code) (g : Good C) : ∀ w ∈ C, w ≠ ∅ → 8 ≤ w.card := by
    intro w hw ne
    have e := g.weights w hw
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    unfold allowed at e
    omega
  obtain ⟨w,hw,sz,sub⟩ := rm_covers (range 4) (range_mono (by decide : 4 ≤ 32)) (card_range _)
  have pos : 0 < count RM (range 1) 8 :=
    card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,(range_mono (by decide : 1 ≤ 4)).trans sub,sz⟩⟩
  have e := common rm_facts.1 qr_facts.1 (range_mono (by decide : 1 ≤ 32))
    (by simp) (by simp) 8
  rw [e] at pos
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨hit,_,weight⟩ := mem_filter.mp hz
  unfold ResolutionEight
  rw [groups.1,groups.2]
  exact ⟨⟨lower RM rm_facts.1,w,hw,sz⟩,⟨lower QR qr_facts.1,z,hit,weight⟩⟩

/-- Explicit regular designs with 32 factors and 65,536 distinct runs.
The indicated generators are for their defining groups. The matching
on LIPM entries is the identity, including diagonal cells. -/
theorem counterexample :
    Regular RM ∧ Regular QR ∧ ResolutionEight RM ∧ ResolutionEight QR ∧
    Generates polynomial (DCS RM) ∧ Generates cyclic (DCS QR) ∧
    (∀ i ∈ U, ∀ j ∈ U, ∀ s, entry RM i j s = entry QR i j s) ∧
    Covered (DCS RM) ∧ ¬Covered (DCS QR) ∧ ¬Iso RM QR := by
  obtain ⟨g,l,d⟩ := rm_facts
  obtain ⟨g',l',d'⟩ := qr_facts
  refine ⟨regular g l d,regular g' l' d',resolution.1,resolution.2,
    ?_,?_,identical,?_,?_,not_iso g l d g' l' d' rm_covers qr_uncovered⟩
  · rw [groups.1]
    exact rm_generated
  · rw [groups.2]
    exact qr_generated
  · rw [groups.1]
    exact rm_covers
  rw [groups.2]
  exact qr_uncovered

/-- Failure of sufficiency even on this more restricted class of designs. -/
theorem converse_false :
    ¬ ∀ R S : Code, Regular R → Regular S → ResolutionEight R → ResolutionEight S →
      Congruent R S → Iso R S := by
  intro h
  obtain ⟨a,b,c,d,_,_,_,_,_,ne⟩ := counterexample
  exact ne (h RM QR a b c d congruent)

end LIPM
