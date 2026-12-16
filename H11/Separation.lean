import Columns

/-!
Separation in the space of finitely supported binary vectors. A countable
exhaustion by finite cubes suffices. At each step enlarge the current
subspace to decide membership of one of x and x + v, still excluding v.
The complement of the union then gives the required linear check.
-/

namespace H11
open Finset
open scoped Classical symmDiff

private theorem sep_comm (x y : V) : addV x y = addV y x := by
  simp only [addV, symmDiff_comm]

private theorem sep_assoc (x y z : V) : addV (addV x y) z = addV x (addV y z) := by
  simp only [addV, symmDiff_assoc]

private theorem sep_exchange (x y z : V) : addV x (addV y z) = addV y (addV x z) := by
  rw [← sep_assoc, sep_comm x y, sep_assoc]

private theorem sep_cancel (x y z : V) :
    addV (addV x y) (addV x z) = addV y z := by
  rw [sep_assoc, sep_exchange y x z, cancel]

private def avoids (v : V) (S : Set V) : Prop :=
  (∅,∅) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, addV x y ∈ S) ∧ v ∉ S

private abbrev SpaceAvoiding (v : V) := {S : Set V // avoids v S}

private theorem enlarge_one {v x : V} (S : SpaceAvoiding v) (h : addV x v ∉ S.val) :
    avoids v {y | y ∈ S.val ∨ addV x y ∈ S.val} := by
  obtain ⟨hz, hc, hv⟩ := S.property
  refine ⟨Or.inl hz, ?_, fun h' => h'.elim hv h⟩
  intro y hy z hz'
  rcases hy with hy | hy <;> rcases hz' with hz' | hz'
  · exact Or.inl (hc _ hy _ hz')
  · right
    rw [sep_exchange]
    exact hc _ hy _ hz'
  · right
    rw [← sep_assoc]
    exact hc _ hy _ hz'
  · have he := hc _ hy _ hz'
    rw [sep_cancel] at he
    exact Or.inl he

private theorem enlarge_finite {v : V} (F : Finset V) (U : SpaceAvoiding v) :
    ∃ T : SpaceAvoiding v, U.val ⊆ T.val ∧
      ∀ x ∈ F, x ∈ T.val ∨ addV x v ∈ T.val := by
  induction F using Finset.induction_on with
  | empty => exact ⟨U, fun _ hx => hx, by simp⟩
  | @insert x F _ ih =>
    obtain ⟨S, hs, hF⟩ := ih
    by_cases h : addV x v ∈ S.val
    · refine ⟨S, hs, ?_⟩
      rw [forall_mem_insert]
      exact ⟨Or.inr h, hF⟩
    let T : SpaceAvoiding v := ⟨_, enlarge_one S h⟩
    have hst : S.val ⊆ T.val := fun _ hy => Or.inl hy
    refine ⟨T, fun _ hy => hst (hs hy), ?_⟩
    rw [forall_mem_insert]
    refine ⟨Or.inl (Or.inr ?_), ?_⟩
    · rw [show addV x x = (∅,∅) by simp [addV]]
      exact S.property.1
    · intro y hy
      exact (hF y hy).imp (fun h' => hst h') (fun h' => hst h')

private theorem sep_bounded (F : Finset ℕ) : ∃ n, F ⊆ range n := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x F _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (x+1) n, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr ((mem_range.mp (hn h)).trans_le (le_max_right _ _))

private theorem sep_cube (x : V) : ∃ n, x ∈ cube n n := by
  obtain ⟨a, ha⟩ := sep_bounded x.1
  obtain ⟨b, hb⟩ := sep_bounded x.2
  refine ⟨max a b, ?_⟩
  simp only [cube, mem_product, mem_powerset]
  exact ⟨fun _ hx => mem_range.mpr ((mem_range.mp (ha hx)).trans_le (le_max_left _ _)),
    fun _ hx => mem_range.mpr ((mem_range.mp (hb hx)).trans_le (le_max_right _ _))⟩

private theorem enlarge_all {v : V} (U : SpaceAvoiding v) :
    ∃ T : SpaceAvoiding v, U.val ⊆ T.val ∧ ∀ x, x ∈ T.val ∨ addV x v ∈ T.val := by
  let step := fun (n : ℕ) (R : SpaceAvoiding v) =>
    Classical.choose (enlarge_finite (cube n n) R)
  let chain : ℕ → SpaceAvoiding v := fun n => Nat.rec U step n
  have spec (n : ℕ) : (chain n).val ⊆ (chain (n+1)).val ∧
      ∀ x ∈ cube n n, x ∈ (chain (n+1)).val ∨ addV x v ∈ (chain (n+1)).val :=
    Classical.choose_spec (enlarge_finite (cube n n) (chain n))
  have mono {n m : ℕ} (h : n ≤ m) : (chain n).val ⊆ (chain m).val := by
    induction m, h using Nat.le_induction with
    | base => exact fun _ hx => hx
    | succ k _ ih => exact fun _ hx => (spec k).1 (ih hx)
  let W : Set V := {x | ∃ n, x ∈ (chain n).val}
  have hW : avoids v W := by
    refine ⟨⟨0, U.property.1⟩, ?_, ?_⟩
    · rintro x ⟨n,hx⟩ y ⟨m,hy⟩
      exact ⟨max n m, (chain (max n m)).property.2.1 x (mono (le_max_left n m) hx)
        y (mono (le_max_right n m) hy)⟩
    · rintro ⟨n,hn⟩
      exact (chain n).property.2.2 hn
  refine ⟨⟨W,hW⟩, fun _ hx => ⟨0,hx⟩, ?_⟩
  intro x
  obtain ⟨n,hn⟩ := sep_cube x
  exact ((spec n).2 x hn).imp (fun hx => ⟨n+1,hx⟩) (fun hx => ⟨n+1,hx⟩)

/-- Separate a vector from an arbitrary subspace by a binary linear check.
The ambient set of coordinates need not have a specified finite bound. -/
theorem separate {S : Set V} {v : V} (hz : (∅,∅) ∈ S)
    (hc : ∀ x ∈ S, ∀ y ∈ S, addV x y ∈ S) (hne : v ∉ S) :
    ∃ f : Check, LinearCheck f ∧ f v ∧ ∀ x ∈ S, ¬ f x := by
  obtain ⟨T, hsub, hsplit⟩ := enlarge_all (v := v) ⟨S, hz, hc, hne⟩
  have hclosed := T.property.2.1
  have mixed (x y : V) (hx : x ∈ T.val) (hy : y ∉ T.val) : addV x y ∉ T.val := by
    intro hu
    have he := hclosed x hx _ hu
    rw [cancel] at he
    exact hy he
  refine ⟨fun x => x ∉ T.val, ?_, T.property.2.2, fun _ hx h => h (hsub hx)⟩
  intro x y
  by_cases hx : x ∈ T.val <;> by_cases hy : y ∈ T.val
  · simp [hx, hy, hclosed x hx y hy]
  · simp [hx, hy, mixed x y hx hy]
  · have h := mixed y x hy hx
    rw [sep_comm] at h
    simp [hx, hy, h]
  · have h := hclosed _ ((hsplit x).resolve_left hx) _ ((hsplit y).resolve_left hy)
    rw [sep_comm x v, sep_comm y v, sep_cancel] at h
    simp [hx, hy, h]

end H11
