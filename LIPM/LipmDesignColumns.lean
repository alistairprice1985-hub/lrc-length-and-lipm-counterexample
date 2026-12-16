import LipmDesignDefs

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {C D R S : Code} {A I J X : Word} {i j : ℕ} {p : ℕ → ℕ}

theorem dcs_mem : A ∈ DCS R ↔ A ⊆ U ∧
    ∀ w ∈ R, ∀ v ∈ R, (A ∩ w).card % 2 = (A ∩ v).card % 2 := by
  rw [DCS,mem_filter,mem_powerset]

theorem dcs_eq (g : Good C) (lin : Linear C) (sd : SelfDual C) : DCS C = C := by
  ext A
  rw [dcs_mem]
  constructor
  · rintro ⟨sub,same⟩
    apply (sd A sub).mpr
    intro w hw
    simpa using same w hw ∅ lin.1
  intro ha
  have sub := g.fit A ha
  have even := (sd A sub).mp ha
  exact ⟨sub,fun w hw v hv => (even w hw).trans (even v hv).symm⟩

theorem run_count (g : Good C) : C.card = 65536 := by
  simpa using g.strength ∅ (empty_subset _) (by simp)

theorem distinct_columns (g : Good C) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) :
    (∃ w ∈ C, i ∈ w ∧ j ∉ w) ∧ (∃ w ∈ C, i ∈ w ∧ j ∈ w) := by
  refine ⟨?_,⟨U,g.ones,hi,hj⟩⟩
  by_contra bad
  have hit (w) (hw : w ∈ C) (iw : i ∈ w) : j ∈ w := by
    by_contra miss
    exact bad ⟨w,hw,iw,miss⟩
  have eq : C.filter (fun w => ({i} : Word) ⊆ w) =
      C.filter (fun w => ({i,j} : Word) ⊆ w) := by
    ext w
    simp only [mem_filter,insert_subset_iff,singleton_subset_iff]
    exact ⟨fun h => ⟨h.1,h.2,hit w h.1 h.2⟩,fun h => ⟨h.1,h.2.1⟩⟩
  have one := g.strength {i} (singleton_subset_iff.mpr hi) (by simp)
  have two := g.strength {i,j} (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
    (by rw [card_pair_eq_two_iff.mpr ne]; decide)
  rw [eq,card_singleton] at one
  rw [card_pair_eq_two_iff.mpr ne] at two
  norm_num at one two
  omega

private theorem outside_parity (g : Good C) (sd : SelfDual C)
    (cut : A ⊆ insert j I) (ha : A ∈ C) (hit : j ∈ A) :
    ∃ J ⊆ I, ∀ w ∈ C, j ∈ w ↔ (w ∩ J).card % 2 = 1 := by
  refine ⟨A.erase j,?_,?_⟩
  · intro i hi
    obtain ⟨ne,ia⟩ := mem_erase.mp hi
    exact (mem_insert.mp (cut ia)).resolve_left ne
  intro w hw
  have even := (sd w (g.fit w hw)).mp hw A ha
  have eq : w ∩ A.erase j = (w ∩ A).erase j := by
    ext i
    simp only [mem_inter,mem_erase]
    tauto
  rw [eq]
  by_cases m : j ∈ w
  · have inA := mem_inter.mpr ⟨m,hit⟩
    have pos := card_pos.mpr (show (w ∩ A).Nonempty from ⟨j,inA⟩)
    rw [card_erase_of_mem inA,iff_true_intro m,true_iff]
    omega
  rw [erase_eq_of_notMem (fun h => m (mem_inter.mp h).1),even]
  simp [m]

/-- A maximal subset supporting no nonempty defining word. Maximality
produces a defining relation for each remaining factor separately. -/
theorem free_columns (g : Good C) (sd : SelfDual C) :
    ∃ I ⊆ U, (∀ w ∈ C, w ⊆ I → w = ∅) ∧
      ∀ j ∈ U \ I, ∃ J ⊆ I, ∀ w ∈ C, j ∈ w ↔ (w ∩ J).card % 2 = 1 := by
  let candidates := U.powerset.filter (fun I => ∀ w ∈ C, w ⊆ I → w = ∅)
  have has : candidates.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    exact fun _ _ sub => Subset.antisymm sub (empty_subset _)
  obtain ⟨I,hi,maximal⟩ := exists_max_image candidates card has
  obtain ⟨iu,free⟩ := mem_filter.mp hi
  have sub := mem_powerset.mp iu
  refine ⟨I,sub,free,?_⟩
  intro j hj
  obtain ⟨ju,out⟩ := mem_sdiff.mp hj
  have found : ∃ A ∈ C, A ⊆ insert j I ∧ j ∈ A := by
    by_contra no
    have bigger : insert j I ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨ju,sub⟩),?_⟩
      intro A ha cut
      refine free A ha ?_
      intro i hi
      exact (mem_insert.mp (cut hi)).resolve_left
        (fun e => no ⟨A,ha,cut,e ▸ hi⟩)
    have bound := maximal _ bigger
    rw [card_insert_of_notMem out] at bound
    omega
  obtain ⟨A,ha,cut,hit⟩ := found
  exact outside_parity g sd cut ha hit

end LIPM
