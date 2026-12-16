import LipmDesignColumns

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {C D R S : Code} {A I J X : Word} {i j : ℕ} {p : ℕ → ℕ}

theorem projection_inj (g : Good C)
    (outside : ∀ j ∈ U \ I, ∃ J ⊆ I, ∀ w ∈ C, j ∈ w ↔ (w ∩ J).card % 2 = 1) :
    Set.InjOn (fun w : Word => w ∩ I) ↑C := by
  intro w hw v hv eq
  change w ∩ I = v ∩ I at eq
  ext i
  by_cases iu : i ∈ U
  · by_cases hit : i ∈ I
    · simpa [hit] using (show i ∈ w ∩ I ↔ i ∈ v ∩ I by rw [eq])
    obtain ⟨J,sub,read⟩ := outside i (mem_sdiff.mpr ⟨iu,hit⟩)
    have same : w ∩ J = v ∩ J := by
      have h := congrArg (fun A => A ∩ J) eq
      simpa only [inter_assoc,inter_eq_right.mpr sub] using h
    rw [read w hw,read v hv,same]
  exact iff_of_false (fun m => iu (g.fit w hw m)) (fun m => iu (g.fit v hv m))

theorem complement_inj (g : Good C) (lin : Linear C)
    (free : ∀ w ∈ C, w ⊆ I → w = ∅) :
    Set.InjOn (fun w : Word => w ∩ (U \ I)) ↑C := by
  intro w hw v hv eq
  change w ∩ (U \ I) = v ∩ (U \ I) at eq
  apply symmDiff_eq_empty.mp
  apply free _ (lin.2 w hw v hv)
  intro i hi
  by_contra out
  rcases mem_symmDiff.mp hi with h|h
  · have hit : i ∈ w ∩ (U \ I) := mem_inter.mpr ⟨h.1,mem_sdiff.mpr ⟨g.fit w hw h.1,out⟩⟩
    rw [eq] at hit
    exact h.2 (mem_inter.mp hit).1
  have hit : i ∈ v ∩ (U \ I) := mem_inter.mpr ⟨h.1,mem_sdiff.mpr ⟨g.fit v hv h.1,out⟩⟩
  rw [← eq] at hit
  exact h.2 (mem_inter.mp hit).1

private theorem patterns_subset (C : Code) (I : Word) :
    C.image (fun w => w ∩ I) ⊆ I.powerset := by
  intro A ha
  obtain ⟨w,_,rfl⟩ := mem_image.mp ha
  exact mem_powerset.mpr inter_subset_right

private theorem projection_size (g : Good C)
    (inj : Set.InjOn (fun w : Word => w ∩ I) ↑C) : 16 ≤ I.card := by
  have bound := card_le_card (patterns_subset C I)
  rw [card_image_of_injOn inj,run_count g,card_powerset] at bound
  by_contra small
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : I.card ≤ 15)
  norm_num at le
  omega

/-- The two injective projections squeeze the free coordinates to size
16. All settings then occur by equality of the cardinalities. -/
theorem regular (g : Good C) (lin : Linear C) (sd : SelfDual C) : Regular C := by
  obtain ⟨I,sub,free,outside⟩ := free_columns g sd
  have inj := projection_inj g outside
  have lo := projection_size g inj
  have hi := projection_size g (complement_inj g lin free)
  have total := card_sdiff_add_card_eq_card sub
  have num : U.card = 32 := card_range 32
  have sz : I.card = 16 := by omega
  have all : C.image (fun w => w ∩ I) = I.powerset := by
    apply eq_of_subset_of_card_le (patterns_subset C I)
    rw [card_image_of_injOn inj,run_count g,card_powerset,sz]
    decide
  refine ⟨g.fit,run_count g,?_,fun _ hi _ hj ne => distinct_columns g hi hj ne,
    ⟨I,sub,sz,by omega,?_,outside⟩⟩
  · intro i hi
    exact ⟨⟨U,g.ones,hi⟩,⟨∅,lin.1,notMem_empty _⟩⟩
  refine ⟨fun w _ => mem_powerset.mpr inter_subset_right,inj,?_⟩
  intro A ha
  have mem : A ∈ I.powerset := ha
  rw [← all] at mem
  exact mem_image.mp mem

end LIPM
