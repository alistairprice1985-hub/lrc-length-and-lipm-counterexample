import LipmDesignTransport

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {C D R S : Code} {A I J X : Word} {i j : ℕ} {p : ℕ → ℕ}

theorem factor_preimage (hp : Set.BijOn p ↑U ↑U) (sub : A ⊆ U) :
    ∃ X ⊆ U, X.image p = A := by
  refine ⟨U.filter (fun i => p i ∈ A),filter_subset _ _,?_⟩
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2
  intro hj
  obtain ⟨i,hi,rfl⟩ := hp.2.2 (sub hj)
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hj⟩,rfl⟩

theorem factor_card (hp : Set.BijOn p ↑U ↑U) (sub : A ⊆ U) :
    (A.image p).card = A.card := card_image_of_injOn (hp.2.1.mono (coe_subset.mpr sub))

theorem factor_subset (hp : Set.BijOn p ↑U ↑U) (sub : A ⊆ U) (fit : X ⊆ U)
    (hit : A.image p ⊆ X.image p) : A ⊆ X := by
  intro i hi
  obtain ⟨j,hj,eq⟩ := mem_image.mp (hit (mem_image_of_mem _ hi))
  exact hp.2.1 (fit hj) (sub hi) eq ▸ hj

/-- One factor map preserves every size and containment statistic of
the defining set, simultaneously over all lengths and all factor subsets. -/
theorem CarriesDCS.count_eq (car : CarriesDCS R S p) (sub : A ⊆ U) (s : ℕ) :
    count (DCS R) A s = count (DCS S) (A.image p) s := by
  let B := (DCS R).filter (fun w => A ⊆ w ∧ w.card = s)
  let T := (DCS S).filter (fun w => A.image p ⊆ w ∧ w.card = s)
  have fit (w) (hw : w ∈ B) : w ⊆ U := (dcs_mem.mp (mem_filter.mp hw).1).1
  have inj : Set.InjOn (fun w : Word => w.image p) ↑B := by
    intro w hw v hv eq
    exact Subset.antisymm (factor_subset car.1 (fit _ hw) (fit _ hv) eq.le)
      (factor_subset car.1 (fit _ hv) (fit _ hw) eq.ge)
  have eq : B.image (fun w => w.image p) = T := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      have vu := fit v hv
      obtain ⟨vd,cut,sz⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(car.2 _ vu).mp vd,image_mono p cut,(factor_card car.1 vu).trans sz⟩
    intro hw
    obtain ⟨ws,cut,sz⟩ := mem_filter.mp hw
    obtain ⟨v,vu,rfl⟩ := factor_preimage car.1 (dcs_mem.mp ws).1
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨(car.2 _ vu).mpr ws,factor_subset car.1 sub vu cut,
      (factor_card car.1 vu).symm.trans sz⟩,rfl⟩
  change B.card = T.card
  rw [← eq,card_image_of_injOn inj]

theorem CarriesDCS.entry_eq (car : CarriesDCS R S p) (hi : i ∈ U) (hj : j ∈ U) (s : ℕ) :
    entry R i j s = entry S (p i) (p j) s := by
  have sub : ({i,j} : Word) ⊆ U := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  simpa only [entry,image_insert,image_singleton] using car.count_eq sub s

theorem entry_transport (iso : Iso R S) :
    ∃ p : ℕ → ℕ, Set.BijOn p ↑U ↑U ∧
      ∀ i ∈ U, ∀ j ∈ U, ∀ s, entry R i j s = entry S (p i) (p j) s := by
  obtain ⟨p,car⟩ := dcs_transport iso
  exact ⟨p,car.1,fun _ hi _ hj s => car.entry_eq hi hj s⟩

end LIPM
