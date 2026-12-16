import LipmDesignRegular

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {C D R S : Code} {A I J X : Word} {i j : ℕ} {p : ℕ → ℕ}

private theorem flip_size (A w flips : Word) :
    (A ∩ (w ∆ flips)).card + 2 * ((A ∩ w) ∩ (A ∩ flips)).card =
      (A ∩ w).card + (A ∩ flips).card := by
  let B := A ∩ w
  let T := A ∩ flips
  have eq : A ∩ (w ∆ flips) = (B \ T) ∪ (T \ B) := by
    ext i
    simp only [B,T,mem_inter,mem_symmDiff,mem_union,mem_sdiff]
    tauto
  have dis : Disjoint (B \ T) (T \ B) := by
    intro Z hz hz' i hi
    exact ((mem_sdiff.mp (hz hi)).2 (mem_sdiff.mp (hz' hi)).1).elim
  rw [eq,card_union_of_disjoint dis]
  change (B \ T).card + (T \ B).card + 2 * (B ∩ T).card = B.card + T.card
  have left := card_sdiff_add_card_inter B T
  have right := card_sdiff_add_card_inter T B
  rw [inter_comm T B] at right
  omega

theorem flip_parity (A w v flips : Word) :
    (A ∩ (w ∆ flips)).card % 2 = (A ∩ (v ∆ flips)).card % 2 ↔
    (A ∩ w).card % 2 = (A ∩ v).card % 2 := by
  have a := flip_size A w flips
  have b := flip_size A v flips
  omega

private theorem cell_size {w flips : Word} {f : Word → Word}
    (hp : Set.BijOn p ↑U ↑U)
    (cell : ∀ i ∈ U, p i ∈ f w ↔ i ∈ w ∆ flips)
    (sub : A ⊆ U) :
    (A.image p ∩ f w).card = (A ∩ (w ∆ flips)).card := by
  have eq : A.image p ∩ f w = (A ∩ (w ∆ flips)).image p := by
    ext j
    constructor
    · intro hit
      obtain ⟨h,hj⟩ := mem_inter.mp hit
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i,mem_inter.mpr ⟨hi,(cell i (sub hi)).mp hj⟩,rfl⟩
    intro hit
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
    obtain ⟨ia,iw⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_image_of_mem _ ia,(cell i (sub ia)).mpr iw⟩
  rw [eq]
  exact card_image_of_injOn (hp.2.1.mono (fun _ hi => sub (mem_inter.mp hi).1))

theorem mapped_subset (hp : Set.BijOn p ↑U ↑U) (sub : A ⊆ U) : A.image p ⊆ U := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact hp.1 (sub hi)

/-- Level reversals add the same parity to the product at every run
of a fixed factor subset, so they do not change defining membership. -/
theorem DesignMap.transport (iso : DesignMap R S p) : CarriesDCS R S p := by
  obtain ⟨hp,f,flips,hf,_,cell⟩ := iso
  refine ⟨hp,?_⟩
  intro A sub
  rw [dcs_mem,dcs_mem]
  constructor
  · rintro ⟨_,same⟩
    refine ⟨mapped_subset hp sub,?_⟩
    intro w hw v hv
    obtain ⟨a,ha,rfl⟩ := hf.2.2 hw
    obtain ⟨b,hb,rfl⟩ := hf.2.2 hv
    rw [cell_size hp (cell a ha) sub,cell_size hp (cell b hb) sub,flip_parity]
    exact same a ha b hb
  rintro ⟨_,same⟩
  refine ⟨sub,?_⟩
  intro w hw v hv
  have eq := same _ (hf.1 hw) _ (hf.1 hv)
  rw [cell_size hp (cell w hw) sub,cell_size hp (cell v hv) sub,flip_parity] at eq
  exact eq

theorem dcs_transport (iso : Iso R S) : ∃ p, CarriesDCS R S p := by
  obtain ⟨p,hp⟩ := iso
  exact ⟨p,hp.transport⟩

end LIPM
