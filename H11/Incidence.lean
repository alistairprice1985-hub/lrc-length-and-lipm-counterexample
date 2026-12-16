import Layers
namespace H11
open Finset
open scoped Classical symmDiff

variable {F : Finset Check} {C : Finset V} {a h q : ℕ}

theorem measure (F : Finset Check) (U : Finset V) (i : ℕ) :
    (∑ f ∈ F, ((layer F U i).filter f).card) = i * (layer F U i).card := by
  rw [swapCount F (layer F U i) (fun f x => f x), Nat.mul_comm, ← constantSum]
  exact sum_congr rfl (fun x hx => (mem_filter.mp hx).2)

theorem holes (F : Finset Check) (U : Finset V) (i : ℕ) :
    (∑ f ∈ F, ((layer F U i).filter (fun x => ¬ f x)).card) =
      (F.card-i) * (layer F U i).card := by
  rw [swapCount F (layer F U i) (fun f x => ¬f x), Nat.mul_comm, ← constantSum]
  apply sum_congr rfl
  intro x hx
  have he : (F.filter (fun f => f x)).card = i := (mem_filter.mp hx).2
  have hs := card_filter_add_card_filter_not (s := F) (fun f => f x)
  omega

theorem in_layer {i} (hc : C ⊆ cube a h) :
    layer F C i ⊆ layer F (cube a h) i := by
  intro x hx
  exact mem_filter.mpr ⟨hc (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

/-- Each private column flips just one visible bit and exchanges selected
    and unavailable neighbours. Count all such edges at their upper ends. -/
theorem adjacent (hc : C ⊆ cube a h) (ht : NoTriple C)
    (hl : ∀ f ∈ F, LinearCheck f) (hp : Private C F) (i : ℕ) :
    (i+1) * (layer F C (i+1)).card + (F.card-i) * (layer F C i).card ≤
    (i+1) * (Binary.binom F.card (i+1) * 2^(a+h-F.card)) := by
  rw [← full_layer hc hl hp,← measure,← measure,← holes,← sum_add_distrib]
  apply capSum
  intro f hf
  obtain ⟨z,hz,hmark⟩ := hp f hf
  let W := (layer F (cube a h) (i+1)).filter f
  let S := (layer F C (i+1)).filter f
  have hs : S ⊆ W := fun _ he =>
    mem_filter.mpr ⟨in_layer hc (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have hu : ((layer F C i).filter (fun x => ¬ f x)).card ≤ (W \ S).card := by
    apply card_le_card_of_injOn (addV z) _ (shift_inj z).injOn
    intro x he
    obtain ⟨hx,hfx⟩ := mem_filter.mp he
    obtain ⟨hxc,hxi⟩ := mem_filter.mp hx
    have hn : f ∉ mark F x := fun u => hfx (mem_filter.mp u).2
    have hm : mark F (addV z x) = insert f (mark F x) := by
      rw [mark_add hl,hmark]
      ext k
      by_cases hk : k = f
      · subst k; simp [mem_symmDiff,hn]
      · simp [mem_symmDiff,hk]
    have hfz : f (addV z x) := (mem_filter.mp
        (show f ∈ mark F (addV z x) by rw [hm]; exact mem_insert_self _ _)).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨cube_add (hc hz) (hc hxc),?_⟩,hfz⟩,?_⟩
    · rw [hm,card_insert_of_notMem hn,hxi]
    · exact fun hh => ht z hz x hxc (mem_filter.mp (mem_filter.mp hh).1).1
  have := card_sdiff_add_card_eq_card hs
  change S.card + _ ≤ W.card
  omega

theorem pair_loss (hc : C ⊆ cube a h) (ht : NoTriple C)
    (hl : ∀ f ∈ F, LinearCheck f) (hp : Private C F)
    (h2 : 0 < (layer F C 2).card) :
    (layer F C 1).card ≤ (F.card-1)*2^(a+h-F.card) := by
  obtain ⟨z,hz⟩ := card_pos.mp h2
  obtain ⟨hzC,hm⟩ := mem_filter.mp hz
  obtain ⟨f,g,hfg,hz'⟩ := card_eq_two.mp hm
  have hf : f ∈ F := (mem_filter.mp (show f ∈ mark F z by simp [hz'])).1
  let U := layer F (cube a h) 1
  let S := layer F C 1
  -- Map the whole f-cell into the missing unit columns. Use its own
  -- nonmembers as they stand and translate its members into the g-cell.
  let T := part F (cube a h) {f}
  let e : V → V := fun x => if x ∈ C then addV z x else x
  have em : ∀ x ∈ T, mark F (e x) = if x ∈ C then {g} else {f} := by
    intro x hx
    have he : mark F x = {f} := (mem_filter.mp hx).2
    by_cases hxc : x ∈ C
    · simp only [e,if_pos hxc, mark_add hl,hz',he]
      ext k
      by_cases hk : k = f
      · subst k; simp [mem_symmDiff,hfg]
      · simp [mem_symmDiff,hk]
    · simp [e,hxc,he]
  have hle : T.card ≤ (U \ S).card := by
    apply card_le_card_of_injOn e
    · intro x hx
      have hu : e x ∈ cube a h := by
        unfold e
        split
        · exact cube_add (hc hzC) (mem_filter.mp hx).1
        · exact (mem_filter.mp hx).1
      have hn : e x ∉ C := by
        unfold e
        split
        · exact ht z hzC x (by assumption)
        · assumption
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu, by rw [em x hx]; split <;> simp⟩,
        fun h => hn (mem_filter.mp h).1⟩
    · intro x hx y hy hxy
      have hh := congrArg (mark F) hxy
      rw [em _ hx,em _ hy] at hh
      by_cases hxc : x ∈ C <;> by_cases hyc : y ∈ C
      · exact shift_inj z (by simpa [e,hxc,hyc] using hxy)
      · simp [hxc,hyc,Ne.symm hfg] at hh
      · simp [hxc,hyc,hfg] at hh
      · simpa [e,hxc,hyc] using hxy
  have ucard : U.card = F.card * 2^(a+h-F.card) := by
    rw [show U = _ from rfl,full_layer hc hl hp,← choose_eq,Nat.choose_one_right]
  have tcard : T.card = 2^(a+h-F.card) :=
    (all_cells hc hl hp).2 {f} (singleton_subset_iff.mpr hf)
  have us := card_sdiff_add_card_eq_card (show S ⊆ U from in_layer hc)
  change S.card ≤ _
  rw [Nat.sub_mul, Nat.one_mul]
  omega

theorem threshold (F : Finset Check) (hl : ∀ f ∈ F, (C.filter f).card ≤ q) (t : ℕ) :
    t * C.card ≤ F.card*q + Binary.deficit (fun i => (layer F C i).card) t := by
  have hbudget : ∑ x ∈ C, (mark F x).card ≤ F.card*q := by
    unfold mark
    rw [← constantSum,← swapCount F C (fun f x => f x)]
    exact capSum _ _ _ hl
  have hdef : Binary.deficit (fun i => (layer F C i).card) t =
      ∑ x ∈ C, (t-(mark F x).card) := by
    unfold Binary.deficit
    have hsum : ∀ i, (t-i)*(layer F C i).card =
        ∑ x ∈ C, if (mark F x).card = i then (t-i) else 0 := by
      intro i
      rw [← sum_filter,constantSum,Nat.mul_comm]; rfl
    simp_rw [hsum]
    rw [flip]
    apply sum_congr rfl
    intro x _
    by_cases h : (mark F x).card < t
    · rw [sum_eq_single_of_mem _ (mem_range.mpr h)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
    · rw [sum_eq_zero]; exact (Nat.sub_eq_zero_of_le (by omega)).symm
      intro i hi
      have := mem_range.mp hi
      simp [show (mark F x).card ≠ i by omega]
  rw [hdef,Nat.mul_comm t,← constantSum]
  apply le_trans _ (Nat.add_le_add_right hbudget _)
  rw [← sum_add_distrib]
  exact capSum _ _ _ (fun x _ => by omega)

end H11
