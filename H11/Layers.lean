import Columns
namespace H11
open Finset
open scoped Classical symmDiff

theorem capSum {ι : Type} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact Nat.add_le_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem constantSum {ι : Type} (s : Finset ι) (k : ℕ) : ∑ _i ∈ s, k = s.card * k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, card_insert_of_notMem ha, ih, Nat.succ_mul, Nat.add_comm]

theorem flip {I J : Type} (s : Finset I) (t : Finset J) (v : I → J → ℕ) :
    (∑ i ∈ s, ∑ j ∈ t, v i j) = ∑ j ∈ t, ∑ i ∈ s, v i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [sum_insert ha, sum_add_distrib, ih]

theorem count_if {I : Type} (s : Finset I) (p : I → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  rw [← sum_filter,constantSum,Nat.mul_one]

theorem swapCount {I J : Type} (s : Finset I) (t : Finset J) (p : I → J → Prop)
    [∀ i, DecidablePred (p i)] [∀ j, DecidablePred (fun i => p i j)] :
    ∑ i ∈ s, (t.filter (p i)).card = ∑ j ∈ t, (s.filter fun i => p i j).card := by
  simp_rw [count_if]
  rw [flip]

variable {a h : ℕ} {F : Finset Check} {C : Finset V}

theorem translate_count {s t : Finset Check} (hl : ∀ f ∈ F, LinearCheck f)
    {z : V} (hz : z ∈ cube a h) (hm : mark F z ∆ s = t) :
    (part F (cube a h) s).card ≤ (part F (cube a h) t).card := by
  apply card_le_card_of_injOn (addV z) _ (shift_inj z).injOn
  intro x hx
  obtain ⟨hu,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨cube_add hz hu,by rw [mark_add hl,he,hm]⟩

theorem equal_cells (hc : C ⊆ cube a h) (hl : ∀ f ∈ F, LinearCheck f)
    (hp : Private C F) {s : Finset Check} (hs : s ⊆ F) :
    (part F (cube a h) s).card = (part F (cube a h) ∅).card := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert f s hf ih =>
    obtain ⟨z,hz,he⟩ := hp f (hs (mem_insert_self _ _))
    have hm : mark F z ∆ s = insert f s := by
      rw [he]
      ext g
      simp only [mem_symmDiff,mem_insert,mem_singleton]
      by_cases hgf : g = f
      · subst g; simp [hf]
      · simp [hgf]
    have hm' : mark F z ∆ insert f s = s := by rw [← hm,symmDiff_symmDiff_cancel_left]
    exact (Nat.le_antisymm (translate_count hl (hc hz) hm') (translate_count hl (hc hz) hm)).trans
      (ih (fun _ hy => hs (mem_insert_of_mem hy)))

theorem all_cells (hc : C ⊆ cube a h) (hl : ∀ f ∈ F, LinearCheck f)
    (hp : Private C F) :
    F.card ≤ a + h ∧ ∀ s ⊆ F, (part F (cube a h) s).card = 2^(a+h-F.card) := by
  let A := (part F (cube a h) ∅).card
  have hx : 2^(a+h) = 2^F.card * A := by
    rw [← cube_card,← card_powerset,← constantSum]
    apply (card_eq_sum_card_fiberwise (s := cube a h) (t := F.powerset) (f := mark F)
      (fun x _ => mem_powerset.mpr (filter_subset _ _))).trans
    exact sum_congr rfl (fun _ hs => equal_cells hc hl hp (mem_powerset.mp hs))
  have ha : 0 < A := Nat.pos_of_mul_pos_left (hx ▸ Nat.pow_pos (by decide))
  have hr : F.card ≤ a+h :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [hx]; exact Nat.le_mul_of_pos_right _ ha)
  refine ⟨hr, fun s hs => (equal_cells hc hl hp hs).trans ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := F.card))
  change 2^F.card * A = _
  rw [← hx,← pow_add,Nat.add_sub_of_le hr]

theorem full_layer (hc : C ⊆ cube a h) (hl : ∀ f ∈ F, LinearCheck f)
    (hp : Private C F) (i : ℕ) :
    (layer F (cube a h) i).card = Binary.binom F.card i * 2^(a+h-F.card) := by
  rw [← choose_eq,← card_powersetCard,← constantSum]
  let g := mark F
  have e : layer F (cube a h) i = (cube a h).filter (fun x => g x ∈ powersetCard i F) := by
    ext x
    have hg : g x ⊆ F := filter_subset _ _
    simp [layer,mem_powersetCard,hg,show mark F x = g x from rfl]
  rw [e,← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl (fun s hs => (all_cells hc hl hp).2 s (mem_powersetCard.mp hs).1)

end H11
