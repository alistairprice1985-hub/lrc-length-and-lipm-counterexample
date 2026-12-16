import Columns

/-!
A syndrome representation from a bound on binary redundancy.

Start with the zero map on D. Whenever the current domain E misses w,
adjoin its disjoint translate w + E. Extend the map by appending one
fresh bit which distinguishes the two cosets. Each step doubles the domain
and leaves the kernel equal to D. The cardinality bound ensures that b
bits suffice to cover the full word space.
-/

namespace H11
open Finset
open scoped Classical symmDiff

private theorem xor_exchange {α : Type} [DecidableEq α] (x y z : Finset α) :
    x ∆ (y ∆ z) = y ∆ (x ∆ z) := by
  rw [← symmDiff_assoc, symmDiff_comm x y, symmDiff_assoc]

private theorem xor_cancel {α : Type} [DecidableEq α] (x y z : Finset α) :
    (x ∆ y) ∆ (x ∆ z) = y ∆ z := by
  rw [symmDiff_assoc, xor_exchange y x z, symmDiff_symmDiff_cancel_left]

private theorem xor_contained {U x y : Finset V} (hx : x ⊆ U) (hy : y ⊆ U) :
    x ∆ y ⊆ U := by
  intro _ ha
  exact (mem_symmDiff.mp ha).elim (fun h => hx h.1) (fun h => hy h.1)

private structure PartialMap (U : Finset V) (D E : Finset (Finset V))
    (k : ℕ) (s : Finset V → Finset ℕ) : Prop where
  small : ∀ x ∈ E, x ⊆ U
  zero : ∅ ∈ E
  closed : ∀ x ∈ E, ∀ y ∈ E, x ∆ y ∈ E
  sub : D ⊆ E
  bits : ∀ x ∈ E, s x ⊆ range k
  add : ∀ x ∈ E, ∀ y ∈ E, s (x ∆ y) = s x ∆ s y
  ker : ∀ x ∈ E, s x = ∅ ↔ x ∈ D

private theorem double_domain {U w : Finset V} {D E : Finset (Finset V)}
    {k : ℕ} {s : Finset V → Finset ℕ} (h : PartialMap U D E k s)
    (hw : w ⊆ U) (hne : w ∉ E) :
    ∃ E' s', PartialMap U D E' (k+1) s' ∧ E'.card = 2 * E.card := by
  let E' := E ∪ E.image (fun x => w ∆ x)
  let t (x : Finset V) := if x ∈ E then s x else ({k} : Finset ℕ) ∆ s (w ∆ x)
  have out (x) (hx : x ∈ E) : w ∆ x ∉ E := by
    intro hu
    have he := h.closed x hx _ hu
    rw [symmDiff_comm w x, symmDiff_symmDiff_cancel_left] at he
    exact hne he
  have sub : E ⊆ E' := fun _ hx => mem_union.mpr (Or.inl hx)
  have translated (x) (hx : x ∈ E) : w ∆ x ∈ E' :=
    mem_union.mpr (Or.inr (mem_image.mpr ⟨x,hx,rfl⟩))
  have old (x) (hx : x ∈ E) : t x = s x := if_pos hx
  have fresh (x) (hx : x ∈ E) : t (w ∆ x) = ({k} : Finset ℕ) ∆ s x := by
    simp only [t, if_neg (out x hx), symmDiff_symmDiff_cancel_left]
  have size : E'.card = 2 * E.card := by
    have disj : Disjoint E (E.image (fun x => w ∆ x)) := by
      rw [Finset.disjoint_left]
      intro x hx hmem
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hmem
      exact out y hy hx
    have inj : Function.Injective (fun x : Finset V => w ∆ x) := by
      intro x y he
      have he' := congrArg (fun z => w ∆ z) he
      simpa only [symmDiff_symmDiff_cancel_left] using he'
    unfold E'
    rw [card_union_of_disjoint disj, card_image_of_injective _ inj, Nat.two_mul]
  have add (x) (hx : x ∈ E') (y) (hy : y ∈ E') :
      x ∆ y ∈ E' ∧ t (x ∆ y) = t x ∆ t y := by
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hy with hy | hy
      · refine ⟨sub (h.closed _ hx _ hy), ?_⟩
        rw [old _ (h.closed _ hx _ hy), old _ hx, old _ hy, h.add _ hx _ hy]
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        rw [xor_exchange x w z]
        refine ⟨translated _ (h.closed _ hx _ hz), ?_⟩
        rw [fresh _ (h.closed _ hx _ hz), old _ hx, fresh _ hz, h.add _ hx _ hz,
          xor_exchange]
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hy with hy | hy
      · rw [symmDiff_assoc]
        refine ⟨translated _ (h.closed _ hz _ hy), ?_⟩
        rw [fresh _ (h.closed _ hz _ hy), fresh _ hz, old _ hy, h.add _ hz _ hy,
          symmDiff_assoc]
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
        rw [xor_cancel]
        refine ⟨sub (h.closed _ hz _ hu), ?_⟩
        rw [old _ (h.closed _ hz _ hu), fresh _ hz, fresh _ hu, h.add _ hz _ hu,
          xor_cancel]
  have point (x) (hx : x ∈ E') :
      x ⊆ U ∧ t x ⊆ range (k+1) ∧ (t x = ∅ ↔ x ∈ D) := by
    rcases mem_union.mp hx with hx | hx
    · rw [old _ hx]
      refine ⟨h.small _ hx, ?_, h.ker _ hx⟩
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (h.bits _ hx hi)))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [fresh _ hy]
      refine ⟨xor_contained hw (h.small _ hy), ?_, ?_⟩
      · intro i hi
        rcases mem_symmDiff.mp hi with ha | ha
        · rw [mem_singleton.mp ha.1]
          exact mem_range.mpr (Nat.lt_succ_self _)
        · exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (h.bits _ hy ha.1)))
      · have hk : k ∉ s y := fun hk => Nat.lt_irrefl _ (mem_range.mp (h.bits _ hy hk))
        have hin : k ∈ ({k} : Finset ℕ) ∆ s y :=
          mem_symmDiff.mpr (Or.inl ⟨mem_singleton_self _, hk⟩)
        refine iff_of_false ?_ (fun hd => out _ hy (h.sub hd))
        intro he
        rw [he] at hin
        exact notMem_empty _ hin
  exact ⟨E',t,⟨fun x hx => (point x hx).1, sub h.zero,
    fun x hx y hy => (add x hx y hy).1, fun _ hx => sub (h.sub hx),
    fun x hx => (point x hx).2.1, fun x hx y hy => (add x hx y hy).2,
    fun x hx => (point x hx).2.2⟩,size⟩

private theorem complete_domain {U : Finset V} {D E : Finset (Finset V)}
    {b k : ℕ} {s : Finset V → Finset ℕ} (h : PartialMap U D E k s)
    (hb : 2^U.card ≤ 2^b * E.card) :
    ∃ t, PartialMap U D U.powerset (k+b) t := by
  induction b generalizing E k s with
  | zero =>
    have hsub : E ⊆ U.powerset := fun _ hx => mem_powerset.mpr (h.small _ hx)
    have he : E = U.powerset := by
      apply eq_of_subset_of_card_le hsub
      simpa only [card_powerset, Nat.pow_zero, Nat.one_mul] using hb
    rw [← he, Nat.add_zero]
    exact ⟨s,h⟩
  | succ b ih =>
    by_cases hfull : ∀ w ⊆ U, w ∈ E
    · have he : E = U.powerset := by
        ext x
        exact ⟨fun hx => mem_powerset.mpr (h.small x hx), fun hx => hfull x (mem_powerset.mp hx)⟩
      rw [← he]
      refine ⟨s, h.small, h.zero, h.closed, h.sub, ?_, h.add, h.ker⟩
      intro x hx i hi
      exact mem_range.mpr ((mem_range.mp (h.bits _ hx hi)).trans_le (Nat.le_add_right _ _))
    have hex : ∃ w, w ⊆ U ∧ w ∉ E := by
      by_contra hn
      exact hfull (fun w hw => by_contra fun hwe => hn ⟨w,hw,hwe⟩)
    obtain ⟨w,hw,hne⟩ := hex
    obtain ⟨E',t,ht,he⟩ := double_domain h hw hne
    have hb' : 2^U.card ≤ 2^b * E'.card := by
      rw [he, ← Nat.mul_assoc, ← Nat.pow_succ]
      exact hb
    rw [show k+(b+1) = k+1+b by omega]
    exact ih ht hb'

/-- Every binary linear code on U with at most b bits of redundancy is the
kernel, on words supported in U, of a linear syndrome with at most b bits. -/
theorem syndrome_exists {U : Finset V} {D : Finset (Finset V)} {b : ℕ}
    (hu : ∀ x ∈ D, x ⊆ U) (hz : ∅ ∈ D)
    (hc : ∀ x ∈ D, ∀ y ∈ D, x ∆ y ∈ D)
    (hb : 2^U.card ≤ 2^b * D.card) :
    ∃ σ : Finset V → V, (∀ x ⊆ U, σ x ∈ cube b 0) ∧
      (∀ x ⊆ U, ∀ y ⊆ U, σ (x ∆ y) = addV (σ x) (σ y)) ∧
      (∀ x ⊆ U, σ x = (∅,∅) ↔ x ∈ D) := by
  have start : PartialMap U D D 0 (fun _ => ∅) :=
    ⟨hu, hz, hc, fun _ hx => hx, by simp, by simp, fun _ hx => iff_of_true rfl hx⟩
  obtain ⟨t,ht⟩ := complete_domain start hb
  rw [Nat.zero_add] at ht
  refine ⟨fun x => (t x, ∅), ?_, ?_, ?_⟩
  · intro x hx
    exact mem_product.mpr ⟨mem_powerset.mpr (ht.bits _ (mem_powerset.mpr hx)),
      mem_powerset.mpr (empty_subset _)⟩
  · intro x hx y hy
    simp [addV, ht.add _ (mem_powerset.mpr hx) _ (mem_powerset.mpr hy)]
  · intro x hx
    simpa using ht.ker _ (mem_powerset.mpr hx)

end H11
