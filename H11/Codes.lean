import Maximum
import Redundancy
import WordSum
import Separation

/- Coordinates are named by an arbitrary finite label set U in the infinite type V.
   A word is its support. Addition is symmetric difference. The code D is a
   subspace of the powerset, with no distinguished basis or repair rows. -/
namespace H11
open Finset
open scoped Classical symmDiff

def Recovery (U : Finset V) (D : Finset (Finset V)) (q : ℕ) : Prop :=
  ∀ i ∈ U, ∃ R ⊆ U, i ∉ R ∧ R.card ≤ q-1 ∧
    ∀ x ∈ D, ∀ y ∈ D, (∀ k ∈ R, k ∈ x ↔ k ∈ y) → (i ∈ x ↔ i ∈ y)

def HasCode (b q n : ℕ) : Prop :=
  ∃ (U : Finset V) (D : Finset (Finset V)), U.card = n ∧
    (∀ x ∈ D, x ⊆ U) ∧ ∅ ∈ D ∧ (∀ x ∈ D, ∀ y ∈ D, x ∆ y ∈ D) ∧
    2^U.card ≤ 2^b * D.card ∧ (∀ x ∈ D, x ≠ ∅ → 4 ≤ x.card) ∧ Recovery U D q

private theorem zeroV (v : V) : addV v v = (∅,∅) := by simp [addV]
private theorem addzero (v : V) : addV v (∅,∅) = v := by
  ext x <;> simp [addV,mem_symmDiff]
private theorem eq_of_zero {v w : V} (h : addV v w = (∅,∅)) : v = w := by
  simpa [addzero, cancel] using (congrArg (addV v) h).symm

private theorem join_sub {s t u : Finset V} (hs : s ⊆ u) (ht : t ⊆ u) : s ∆ t ⊆ u := by
  intro x hx
  exact (mem_symmDiff.mp hx).elim (fun h => hs h.1) (fun h => ht h.1)

private theorem xor_insert {i : V} {s : Finset V} (hi : i ∉ s) : {i} ∆ s = insert i s := by
  ext x
  by_cases h : x = i
  · subst x; simp [mem_symmDiff,hi]
  · simp [mem_symmDiff,h]

private theorem two_ne_one (x y z : V) : ({x} : Finset V) ∆ {y} ≠ {z} := by
  intro h
  by_cases e : x = y
  · subst y; simp at h
  rw [xor_insert (by simpa using e)] at h
  have := congrArg Finset.card h
  simp [e] at this

private theorem triple_ne_empty (x y z : V) :
    (({x} : Finset V) ∆ {y}) ∆ {z} ≠ ∅ :=
  fun h => two_ne_one x y z (symmDiff_eq_empty.mp h)

private theorem xor_card (s t : Finset V) : (s ∆ t).card ≤ s.card+t.card := by
  have hs : s ∆ t ⊆ s ∪ t := by
    intro x hx
    exact mem_union.mpr ((mem_symmDiff.mp hx).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  exact (card_le_card hs).trans (card_union_le _ _)

variable {U : Finset V} {D : Finset (Finset V)} {b q n : ℕ}

private theorem recover_form (hq : 0 < q) (hz : ∅ ∈ D) (hr : Recovery U D q)
    (σ : Finset V → V)
    (ha : ∀ x ⊆ U, ∀ y ⊆ U, σ (x ∆ y) = addV (σ x) (σ y))
    (hk : ∀ x ⊆ U, σ x = (∅,∅) ↔ x ∈ D)
    (i : V) (hi : i ∈ U) :
    ∃ f, Light (U.image (fun x => σ {x})) q f ∧ f (σ {i}) := by
  obtain ⟨R,_hR,hiR,hcard,hr'⟩ := hr _ hi
  let T := (U.erase i) \ R
  have htu : T ⊆ U := fun _ hx => mem_of_mem_erase (mem_sdiff.mp hx).1
  let S : Set V := {z | ∃ w ⊆ T, σ w = z}
  have hzero : (∅,∅) ∈ S := ⟨∅,empty_subset _,(hk _ (empty_subset _)).mpr hz⟩
  have hclosed : ∀ x ∈ S, ∀ y ∈ S, addV x y ∈ S := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x ∆ y,join_sub hx hy,ha x (hx.trans htu) y (hy.trans htu)⟩
  have hex : σ {i} ∉ S := by
    rintro ⟨w,hw,he⟩
    have hsu := singleton_subset_iff.mpr hi
    have hmem : {i} ∆ w ∈ D := by
      apply (hk _ (join_sub hsu (hw.trans htu))).mp
      rw [ha _ hsu _ (hw.trans htu),he,zeroV]
    have him : i ∈ ({i} : Finset V) ∆ w := mem_symmDiff.mpr (Or.inl
      ⟨mem_singleton_self _,fun h => (mem_erase.mp (mem_sdiff.mp (hw h)).1).1 rfl⟩)
    have hc : ∀ k ∈ R, k ∈ ({i} : Finset V) ∆ w ↔ k ∈ (∅ : Finset V) := by
      intro k hkr
      have hk' : k ≠ i := by intro heq; subst k; exact hiR hkr
      have hn : k ∉ w := fun h => (mem_sdiff.mp (hw h)).2 hkr
      simp [mem_symmDiff,hk',hn]
    exact notMem_empty i ((hr' _ hmem _ hz hc).mp him)
  obtain ⟨f,hlin,hfi,hvan⟩ := separate hzero hclosed hex
  refine ⟨f,⟨hlin,?_⟩,hfi⟩
  have hs : ((U.image (fun x => σ {x})).filter f) ⊆ (insert i R).image (fun x => σ {x}) := by
    intro x hx
    obtain ⟨hm,hfx⟩ := mem_filter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    apply mem_image_of_mem
    by_contra hn
    have hny : y ∈ T := by
      simp only [mem_insert,not_or] at hn
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn.1,hy⟩,hn.2⟩
    exact hvan _ ⟨{y},singleton_subset_iff.mpr hny,rfl⟩ hfx
  apply (card_le_card hs).trans
  apply card_image_le.trans
  rw [card_insert_of_notMem hiR]
  omega

theorem to_columns (hq : 0 < q) (code : HasCode b q n) : Possible b q n := by
  obtain ⟨U,D,rfl,hu,hz,hc,hb,hd,hr⟩ := code
  obtain ⟨σ,hs,ha,hk⟩ := syndrome_exists hu hz hc hb
  let m := fun x : V => σ {x}
  have inj : Set.InjOn m ↑U := by
    intro x hx y hy he
    by_contra hxy
    have hx' := singleton_subset_iff.mpr (show x ∈ U from hx)
    have hy' := singleton_subset_iff.mpr (show y ∈ U from hy)
    have hmem : {x} ∆ {y} ∈ D := by
      apply (hk _ (join_sub hx' hy')).mp
      change σ {x} = σ {y} at he
      rw [ha _ hx' _ hy',he,zeroV]
    have h4 := hd _ hmem (by simp [hxy])
    have h2 := xor_card {x} {y}
    simp only [card_singleton] at h2
    omega
  refine ⟨b,0,rfl,U.image m, card_image_of_injOn inj,?_,?_,?_⟩
  · intro z hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    exact hs _ (singleton_subset_iff.mpr hx)
  · intro u hu' v hv' huv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv'
    obtain ⟨z,hz',he⟩ := mem_image.mp huv
    have hx' := singleton_subset_iff.mpr hx
    have hy' := singleton_subset_iff.mpr hy
    have hz'' := singleton_subset_iff.mpr hz'
    have hmem : ({x} ∆ {y}) ∆ {z} ∈ D := by
      apply (hk _ (join_sub (join_sub hx' hy') hz'')).mp
      change σ {z} = addV (σ {x}) (σ {y}) at he
      rw [ha _ (join_sub hx' hy') _ hz'',ha _ hx' _ hy',he,zeroV]
    have h4 := hd _ hmem (triple_ne_empty x y z)
    have h2 := xor_card {x} {y}
    have h3 := xor_card ({x} ∆ {y}) {z}
    simp only [card_singleton] at h2 h3
    omega
  · intro z hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
    exact recover_form hq hz hr σ ha hk i hi
private theorem syndrome_empty (σ : Finset V → V)
    (ha : ∀ x ⊆ U, ∀ y ⊆ U, σ (x ∆ y) = addV (σ x) (σ y)) :
    σ ∅ = (∅,∅) := by
  simpa only [show (∅ : Finset V) ∆ ∅ = ∅ by simp,zeroV] using
    (ha ∅ (empty_subset _) ∅ (empty_subset _))

private theorem syndrome_insert (σ : Finset V → V)
    (ha : ∀ x ⊆ U, ∀ y ⊆ U, σ (x ∆ y) = addV (σ x) (σ y))
    (hi : ∀ x ∈ U, σ {x} = x) {i : V} {s : Finset V} (his : i ∉ s)
    (h : insert i s ⊆ U) : σ (insert i s) = addV i (σ s) := by
  have hm := h (mem_insert_self _ _)
  have hh := ha {i} (singleton_subset_iff.mpr hm) s (fun _ hy => h (mem_insert_of_mem hy))
  rw [xor_insert his,hi _ hm] at hh
  exact hh

private theorem dist_four (ht : NoTriple U) (σ : Finset V → V)
    (ha : ∀ x ⊆ U, ∀ y ⊆ U, σ (x ∆ y) = addV (σ x) (σ y))
    (hi : ∀ x ∈ U, σ {x} = x)
    {w : Finset V} (hw : w ⊆ U) (hzero : σ w = (∅,∅)) (hne : w ≠ ∅) :
    4 ≤ w.card := by
  by_contra hsmall
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
  have hxu := hw hx
  have hrest : w.erase x ⊆ U := fun _ h => hw (mem_of_mem_erase h)
  have he : σ (w.erase x) = x := by
    have h := syndrome_insert σ ha hi (notMem_erase x w) (by rw [insert_erase hx]; exact hw)
    rw [insert_erase hx,hzero] at h
    exact (eq_of_zero h.symm).symm
  rcases (w.erase x).eq_empty_or_nonempty with he' | ⟨y,hy⟩
  · rw [he',syndrome_empty σ ha] at he
    exact ht x hxu x hxu (by rw [zeroV,he]; exact hxu)
  have hyu := hrest hy
  have hsmall' : ((w.erase x).erase y).card ≤ 1 := by
    rw [card_erase_of_mem hy,card_erase_of_mem hx]
    omega
  have hh := syndrome_insert σ ha hi (notMem_erase y (w.erase x))
    (by rw [insert_erase hy]; exact hrest)
  rw [insert_erase hy,he] at hh
  rcases Nat.eq_zero_or_pos ((w.erase x).erase y).card with hz|hz
  · rw [card_eq_zero.mp hz,syndrome_empty σ ha,addzero] at hh
    exact (mem_erase.mp hy).1 hh.symm
  obtain ⟨z,hz'⟩ := card_eq_one.mp (show ((w.erase x).erase y).card = 1 by omega)
  have hzu : z ∈ U := hrest (mem_of_mem_erase (a := y) (by rw [hz']; exact mem_singleton_self _))
  rw [hz',hi _ hzu] at hh
  exact ht y hyu z hzu (by rw [← hh]; exact hxu)

private theorem skip (σ : Finset V → V)
    (ha : ∀ x ⊆ U, ∀ y ⊆ U, σ (x ∆ y) = addV (σ x) (σ y))
    (hi : ∀ x ∈ U, σ {x} = x)
    (f : Check) (hf : LinearCheck f) (s : Finset V)
    (hs : s ⊆ U) (hn : ∀ y ∈ s, ¬f y) : ¬f (σ s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [syndrome_empty σ ha]
    have h := hf (∅,∅) (∅,∅)
    rw [zeroV] at h
    exact fun he => (h.mp he).elim (fun z => z.2 he) (fun z => z.2 he)
  | @insert x s hxs ih =>
    rw [syndrome_insert σ ha hi hxs hs,hf]
    have hx := hn x (mem_insert_self _ _)
    have hsub : s ⊆ U := fun _ hy => hs (mem_insert_of_mem hy)
    have hni := ih hsub (fun y hy => hn y (mem_insert_of_mem hy))
    exact fun h => h.elim (fun z => hx z.1) (fun z => hni z.1)

private theorem from_check (hl : Local U q) (σ : Finset V → V)
    (ha : ∀ x ⊆ U, ∀ y ⊆ U, σ (x ∆ y) = addV (σ x) (σ y))
    (hi : ∀ x ∈ U, σ {x} = x) :
    Recovery U (U.powerset.filter (fun w => σ w = (∅,∅))) q := by
  intro i hu
  obtain ⟨f,⟨hf,hw⟩,hfi⟩ := hl i hu
  let R := (U.filter f).erase i
  have him : i ∈ U.filter f := mem_filter.mpr ⟨hu,hfi⟩
  refine ⟨R,fun j hj => (mem_filter.mp (mem_of_mem_erase hj)).1,notMem_erase _ _,?_,?_⟩
  · unfold R
    rw [card_erase_of_mem him]
    omega
  intro x hx y hy hr
  obtain ⟨hx',hex⟩ := mem_filter.mp hx
  obtain ⟨hy',hey⟩ := mem_filter.mp hy
  have hxU := mem_powerset.mp hx'
  have hyU := mem_powerset.mp hy'
  have hs := join_sub hxU hyU
  have hn : i ∉ x ∆ y := by
    intro hm
    have hout : ∀ z ∈ (x ∆ y).erase i, ¬f z := by
      intro z hz hzF
      obtain ⟨hne,hmem⟩ := mem_erase.mp hz
      have hzR : z ∈ R := mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hs hmem,hzF⟩⟩
      exact (mem_symmDiff.mp hmem).elim (fun h => h.2 ((hr _ hzR).mp h.1))
        (fun h => h.2 ((hr _ hzR).mpr h.1))
    have hskip := skip σ ha hi f hf _ (fun _ h => hs (mem_of_mem_erase h)) hout
    have h := syndrome_insert σ ha hi (notMem_erase i (x ∆ y))
      (by rw [insert_erase hm]; exact hs)
    rw [insert_erase hm,ha _ hxU _ hyU,hex,hey,zeroV] at h
    exact hskip ((eq_of_zero h.symm) ▸ hfi)
  exact ⟨fun he => by_contra fun h => hn (mem_symmDiff.mpr (.inl ⟨he,h⟩)),
    fun he => by_contra fun h => hn (mem_symmDiff.mpr (.inr ⟨he,h⟩))⟩

theorem from_columns (h : Possible b q n) : HasCode b q n := by
  obtain ⟨a,d,rfl,C,rfl,hc,ht,hl⟩ := h
  obtain ⟨σ,hs,ha,hi⟩ := word_sum hc
  let D := C.powerset.filter (fun w => σ w = (∅,∅))
  have sub : ∀ w ∈ D, w ⊆ C := fun _ hw => mem_powerset.mp (mem_filter.mp hw).1
  refine ⟨C,D,rfl,sub,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),syndrome_empty σ ha⟩,
    ?_,kernel_size σ hs ha,?_,from_check hl σ ha hi⟩
  · intro x hx y hy
    refine mem_filter.mpr ⟨mem_powerset.mpr (join_sub (sub _ hx) (sub _ hy)),?_⟩
    rw [ha x (sub _ hx) y (sub _ hy),(mem_filter.mp hx).2,(mem_filter.mp hy).2,zeroV]
  · exact fun w hw => dist_four ht σ ha hi (sub _ hw) (mem_filter.mp hw).2

theorem equivalence (hq : 0 < q) : HasCode b q n ↔ Possible b q n :=
  ⟨to_columns hq, from_columns⟩

/-- Exact maximum, with existence of a maximizing column set in one
    affine hyperplane avoiding zero. Includes codes with forced zeros. -/
theorem exact_length (hb : 0 < b) (hq : 0 < q) :
    (∀ n, HasCode b q n → n ≤ bound b q) ∧
    HasCode b q (bound b q) ∧ OddPossible b q (bound b q) := by
  have h := attain hb hq
  exact ⟨fun _ c => upper hq (to_columns hq c),from_columns (possible_of_odd h),h⟩

end H11
