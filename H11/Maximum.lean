import Envelope
import Incidence
import Construction

namespace H11
open Finset
open scoped Classical symmDiff

/-- Length as a function of redundancy b and allowed check size q. -/
def bound (b q : ℕ) : ℕ :=
  if 2^b ≤ 8*q then min (2^b/2) (q+2^b/4)
  else
    let j := (2^b/q).log2
    max (j*q) ((j+1)*(q+2^(b-j))/3)

theorem projected_bound {b q n j : ℕ} (h : Possible b q n) (hj : 3 ≤ j) (hjb : j ≤ b) :
    n ≤ max (j*q) ((j+1)*(q+2^(b-j))/3) := by
  obtain ⟨a,d,rfl,C,rfl,hc,ht,hl⟩ := h
  obtain ⟨F,hf,hcov,hp⟩ := get_cover hl
  have lin : ∀ f ∈ F, LinearCheck f := fun f hff => (hf f hff).1
  have hex : (layer F C 0).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hm,hz⟩ := mem_filter.mp hx
    obtain ⟨f,hff,hfx⟩ := hcov x hm
    exact (Nat.ne_of_gt (card_pos.mpr (show (mark F x).Nonempty from
      ⟨f,mem_filter.mpr ⟨hff,hfx⟩⟩))) hz
  refine envelope (r := F.card) (fun i => (layer F C i).card) hj hjb
    (all_cells hc lin hp).1 hex ?_ (adjacent hc ht lin hp) (pair_loss hc ht lin hp)
    (threshold F (fun f he => (hf f he).2))
  intro i
  exact (card_le_card (in_layer hc)).trans_eq (full_layer hc lin hp i)

private theorem twice {S T : Finset V} {z : V} (h : S ⊆ T)
    (ht : ∀ x ∈ S, addV z x ∈ T) (hn : ∀ x ∈ S, addV z x ∉ S) :
    2*S.card ≤ T.card := by
  have hu : S.card ≤ (T \ S).card := card_le_card_of_injOn (addV z)
    (fun _ hx => mem_sdiff.mpr ⟨ht _ hx,hn _ hx⟩) (shift_inj z).injOn
  have := card_sdiff_add_card_eq_card h
  omega

theorem basic_bound {b q n : ℕ} (h : Possible b q n) :
    n ≤ min (2^b/2) (q+2^b/4) := by
  obtain ⟨a,d,rfl,C,rfl,hc,ht,hl⟩ := h
  rcases C.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · simp [h0]
  have h1 := twice hc (fun y hy => cube_add (hc hx) (hc hy)) (ht x hx)
  obtain ⟨f,⟨hf,hw⟩,hfx⟩ := hl _ hx
  let K := (cube a d).filter (fun y => ¬ f y)
  let R := C.filter (fun y => ¬ f y)
  have h2 : 2*K.card ≤ (cube a d).card := by
    apply twice (z := x) (filter_subset _ _)
    · exact fun y hy => cube_add (hc hx) (mem_filter.mp hy).1
    · exact fun y hy hz => (mem_filter.mp hz).2
        ((hf x y).mpr (Or.inl ⟨hfx,(mem_filter.mp hy).2⟩))
  have h3 : 2*R.card ≤ K.card := by
    rcases R.eq_empty_or_nonempty with he | ⟨z,hz⟩
    · simp [he]
    obtain ⟨hzc,hzf⟩ := mem_filter.mp hz
    apply twice (z := z)
    · exact fun y hy => mem_filter.mpr ⟨hc (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    · intro y hy
      obtain ⟨hyc,hyf⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨cube_add (hc hzc) (hc hyc),by simp [hf z y,hzf,hyf]⟩
    · exact fun y hy hu => ht _ hzc y (mem_filter.mp hy).1 (mem_filter.mp hu).1
  have h4 : (C.filter f).card + R.card = C.card := card_filter_add_card_filter_not f
  rw [cube_card] at h1 h2
  omega

theorem dyadic {b q : ℕ} (hq : 0 < q) (hs : 8*q < 2^b) :
    let j := (2^b/q).log2
    3 ≤ j ∧ j ≤ b ∧ q ≤ 2^(b-j) ∧ 2^(b-j) < 2*q := by
  let j := (2^b/q).log2
  have hv : 8 ≤ 2^b/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have h₁ : 2^j ≤ 2^b/q := Nat.log2_self_le (by omega)
  have h₂ : 2^b/q < 2^(j+1) := Nat.lt_log2_self
  have h₃ : 3 ≤ j := by
    by_contra ha
    have he : 2^(j+1) ≤ 2^3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
    omega
  have hb : j ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (h₁.trans (Nat.div_le_self _ _))
  have e : 2^b = 2^j * 2^(b-j) := by rw [← pow_add,Nat.add_sub_of_le hb]
  have h₄ := (Nat.le_div_iff_mul_le hq).mp h₁
  have h₅ : 2^b < 2^(j+1)*q := lt_of_not_ge fun hle =>
    (Nat.not_le_of_lt h₂) ((Nat.le_div_iff_mul_le hq).mpr hle)
  rw [e] at h₄
  rw [e,pow_succ, Nat.mul_assoc] at h₅
  exact ⟨h₃,hb,Nat.le_of_mul_le_mul_left h₄ (Nat.pow_pos (by decide)),
    Nat.lt_of_mul_lt_mul_left h₅⟩

theorem upper {b q n : ℕ} (hq : 0 < q) (h : Possible b q n) : n ≤ bound b q := by
  unfold bound
  split
  · exact basic_bound h
  · obtain ⟨hj,hjb,_⟩ := dyadic hq (b := b) (by omega)
    exact projected_bound h hj hjb

theorem monotone_locality {b q q' n : ℕ} (h : OddPossible b q n) (he : q ≤ q') :
    OddPossible b q' n := by
  obtain ⟨a,d,e,C,hn,hc,ht,hl,ho⟩ := h
  refine ⟨a,d,e,C,hn,hc,ht,?_,ho⟩
  intro x hx
  obtain ⟨f,⟨hf,hw⟩,hfx⟩ := hl _ hx
  exact ⟨f,⟨hf,hw.trans he⟩,hfx⟩

theorem large_lower {b q : ℕ} (hb : 0 < b) (hq : 0 < q) (hl : 2^b ≤ 8*q) :
    OddPossible b q (min (2^b/2) (q+2^b/4)) := by
  by_cases h : b = 1
  · subst b
    rw [show min (2^1/2) (q+2^1/4) = 1*1 by omega]
    exact monotone_locality (unit_case (by decide) (by decide)) hq
  have e : 2^b = 4*2^(b-2) := by
    rw [show 4 = 2^2 by rfl,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ b)]
  by_cases h2 : 2^(b-2) ≤ q
  · rw [show min (2^b/2) (q+2^b/4) = 2*2^(b-2) by omega]
    exact monotone_locality (unit_case (by omega) (by omega)) h2
  have h3 : 3 ≤ b := by
    by_contra hh
    have : b = 2 := by omega
    subst b
    simp at h2
    omega
  have f : 2^(b-2) = 2*2^(b-3) := by
    rw [Nat.mul_comm 2,← pow_succ,show b-3+1 = b-2 by omega]
  rw [show min (2^b/2) (q+2^b/4) = 3*2^(b-3) + 3*(q-2^(b-3))/3 by omega]
  exact triple_case h3 (by decide) (by omega) (by omega)

theorem small_lower {b q j : ℕ} (hj : 3 ≤ j) (hjb : j ≤ b)
    (h1 : q ≤ 2^(b-j)) (h2 : 2^(b-j) < 2*q) :
    OddPossible b q (max (j*q) ((j+1)*(q+2^(b-j))/3)) := by
  rcases le_total ((j+1)*(q+2^(b-j))/3) (j*q) with h | h
  · rw [max_eq_left h]
    exact unit_case hjb h1
  rw [max_eq_right h]
  by_cases he : j = b
  · subst b
    simp at h1 h2
    have : q = 1 := by omega
    subst q
    simp at h
    omega
  have e : 2^(b-j) = 2 * 2^(b-(j+1)) := by
    rw [Nat.mul_comm 2,← pow_succ,show b-(j+1)+1 = b-j by omega]
  let A := 2^(b-(j+1))
  have ha : A ≤ q := by unfold A; omega
  have hf : (j+1)*(q+2^(b-j))/3 = (j+1)*A+(j+1)*(q-A)/3 := by
    have hr : q+2^(b-j) = 3*A + (q-A) := by unfold A; omega
    rw [hr,Nat.mul_add,Nat.mul_left_comm (j+1) 3 A]
    omega
  rw [hf]
  exact triple_case (by omega) (by omega) ha (by omega)

theorem attain {b q : ℕ} (hb : 0 < b) (hq : 0 < q) : OddPossible b q (bound b q) := by
  unfold bound
  split
  · exact large_lower hb hq (by assumption)
  · obtain ⟨hj,hjb,h1,h2⟩ := dyadic hq (b := b) (by omega)
    exact small_lower hj hjb h1 h2

theorem column_theorem {b q : ℕ} (hb : 0 < b) (hq : 0 < q) :
    (∀ n, Possible b q n → n ≤ bound b q) ∧ OddPossible b q (bound b q) :=
  ⟨fun _ h => upper hq h, attain hb hq⟩
end H11
