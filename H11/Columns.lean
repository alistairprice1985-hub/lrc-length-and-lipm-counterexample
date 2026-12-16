import Binary
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- Binary vectors are supports in two blocks of coordinates. The split is
   arbitrary and does not restrict the checks, which can mix both blocks. -/
namespace H11
open Finset
open scoped Classical symmDiff
abbrev V := Finset ℕ × Finset ℕ
abbrev Check := V → Prop

def cube (a h : ℕ) : Finset V :=
  (range a).powerset ×ˢ (range h).powerset

def addV (x y : V) : V := (x.1 ∆ y.1, x.2 ∆ y.2)

def LinearCheck (f : Check) : Prop :=
  ∀ x y, f (addV x y) ↔ (f x ∧ ¬f y) ∨ (f y ∧ ¬f x)

def NoTriple (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, addV x y ∉ C

def Light (C : Finset V) (q : ℕ) (f : Check) : Prop :=
  LinearCheck f ∧ (C.filter f).card ≤ q

def Local (C : Finset V) (q : ℕ) : Prop :=
  ∀ x ∈ C, ∃ f, Light C q f ∧ f x

def Possible (b q n : ℕ) : Prop :=
  ∃ a h : ℕ, a + h = b ∧ ∃ C : Finset V, C.card = n ∧
    C ⊆ cube a h ∧ NoTriple C ∧ Local C q

def OddPossible (b q n : ℕ) : Prop :=
  ∃ a h : ℕ, a + h = b ∧ ∃ C : Finset V, C.card = n ∧
    C ⊆ cube a h ∧ NoTriple C ∧ Local C q ∧
      ∃ f, LinearCheck f ∧ ∀ x ∈ C, f x

theorem possible_of_odd {b q n} (u : OddPossible b q n) : Possible b q n := by
  obtain ⟨a,h,e,C,ec,hc,ht,hl,_⟩ := u
  exact ⟨a,h,e,C,ec,hc,ht,hl⟩

theorem cube_card (a h : ℕ) : (cube a h).card = 2 ^ (a + h) := by
  simp [cube, pow_add]

theorem cube_add {a h : ℕ} {x y : V}
    (hx : x ∈ cube a h) (hy : y ∈ cube a h) : addV x y ∈ cube a h := by
  simp only [cube, mem_product, mem_powerset] at hx hy ⊢
  exact ⟨fun _ he => (mem_symmDiff.mp he).elim (fun g => hx.1 g.1) (fun g => hy.1 g.1),
    fun _ he => (mem_symmDiff.mp he).elim (fun g => hx.2 g.1) (fun g => hy.2 g.1)⟩

theorem cancel (x y : V) : addV x (addV x y) = y := by
  simp [addV, symmDiff_symmDiff_cancel_left]

theorem shift_inj (x : V) : Function.Injective (addV x) :=
  Function.LeftInverse.injective (g := addV x) (cancel x)

noncomputable def mark (F : Finset Check) (x : V) := F.filter (fun f => f x)
noncomputable def part (F : Finset Check) (U : Finset V) (s : Finset Check) :=
  U.filter (fun x => mark F x = s)
noncomputable def layer (F : Finset Check) (U : Finset V) (i : ℕ) :=
  U.filter (fun x => (mark F x).card = i)

def Covers (C : Finset V) (F : Finset Check) : Prop :=
  ∀ x ∈ C, ∃ f ∈ F, f x

def Private (C : Finset V) (F : Finset Check) : Prop :=
  ∀ f ∈ F, ∃ x ∈ C, mark F x = {f}

theorem get_cover {C : Finset V} {q : ℕ} (hl : Local C q) :
    ∃ F : Finset Check, (∀ f ∈ F, Light C q f) ∧ Covers C F ∧ Private C F := by
  have hex : ∃ n, ∃ F : Finset Check, F.card = n ∧ (∀ f ∈ F, Light C q f) ∧ Covers C F := by
    have aux : ∀ S : Finset V, S ⊆ C → ∃ F : Finset Check, (∀ f ∈ F, Light C q f) ∧ Covers S F := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact fun _ => ⟨∅, by simp, by simp [Covers]⟩
      | @insert a S _ ih =>
        intro hs
        obtain ⟨f,hf,ha⟩ := hl a (hs (mem_insert_self _ _))
        obtain ⟨G,hg,hcov⟩ := ih (fun _ hy => hs (mem_insert_of_mem hy))
        refine ⟨insert f G, ?_, ?_⟩
        · simp only [forall_mem_insert]
          exact ⟨hf,hg⟩
        · intro y hy
          rcases mem_insert.mp hy with rfl | h
          · exact ⟨f, mem_insert_self _ _,ha⟩
          obtain ⟨g,hg',hy'⟩ := hcov _ h
          exact ⟨g,mem_insert_of_mem hg',hy'⟩
    obtain ⟨F,h⟩ := aux C (by exact fun _ x => x)
    exact ⟨_,F,rfl,h⟩
  obtain ⟨F,he,hlit,hc⟩ := Nat.find_spec hex
  refine ⟨F,hlit,hc,?_⟩
  intro f hf
  by_contra h
  have hd : Covers C (F.erase f) := by
    intro x hx
    by_contra hno
    apply h
    refine ⟨x,hx,?_⟩
    obtain ⟨g,hg,hxg⟩ := hc x hx
    have only : ∀ k ∈ F, k x → k = f := by
      intro k hk htx
      by_contra hkf
      exact hno ⟨k,mem_erase.mpr ⟨hkf,hk⟩,htx⟩
    have e := only g hg hxg
    subst g
    ext k
    simp only [mark,mem_filter,mem_singleton]
    exact ⟨fun h' => only k h'.1 h'.2,fun e' => e'.symm ▸ And.intro hf hxg⟩
  have hm := Nat.find_min' hex (m := (F.erase f).card)
    ⟨F.erase f,rfl,fun g hg => hlit g (mem_of_mem_erase hg),hd⟩
  have := card_erase_lt_of_mem hf
  omega

theorem mark_add {F : Finset Check} (hl : ∀ f ∈ F, LinearCheck f) (x y : V) :
    mark F (addV x y) = (mark F x) ∆ (mark F y) := by
  ext f
  by_cases hf : f ∈ F
  · simp [mark,mem_symmDiff,hf,hl f hf x y]
  · simp [mark,mem_symmDiff,hf]

theorem choose_eq (r i : ℕ) : r.choose i = Binary.binom r i := by
  induction r generalizing i with
  | zero => cases i <;> simp [Binary.binom]
  | succ r ih =>
    cases i with
    | zero => simp [Binary.binom]
    | succ i => rw [Nat.choose_succ_succ,Binary.binom,ih,ih]

end H11
