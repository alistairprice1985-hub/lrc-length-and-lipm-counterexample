import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace LIPM
open Finset
open scoped Classical symmDiff

abbrev Word := Finset ℕ
abbrev Code := Finset Word
def U : Word := range 32

def allowed (s : ℕ) : Prop :=
  s=0 ∨ s=8 ∨ s=12 ∨ s=16 ∨ s=20 ∨ s=24 ∨ s=32

def count (C : Code) (A : Word) (s : ℕ) :=
  (C.filter fun w => A ⊆ w ∧ w.card = s).card

def Strength (C : Code) : Prop :=
  ∀ A ⊆ U, A.card ≤ 7 → 2^A.card * (C.filter fun w => A ⊆ w).card = 65536

structure Good (C : Code) : Prop where
  fit : ∀ w ∈ C, w ⊆ U
  weights : ∀ w ∈ C, allowed w.card
  ones : U ∈ C
  strength : Strength C

def Linear (C : Code) : Prop :=
  ∅ ∈ C ∧ ∀ w ∈ C, ∀ v ∈ C, w ∆ v ∈ C

def SelfDual (C : Code) : Prop :=
  ∀ w ⊆ U, w ∈ C ↔ ∀ v ∈ C, (w ∩ v).card % 2 = 0

def Covered (C : Code) : Prop :=
  ∀ A ⊆ U, A.card = 4 → ∃ w ∈ C, w.card = 8 ∧ A ⊆ w

end LIPM
