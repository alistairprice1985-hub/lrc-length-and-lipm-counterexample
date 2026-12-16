import LipmDefs

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {C D R S : Code} {A I J X : Word} {i j : ℕ} {p : ℕ → ℕ}

/-- A run records precisely those factors at level one. A design is
regular here if 16 of its columns give all binary settings once and
the remaining 16 columns are parity functions of those columns.
The two further clauses exclude constant columns and repetitions,
including repetitions after reversal of one level coding. -/
structure Regular (R : Code) : Prop where
  fit : ∀ w ∈ R, w ⊆ U
  runs : R.card = 65536
  varying : ∀ i ∈ U, (∃ w ∈ R, i ∈ w) ∧ (∃ w ∈ R, i ∉ w)
  distinct : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
    (∃ w ∈ R, i ∈ w ∧ j ∉ w) ∧ (∃ w ∈ R, i ∈ w ∧ j ∈ w)
  free : ∃ I ⊆ U, I.card = 16 ∧ (U \ I).card = 16 ∧
    Set.BijOn (fun w : Word => w ∩ I) ↑R ↑I.powerset ∧
    ∀ j ∈ U \ I, ∃ J ⊆ I, ∀ w ∈ R, j ∈ w ↔ (w ∩ J).card % 2 = 1

/-- Defining words comprise every factor subset whose product is constant
on the runs. Both possible constant signs are included. -/
def DCS (R : Code) : Code :=
  U.powerset.filter (fun A =>
    ∀ w ∈ R, ∀ v ∈ R, (A ∩ w).card % 2 = (A ∩ v).card % 2)

/-- Number of defining words of length s containing both named factors. -/
def entry (R : Code) (i j s : ℕ) := count (DCS R) {i,j} s

/-- The cell condition permits an independent, fixed reversal of either
level coding in each column, as well as arbitrary permutations of both axes. -/
def DesignMap (R S : Code) (p : ℕ → ℕ) : Prop :=
  Set.BijOn p ↑U ↑U ∧ ∃ (f : Word → Word) (flips : Word),
    Set.BijOn f ↑R ↑S ∧ flips ⊆ U ∧
    ∀ w ∈ R, ∀ i ∈ U, p i ∈ f w ↔ i ∈ w ∆ flips

def Iso (R S : Code) : Prop := ∃ p, DesignMap R S p

/-- One common column relabelling for the entire unsigned defining set. -/
def CarriesDCS (R S : Code) (p : ℕ → ℕ) : Prop :=
  Set.BijOn p ↑U ↑U ∧ ∀ A ⊆ U, A ∈ DCS R ↔ A.image p ∈ DCS S

end LIPM
