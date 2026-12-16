import LipmDesignEntries

namespace LIPM
open Finset
open scoped Classical symmDiff

variable {C D R S : Code} {A I J X : Word} {i j : ℕ} {p : ℕ → ℕ}

/-- If every four-factor set lies in a defining word of length eight,
the property survives arbitrary run permutations, factor permutations
and level reversals. -/
theorem covered_transport (iso : Iso R S) (cov : Covered (DCS R)) : Covered (DCS S) := by
  obtain ⟨p,car⟩ := dcs_transport iso
  intro A sub sz
  obtain ⟨X,xu,rfl⟩ := factor_preimage car.1 sub
  rw [factor_card car.1 xu] at sz
  obtain ⟨w,hw,wt,cut⟩ := cov X xu sz
  have fit := (dcs_mem.mp hw).1
  exact ⟨w.image p,(car.2 _ fit).mp hw,(factor_card car.1 fit).trans wt,image_mono p cut⟩

/-- Nonisomorphism as full run matrices. The obstruction applies to both
constant signs in the defining sets, even after arbitrary level reversal. -/
theorem not_iso (g : Good C) (lin : Linear C) (sd : SelfDual C)
    (g' : Good D) (lin' : Linear D) (sd' : SelfDual D)
    (cov : Covered C) (miss : ¬Covered D) : ¬Iso C D := by
  intro iso
  have transfer := covered_transport iso
  rw [dcs_eq g lin sd,dcs_eq g' lin' sd'] at transfer
  exact miss (transfer cov)

end LIPM
