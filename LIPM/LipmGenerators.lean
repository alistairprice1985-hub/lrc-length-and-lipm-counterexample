import LipmCover
import LipmMass

namespace LIPM
open Finset
open scoped Classical symmDiff

/-- The translate by a of the nonzero squares modulo 31, extended at 31. -/
def residue (a : ℕ) : Word :=
  insert 31 (((range 31).erase 0).image (fun x => (a + x*x) % 31))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- List equality also checks the order, including the split after shift 15. -/
theorem residue_order :
    (qrRows ++ extraRows).map mask = (List.range 31).map residue := by
  decide +kernel

theorem residue_rows : ∀ w : Word,
    (∃ n ∈ qrRows ++ extraRows, mask n = w) ↔ ∃ a < 31, residue a = w := by
  intro w
  rw [← List.mem_map,residue_order,List.mem_map]
  simp only [List.mem_range]

/-- Quadratic monomials in increasing order of the second variable.
The diagonal terms are the linear monomials. -/
def monomials : List (ℕ × ℕ) :=
  [(0,0),(0,1),(1,1),(0,2),(1,2),(2,2),(0,3),(1,3),(2,3),(3,3),
   (0,4),(1,4),(2,4),(3,4),(4,4)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem rm_order :
    rmRows.map mask = U :: monomials.map (fun p => quad p.1 p.2) := by
  decide +kernel

theorem rm_rows : ∀ w : Word,
    (∃ n ∈ rmRows, mask n = w) ↔ w = U ∨ ∃ i < 5, ∃ j < 5, quad i j = w := by
  have bounds : ∀ p ∈ monomials, p.1 < 5 ∧ p.2 < 5 := by decide +kernel
  have all : ∀ i j : Fin 5, (i.val,j.val) ∈ monomials ∨ (j.val,i.val) ∈ monomials := by
    decide +kernel
  intro w
  rw [← List.mem_map,rm_order,List.mem_cons,List.mem_map]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨p,hp,eq⟩
    exact ⟨p.1,(bounds p hp).1,p.2,(bounds p hp).2,eq⟩
  rintro ⟨i,hi,j,hj,rfl⟩
  rcases all ⟨i,hi⟩ ⟨j,hj⟩ with h|h
  · exact ⟨(i,j),h,rfl⟩
  refine ⟨(j,i),h,?_⟩
  change quad j i = quad i j
  ext x
  simp only [quad,mem_filter]
  exact and_congr_right fun _ => and_comm

theorem extra_orthogonal :
    ∀ n ∈ extraRows, ∀ v ∈ qrRows, (mask n ∩ mask v).card % 2 = 0 := by
  have ok : ∀ n ∈ extraRows, ∀ v ∈ qrRows, mass (n &&& v) % 2 = 0 := by
    decide +kernel
  intro n hn v hv
  rw [← mask_and,← mass_ok]
  exact ok n hn v hv

end LIPM
