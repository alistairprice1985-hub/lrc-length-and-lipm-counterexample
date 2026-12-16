import Mathlib.Data.Finset.Lattice.Union
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Finset.Card

namespace Binary
open Finset

/-!
The binomial deficit and the arithmetic price certificates from the binary
column argument. Pascal recursion gives the entire propagation inequality.
The finite certificates verify arithmetic only. The graph and coding bounds
that motivate the prices are independent mathematical obligations.
-/

/-- Binomial coefficients defined by Pascal's recurrence. -/
def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, t + 1 => binom r t + binom r (t + 1)

/-- Number of patterns with weight strictly below t. -/
def mass (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => mass r t + binom r t

/-- The total deficit over all patterns, using a cumulative recurrence. -/
def W (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => W r t + mass r (t + 1)

theorem mass_sum (r t : ℕ) : mass r t = ∑ i ∈ range t, binom r i := by
  induction t with
  | zero => simp [mass]
  | succ t ih => rw [mass, sum_range_succ, ih]

theorem W_sum (r t : ℕ) : W r t = ∑ i ∈ range t, (t - i) * binom r i := by
  induction t with
  | zero => simp [W]
  | succ t ih =>
    rw [W, ih, mass_sum, sum_range_succ, sum_range_succ]
    have h : (∑ i ∈ range t, (t + 1 - i) * binom r i) =
        ∑ i ∈ range t, ((t - i) * binom r i + binom r i) := by
      apply sum_congr rfl
      intro i hi
      have hle := mem_range.mp hi
      rw [show t + 1 - i = (t - i) + 1 by omega, Nat.succ_mul]
    rw [h, sum_add_distrib, show t + 1 - t = 1 by omega, Nat.one_mul, Nat.add_assoc]

theorem binom_ratio (r t : ℕ) :
    (t + 1) * binom r (t + 1) + t * binom r t = r * binom r t := by
  induction r generalizing t with
  | zero => cases t <;> simp [binom]
  | succ r ih =>
    cases t with
    | zero =>
      have h := ih 0
      simp [binom] at h ⊢
      omega
    | succ t =>
      have h := ih t
      have h' := ih (t + 1)
      simp only [binom, Nat.mul_add, Nat.add_mul, Nat.one_mul] at h h' ⊢
      omega

private theorem mass_step (r t : ℕ) :
    mass (r + 1) (t + 1) = mass r (t + 1) + mass r t := by
  induction t with
  | zero => simp [mass, binom]
  | succ t ih =>
    rw [mass, ih, binom]
    simp only [mass]
    omega

theorem W_step (r t : ℕ) : W (r + 1) (t + 1) = W r (t + 1) + W r t := by
  induction t with
  | zero => simp [W, mass, binom]
  | succ t ih =>
    rw [W, ih, mass_step]
    simp only [W]
    omega

private theorem double_pow (j : ℕ) : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
  rw [Nat.pow_succ, Nat.mul_two]

private theorem weak_growth (r t j : ℕ) : W (r + j) t ≤ 2 ^ j * W r t := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases t with
    | zero => simp [W]
    | succ t =>
      rw [← Nat.add_assoc, W_step, double_pow, Nat.add_mul]
      have h : W (r + j) t ≤ W (r + j) (t + 1) := by
        simp only [W]
        omega
      omega

private theorem first_saving (r t j : ℕ) :
    W (r + j) t + 2 ^ j * mass r t ≤ 2 ^ j * W r t + mass r t := by
  cases t with
  | zero => simp [W, mass]
  | succ t =>
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, W_step, double_pow, Nat.add_mul, Nat.add_mul]
      have h := weak_growth r t j
      have he : 2 ^ j * W r (t + 1) = 2 ^ j * W r t + 2 ^ j * mass r (t + 1) := by
        rw [W, Nat.mul_add]
      omega

/-- A direct bound on the increased price, without an expectation or division. -/
theorem deficit_bound (r t j : ℕ) :
    W (r + j) (t + 1) + 2 ^ j * mass r t ≤
      2 ^ j * W r t + binom r t + (j + 2) * mass r t := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul, W, mass]
    omega
  | succ j ih =>
    rw [← Nat.add_assoc, W_step, double_pow, Nat.add_mul, Nat.add_mul,
      show j + 1 + 2 = j + 2 + 1 by omega, Nat.succ_mul]
    have h := first_saving r t j
    omega

private theorem pow_cost {j : ℕ} (hj : 3 ≤ j) : j + j + 1 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [double_pow]; omega

private theorem excess {j r t : ℕ} (hj : 3 ≤ j) (ht : 1 ≤ t) (hr : r < j * t) :
    binom r t + mass r t ≤ j * mass r t := by
  cases t with
  | zero => omega
  | succ t =>
    have h : binom r (t + 1) + binom r t ≤ j * binom r t := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
      change (t + 1) * (binom r (t + 1) + binom r t) ≤ (t + 1) * (j * binom r t)
      have h₁ := binom_ratio r t
      have h₂ := Nat.mul_le_mul_right (binom r t) (show r + 1 ≤ j * (t + 1) from hr)
      rw [Nat.succ_mul, Nat.mul_assoc, Nat.mul_left_comm j] at h₂
      rw [Nat.mul_add, Nat.succ_mul (n := t) (m := binom r t)]
      omega
    have h' := Nat.le_mul_of_pos_left (mass r t) (show 0 < j by omega)
    rw [mass, Nat.mul_add]
    omega

/-- Appending j bits while raising the price by one does not increase
the average deficit, whenever j ≥ 3, t ≥ 1 and r < jt. -/
theorem propagation {j r t : ℕ} (hj : 3 ≤ j) (ht : 1 ≤ t) (hr : r < j * t) :
    W (r + j) (t + 1) ≤ 2 ^ j * W r t := by
  have h := deficit_bound r t j
  have he := excess hj ht hr
  have hp := Nat.mul_le_mul_right (mass r t) (pow_cost hj)
  simp only [Nat.add_mul, Nat.one_mul] at h hp
  omega

/-- The slope constraints and (1), for a deficit bound Z = z/d with d positive. -/
abbrev Certificate (j r t z d : ℕ) : Prop :=
  0 < d ∧ r < j * t ∧ (j + 1) * t ≤ 3 * r ∧
    (2 * j - 1) * z ≤ (j * t - r) * (j + 1) * 2 ^ (r - j) * d

/-- Weighted contribution of the first k layers starting at weight three. -/
def triples (r t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => triples r t k + (t - (k + 3)) * binom r (k + 3)

theorem triples_sum (r t k : ℕ) :
    triples r t k = ∑ i ∈ range k, (t - (i + 3)) * binom r (i + 3) := by
  induction k with
  | zero => simp [triples]
  | succ k ih => rw [triples, sum_range_succ, ih]

def mantel (r : ℕ) := (r + 1)^2 / 4

/-- Numerator of the stronger deficit bound, over the denominator r − 2. -/
def exceptionalNumerator (r t : ℕ) : ℕ :=
  (r - 2) * ((t - 2) * mantel r + triples r t (t - 3)) + ((r - 1) * r - mantel r)

def exceptions : List (ℕ × ℕ × ℕ) :=
  [(3,5,3), (3,6,3), (3,7,3), (3,8,4), (3,9,4), (3,10,4), (3,11,5),
   (4,6,3), (4,7,3), (4,8,3), (5,7,3)]

def seeds : List (ℕ × ℕ × ℕ) :=
  [(3,12,5), (3,13,5), (3,14,6), (4,9,3), (4,10,3), (4,11,3), (4,12,4),
   (5,8,2), (5,9,3), (5,10,3), (5,11,3), (5,12,3)]

theorem exception_checks : ∀ p ∈ exceptions,
    Certificate p.1 p.2.1 p.2.2 (exceptionalNumerator p.2.1 p.2.2) (p.2.1 - 2) := by
  decide +kernel

theorem seed_checks : ∀ p ∈ seeds,
    Certificate p.1 p.2.1 p.2.2 (W p.2.1 p.2.2) 1 := by
  decide +kernel

/-- The full certificate propagates when the deficit bound is W. -/
theorem certificate_step {j r t : ℕ} (hj : 3 ≤ j) (hr : j ≤ r)
    (h : Certificate j r t (W r t) 1) :
    Certificate j (r + j) (t + 1) (W (r + j) (t + 1)) 1 := by
  obtain ⟨_, ht, hs, hz⟩ := h
  have ht' : 1 ≤ t := by
    cases t with
    | zero => simp at ht
    | succ t => omega
  have hg := propagation hj ht' ht
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [Nat.mul_succ]
    omega
  · rw [Nat.mul_succ, Nat.mul_add 3]
    omega
  · rw [Nat.mul_one] at hz
    rw [Nat.mul_one, Nat.mul_succ j t, show j * t + j - (r + j) = j * t - r by omega,
      show r + j - j = r - j + j by omega, Nat.pow_add, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left (2 * j - 1) hg)
    rw [Nat.mul_comm (2 ^ j), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hz

private theorem W_two (r : ℕ) : W r 2 = r + 2 := by
  have h := binom_ratio r 0
  simp [binom] at h
  simp [W, mass, binom, h]
  omega

private theorem W_three (r : ℕ) : 2 * W r 3 = r * r + 3 * r + 6 := by
  have h := binom_ratio r 0
  simp [binom] at h
  have h' := binom_ratio r 1
  simp [h] at h'
  simp [W, mass, binom, h]
  omega

private theorem pow_linear {d : ℕ} (hd : 5 ≤ d) : 4 * d + 6 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d _ ih => rw [double_pow]; omega

private theorem low_price_power {j d : ℕ} (hj : 6 ≤ j) (hd : 2 ≤ d) (hlt : d < j)
    (hs : d ≠ 2 ∨ 8 ≤ j) : 2 * (j + d + 2) ≤ 2 ^ d * (j - d) := by
  by_cases h : 5 ≤ d
  · have a := Nat.mul_le_mul_right (j - d) (pow_linear h)
    rw [show 4*d+6 = (4*d+4)+2 by omega, Nat.add_mul] at a
    have b := Nat.le_mul_of_pos_right (4 * d + 4) (show 0 < j - d by omega)
    omega
  · have hd' : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd' with rfl | rfl | rfl <;> simp <;> omega

/-- Seed price two at all ranks strictly between j+1 and 2j, for j ≥ 6. -/
theorem seed_two {j d : ℕ} (hj : 6 ≤ j) (hd : 2 ≤ d) (hlt : d < j) :
    Certificate j (j + d) 2 (W (j + d) 2) 1 := by
  by_cases hs : d ≠ 2 ∨ 8 ≤ j
  · refine ⟨by decide, by omega, by omega, ?_⟩
    rw [W_two, Nat.mul_one, show j * 2 - (j + d) = j - d by omega,
      show j + d - j = d by omega]
    calc
      _ ≤ (j + 1) * 2 * (j + d + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = (j + 1) * (2 * (j + d + 2)) := Nat.mul_assoc _ _ _
      _ ≤ (j + 1) * (2 ^ d * (j - d)) :=
        Nat.mul_le_mul_left _ (low_price_power hj hd hlt hs)
      _ = (j - d) * (j + 1) * 2 ^ d := by ac_rfl
  · have h : d = 2 := by omega
    have h' : j = 6 ∨ j = 7 := by omega
    subst d
    rcases h' with rfl | rfl <;> decide +kernel

private theorem pow_eight {j : ℕ} (hj : 6 ≤ j) : 8 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [double_pow]; omega

/-- Price three supplies both remaining seeds at ranks 2j and 2j+1. -/
theorem seed_three {j r : ℕ} (hj : 6 ≤ j) (h₁ : j + j ≤ r) (h₂ : r ≤ j + j + 1) :
    Certificate j r 3 (W r 3) 1 := by
  refine ⟨by decide, by omega, by omega, ?_⟩
  have hw : W r 3 ≤ 4 * ((j - 1) * (j + 1)) := by
    have h := W_three r
    have h' := Nat.mul_le_mul h₂ h₂
    have h'' := Nat.mul_le_mul_right j hj
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h'
    have he : (j - 1) * (j + 1) = j * j - 1 := by
      rw [Nat.sub_mul, Nat.mul_succ, Nat.one_mul]
      omega
    rw [he]
    omega
  have hp : 8 * j ≤ 2 ^ (r - j) := Nat.le_trans (pow_eight hj)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mul_one]
  calc
    _ ≤ 2 * j * (4 * ((j - 1) * (j + 1))) := Nat.mul_le_mul (by omega) hw
    _ = (j - 1) * (j + 1) * (8 * j) := by
      rw [show (8 : ℕ) = 2 * 4 by decide]
      ac_rfl
    _ ≤ (j * 3 - r) * (j + 1) * 2 ^ (r - j) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hp

/-- First rank of a consecutive block of j ordinary W certificates. -/
def start (j : ℕ) := if j = 3 then 12 else if j = 4 then 9 else if j = 5 then 8 else j + 2

private theorem start_lower (j : ℕ) : j + 2 ≤ start j := by
  unfold start
  split_ifs <;> omega

private theorem early_block {j r : ℕ} (hr : j + 2 ≤ r) (h : r < start j) :
    ∃ t, (j, r, t) ∈ exceptions := by
  by_contra hn
  have h₃ : (j,r,3) ∉ exceptions := fun hx => hn ⟨3,hx⟩
  have h₄ : (j,r,4) ∉ exceptions := fun hx => hn ⟨4,hx⟩
  have h₅ : (j,r,5) ∉ exceptions := fun hx => hn ⟨5,hx⟩
  simp [exceptions] at h₃ h₄ h₅
  unfold start at h
  split_ifs at h <;> omega

private theorem finite_block {j r : ℕ} (hj : 3 ≤ j) (hu : j < 6)
    (hr : start j ≤ r) (h : r < start j + j) : ∃ t, (j, r, t) ∈ seeds := by
  by_contra hn
  have h₂ : (j,r,2) ∉ seeds := fun hx => hn ⟨2,hx⟩
  have h₃ : (j,r,3) ∉ seeds := fun hx => hn ⟨3,hx⟩
  have h₄ : (j,r,4) ∉ seeds := fun hx => hn ⟨4,hx⟩
  have h₅ : (j,r,5) ∉ seeds := fun hx => hn ⟨5,hx⟩
  have h₆ : (j,r,6) ∉ seeds := fun hx => hn ⟨6,hx⟩
  simp [seeds] at h₂ h₃ h₄ h₅ h₆
  unfold start at hr h
  split_ifs at hr h <;> omega

theorem seed_block {j r : ℕ} (hj : 3 ≤ j) (hr : start j ≤ r) (h : r < start j + j) :
    ∃ t, Certificate j r t (W r t) 1 := by
  by_cases hu : j < 6
  · obtain ⟨t, ht⟩ := finite_block hj hu hr h
    exact ⟨t, seed_checks _ ht⟩
  · have hstart : start j = j + 2 := by
      unfold start
      split_ifs <;> omega
    rw [hstart] at hr h
    by_cases hlow : r < j + j
    · have h₂ := seed_two (j := j) (d := r - j) (by omega) (by omega) (by omega)
      rw [show j + (r - j) = r by omega] at h₂
      exact ⟨2, h₂⟩
    · exact ⟨3, seed_three (by omega) (by omega) (by omega)⟩

/-- Ordinary W prices cover every rank from start j onward. -/
theorem all_ordinary {j r : ℕ} (hj : 3 ≤ j) (hr : start j ≤ r) :
    ∃ t, Certificate j r t (W r t) 1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r < start j + j
    · exact seed_block hj hr h
    · obtain ⟨t, ht⟩ := ih (r - j) (by omega) (by omega)
      have hs := start_lower j
      have hn := certificate_step hj (by omega) ht
      rw [show r - j + j = r by omega] at hn
      exact ⟨t + 1, hn⟩

/-- Every rank in the high-rank case has a certified price. The second
disjunct identifies the exact exceptional row and its stronger numerator. -/
theorem all_prices {j r : ℕ} (hj : 3 ≤ j) (hr : j + 2 ≤ r) :
    ∃ t, Certificate j r t (W r t) 1 ∨
      ((j,r,t) ∈ exceptions ∧ Certificate j r t (exceptionalNumerator r t) (r - 2)) := by
  by_cases h : r < start j
  · obtain ⟨t, ht⟩ := early_block hr h
    exact ⟨t, Or.inr ⟨ht, exception_checks _ ht⟩⟩
  · obtain ⟨t, ht⟩ := all_ordinary hj (by omega : start j ≤ r)
    exact ⟨t, Or.inl ht⟩

/-- Aggregating the two graph inequalities. Here S and P are integer counts
before division by the fibre size A. The hypotheses are the Mantel bound on
their sum and the pair-translation bound, respectively. -/
theorem exceptional_bound {r t S P A : ℕ} (hr : 3 ≤ r) (ht : 3 ≤ t)
    (hs : S + P ≤ mantel r * A) (hp : P + (r - 1) * S ≤ (r - 1) * r * A) :
    (r - 2) * ((t - 1) * S + (t - 2) * P + triples r t (t - 3) * A) ≤
      exceptionalNumerator r t * A := by
  let k := (r - 2) * (t - 2)
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  have expand : ∀ n : ℕ, (k - 1) * n + n = k * n := by
    intro n
    rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
  have h₁ := Nat.mul_le_mul_left (k - 1) hs
  have h₂ := expand (S + P)
  have h₃ := expand (mantel r * A)
  have h₄ : (r - 1) * S = (r - 2) * S + S := by
    rw [show r - 1 = r - 2 + 1 by omega, Nat.succ_mul]
  have h₅ : (r - 2) * ((t - 1) * S + (t - 2) * P) = k * (S + P) + (r - 2) * S := by
    unfold k
    rw [show t - 1 = t - 2 + 1 by omega, Nat.succ_mul]
    simp only [Nat.mul_add, Nat.mul_assoc]
    omega
  have h₆ : (r - 2) * ((t - 1) * S + (t - 2) * P) + mantel r * A ≤
      k * (mantel r * A) + (r - 1) * r * A := by omega
  rw [exceptionalNumerator, Nat.mul_add (r - 2), Nat.add_mul, Nat.sub_mul ((r - 1) * r) (mantel r) A,
    Nat.mul_add (r - 2) ((t - 2) * mantel r), Nat.add_mul, ← Nat.mul_assoc (r - 2) (t - 2),
    Nat.mul_assoc k, Nat.mul_assoc (r - 2) (triples r t (t - 3))]
  omega

/-- The exceptional margins after division by 2j−1 are all at least 2/15.
Equality holds at the first and last rows, verified after clearing denominators. -/
theorem exceptional_margins : ∀ p ∈ exceptions,
    let j := p.1
    let r := p.2.1
    let t := p.2.2
    let a := 15 * (2*j - 1) * exceptionalNumerator r t + 2 * (2*j - 1) * (r - 2)
    let b := 15 * (j*t - r) * (j + 1) * 2^(r - j) * (r - 2)
    3 ≤ t ∧ a ≤ b ∧ (a = b ↔ p = (3,5,3) ∨ p = (5,7,3)) := by
  decide +kernel

private theorem scale_certificate {j r t z d e A : ℕ} (hc : Certificate j r t z d)
    (hA : 0 < A) (he : d * e ≤ z * A) : Certificate j r t e A := by
  obtain ⟨hd, ht, hs, hz⟩ := hc
  refine ⟨hA, ht, hs, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [Nat.mul_left_comm d (2 * j - 1), Nat.mul_left_comm d _ A, Nat.mul_comm d A]
  calc
    _ ≤ (2 * j - 1) * (z * A) := Nat.mul_le_mul_left _ he
    _ = (2 * j - 1) * z * A := (Nat.mul_assoc _ _ _).symm
    _ ≤ (j * t - r) * (j + 1) * 2 ^ (r - j) * d * A := Nat.mul_le_mul_right _ hz
    _ = _ := by ac_rfl

/-- For any deficit function satisfying the two pattern-count bounds,
the graph inequalities and all-rank arithmetic produce a certified price.
No graph estimate is hidden in the arithmetic certificate. -/
theorem price_for_counts {j r S P A : ℕ} (delta : ℕ → ℕ)
    (hj : 3 ≤ j) (hr : j + 2 ≤ r) (hA : 0 < A)
    (hs : S + P ≤ mantel r * A) (hp : P + (r - 1) * S ≤ (r - 1) * r * A)
    (hu : ∀ t, delta t ≤ W r t * A)
    (hl : ∀ t, 3 ≤ t →
      delta t ≤ (t - 1) * S + (t - 2) * P + triples r t (t - 3) * A) :
    ∃ t, Certificate j r t (delta t) A := by
  obtain ⟨t, ht | ⟨he, ht⟩⟩ := all_prices hj hr
  · exact ⟨t, scale_certificate ht hA (by rw [Nat.one_mul]; exact hu t)⟩
  · have h₃ : 3 ≤ t := (exceptional_margins _ he).1
    have hb := exceptional_bound (by omega : 3 ≤ r) h₃ hs hp
    exact ⟨t, scale_certificate ht hA ((Nat.mul_le_mul_left _ (hl t h₃)).trans hb)⟩

/-- Deficit at price t for a histogram N of visible weights. -/
def deficit (N : ℕ → ℕ) (t : ℕ) : ℕ := ∑ i ∈ range t, (t - i) * N i

/-- It suffices to bound the number of columns at each visible weight and
to establish the two graph inequalities for the first two positive weights. -/
theorem price_for_layers {j r A : ℕ} (N : ℕ → ℕ)
    (hj : 3 ≤ j) (hr : j + 2 ≤ r) (hA : 0 < A) (hz : N 0 = 0)
    (hn : ∀ i, N i ≤ binom r i * A)
    (hs : N 1 + N 2 ≤ mantel r * A) (hp : N 2 + (r - 1) * N 1 ≤ (r - 1) * r * A) :
    ∃ t, Certificate j r t (deficit N t) A := by
  apply price_for_counts (deficit N) hj hr hA hs hp
  · intro t
    have h : ∀ k, (∑ i ∈ range k, (t - i) * N i) ≤
        (∑ i ∈ range k, (t - i) * binom r i) * A := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, sum_range_succ, Nat.add_mul, Nat.mul_assoc _ (binom r k) A]
        exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (hn k))
    rw [W_sum]
    exact h t
  · intro t ht
    have h : ∀ k, (∑ i ∈ range (k + 3), (t - i) * N i) ≤
        (t - 1) * N 1 + (t - 2) * N 2 + triples r t k * A := by
      intro k
      induction k with
      | zero => simp [sum_range_succ, hz, triples]
      | succ k ih =>
        rw [show k + 1 + 3 = k + 3 + 1 by omega, sum_range_succ, triples,
          Nat.add_mul, Nat.mul_assoc _ (binom r (k + 3)) A,
          ← Nat.add_assoc _ (triples r t k * A)]
        exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (hn (k + 3)))
    have h' := h (t - 3)
    rw [Nat.sub_add_cancel ht] at h'
    exact h'

end Binary

