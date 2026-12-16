import Binary

/-!
The numerical upper bound for binary columns. It uses the private column
of each visible coordinate to bound the two adjacent weight layers. This
replaces the exceptional graph estimates. The ordinary certificates are
the original ones from Binary.
-/

namespace H11

open Finset

/-- A combination of the two target inequalities rules out every violating
point. The coefficients are the gaps between their slopes after clearing
denominators. All arithmetic is in the naturals, including the final floor. -/
private theorem combine {j r n q B t e : ℕ}
    (h₁ : r < j * t) (h₂ : (j+1)*t ≤ 3*r)
    (h₃ : (2*j-1)*e ≤ (j*t-r)*(j+1)*B) (h₄ : t*n ≤ r*q + e) :
    n ≤ max (j*q) ((j+1)*(q+B)/3) := by
  by_contra h
  have hq : j*q < n := by omega
  have hB : (j+1)*(q+B) < 3*n := by omega
  let c := 2*j-1
  let a := 3*r-(j+1)*t
  let d := j*t-r
  have hd : 0 < d := Nat.sub_pos_of_lt h₁
  have hdr : d+r = j*t := Nat.sub_add_cancel h₁.le
  have hi : a+3*d = c*t := by
    unfold a c
    rw [Nat.sub_mul, Nat.mul_assoc 2, Nat.one_mul]
    rw [Nat.add_mul, Nat.one_mul] at h₂ ⊢
    omega
  have hj : 3*d*j = c*d + d*(j+1) := by
    have hjpos : 0 < j := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) h₁)
    have hm := Nat.le_mul_of_pos_left d hjpos
    unfold c
    rw [Nat.sub_mul, Nat.mul_assoc 2, Nat.one_mul, Nat.mul_succ, Nat.mul_assoc,
      Nat.mul_comm d j]
    omega
  have hk : a*j+d*(j+1) = c*r := by
    have he := congrArg (fun x => x*j) hi
    dsimp only at he
    rw [Nat.add_mul, hj, Nat.mul_assoc c, Nat.mul_comm t j, ← hdr,
      Nat.mul_add c d r] at he
    omega
  have hp : a*(j*q)+d*((j+1)*(q+B)) < a*n+d*(3*n) :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hq.le)
      (Nat.mul_lt_mul_of_pos_left hB hd)
  rw [Nat.mul_add (j+1) q B, Nat.mul_add d, ← Nat.mul_assoc a j,
    ← Nat.mul_assoc d (j+1) q, ← Nat.mul_assoc d (j+1) B, ← Nat.add_assoc,
    ← Nat.add_mul, hk, ← Nat.mul_assoc d 3, Nat.mul_comm d 3, ← Nat.add_mul, hi] at hp
  have hs := Nat.mul_le_mul_left c h₄
  rw [Nat.mul_add, ← Nat.mul_assoc c t, ← Nat.mul_assoc c r] at hs
  change c*e ≤ d*(j+1)*B at h₃
  omega

private theorem binom_one (r : ℕ) : Binary.binom r 1 = r := by
  have h := Binary.binom_ratio r 0
  simpa [Binary.binom] using h

private theorem deficit_one (N : ℕ → ℕ) (hz : N 0 = 0) :
    Binary.deficit N 1 = 0 := by
  simp [Binary.deficit, hz]

private theorem deficit_two (N : ℕ → ℕ) (hz : N 0 = 0) :
    Binary.deficit N 2 = N 1 := by
  simp [Binary.deficit, sum_range_succ, hz]

private theorem deficit_three (N : ℕ → ℕ) (hz : N 0 = 0) :
    Binary.deficit N 3 = 2*N 1 + N 2 := by
  simp [Binary.deficit, sum_range_succ, hz]

private theorem deficit_four (N : ℕ → ℕ) (hz : N 0 = 0) :
    Binary.deficit N 4 = 3*N 1 + 2*N 2 + N 3 := by
  simp [Binary.deficit, sum_range_succ, hz]

private theorem ordinary_deficit {r A : ℕ} (N : ℕ → ℕ)
    (hc : ∀ i, N i ≤ Binary.binom r i * A) (t : ℕ) :
    Binary.deficit N t ≤ Binary.W r t * A := by
  have h : ∀ k, (∑ i ∈ range k, (t-i) * N i) ≤
      (∑ i ∈ range k, (t-i) * Binary.binom r i) * A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, Nat.add_mul, Nat.mul_assoc _ (Binary.binom r k)]
      exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (hc k))
  rw [Binary.W_sum]
  exact h t

/-- The adjacent-layer inequality at index 1 suffices at price 3. -/
theorem adjacent_three {r S P C : ℕ} (hr : 5 ≤ r)
    (h : 2*P+(r-1)*S ≤ 2*C) : 2*S+P ≤ C := by
  have hm := Nat.mul_le_mul_right S (show 4 ≤ r-1 by omega)
  omega

/-- The adjacent-layer inequality at index 2 suffices at price 4. -/
theorem adjacent_four {r P T C : ℕ} (hr : 8 ≤ r)
    (h : 3*T+(r-2)*P ≤ 3*C) : 2*P+T ≤ C := by
  have hm := Nat.mul_le_mul_right P (show 6 ≤ r-2 by omega)
  omega

private theorem early_prices {j r : ℕ} (hj : 3 ≤ j) (hr : j+2 ≤ r)
    (hs : r < Binary.start j) :
    Binary.Certificate j r 3 (Binary.binom r 2) 1 ∨
    (8 ≤ r ∧ Binary.Certificate j r 4 (3*r + Binary.binom r 3) 1) := by
  have he : (j=3 ∧ (r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11)) ∨
      (j=4 ∧ (r=6 ∨ r=7 ∨ r=8)) ∨ (j=5 ∧ r=7) := by
    unfold Binary.start at hs
    split_ifs at hs <;> omega
  rcases he with ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

private theorem price {j r A : ℕ} (N : ℕ → ℕ)
    (hj : 3 ≤ j) (hr : j+2 ≤ r) (hz : N 0 = 0)
    (hc : ∀ i, N i ≤ Binary.binom r i * A)
    (ha : ∀ i, (i+1)*N (i+1)+(r-i)*N i ≤ (i+1)*(Binary.binom r (i+1)*A)) :
    ∃ t z, Binary.Certificate j r t z 1 ∧ Binary.deficit N t ≤ z*A := by
  by_cases hs : r < Binary.start j
  · rcases early_prices hj hr hs with h | ⟨hr', h⟩
    · refine ⟨3, _, h, ?_⟩
      rw [deficit_three N hz]
      exact adjacent_three (r := r) (by omega) (ha 1)
    · refine ⟨4, _, h, ?_⟩
      have hS := hc 1
      rw [binom_one] at hS
      rw [deficit_four N hz, Nat.add_mul, Nat.mul_assoc 3, Nat.add_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 hS) (adjacent_four hr' (ha 2))
  · obtain ⟨t, ht⟩ := Binary.all_ordinary hj (Nat.le_of_not_lt hs)
    exact ⟨t, _, ht, ordinary_deficit N hc t⟩

private theorem high {b q j r n : ℕ} (N : ℕ → ℕ)
    (hj : 3 ≤ j) (hjb : j ≤ b) (hl : j+2 ≤ r) (hr : r ≤ b) (hz : N 0 = 0)
    (hc : ∀ i, N i ≤ Binary.binom r i * 2^(b-r))
    (ha : ∀ i, (i+1)*N (i+1)+(r-i)*N i ≤ (i+1)*(Binary.binom r (i+1)*2^(b-r)))
    (ht : ∀ t, t*n ≤ r*q + Binary.deficit N t) :
    n ≤ max (j*q) ((j+1)*(q+2^(b-j))/3) := by
  obtain ⟨t, z, ⟨_, h₁, h₂, h₃⟩, hd⟩ := price N hj hl hz hc ha
  rw [Nat.mul_one] at h₃
  have hsum : r-j+(b-r)+j = b-j+j := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel hjb,
      Nat.sub_add_cancel (by omega : j ≤ r), Nat.add_sub_of_le hr]
  apply combine h₁ h₂ _ (ht t)
  calc
    _ ≤ (2*j-1)*(z*2^(b-r)) := Nat.mul_le_mul_left _ hd
    _ = (2*j-1)*z*2^(b-r) := (Nat.mul_assoc _ _ _).symm
    _ ≤ (j*t-r)*(j+1)*2^(r-j)*2^(b-r) := Nat.mul_le_mul_right _ h₃
    _ = _ := by rw [Nat.mul_assoc _ (2^(r-j)), ← Nat.pow_add, Nat.add_right_cancel hsum]

private theorem middle {b q j n : ℕ} (N : ℕ → ℕ)
    (hj : 3 ≤ j) (hr : j+1 ≤ b) (hz : N 0 = 0)
    (hc : ∀ i, N i ≤ Binary.binom (j+1) i * 2^(b-(j+1)))
    (hp : 0 < N 2 → N 1 ≤ (j+1-1)*2^(b-(j+1)))
    (ht : ∀ t, t*n ≤ (j+1)*q + Binary.deficit N t) :
    n ≤ max (j*q) ((j+1)*(q+2^(b-j))/3) := by
  let A := 2^(b-(j+1))
  have hB : 2^(b-j) = 2*A := by
    rw [show b-j = b-(j+1)+1 by omega, Nat.pow_succ, Nat.mul_comm]
  by_cases he : N 2 = 0
  · have hS := hc 1
    rw [binom_one] at hS
    have h := ht 3
    rw [deficit_three N hz, he, Nat.add_zero] at h
    apply le_max_of_le_right
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2
    rw [Nat.mul_comm n, hB, Nat.mul_add, Nat.mul_left_comm (j+1) 2 A]
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hS) _)
  · have hS := hp (by omega)
    rw [Nat.add_sub_cancel] at hS
    have h := ht 2
    rw [deficit_two N hz] at h
    apply combine (t := 2) (by omega) (by omega) _ h
    have hjj := Nat.le_mul_of_pos_left j (show 0 < j by omega)
    have hu : (2*j-1)*j ≤ (j-1)*(j+1)*2 := by
      rw [Nat.sub_mul, Nat.mul_assoc, Nat.one_mul, Nat.mul_succ (j-1) j,
        Nat.sub_mul, Nat.one_mul]
      omega
    rw [hB, show j*2-(j+1) = j-1 by omega, ← Nat.mul_assoc _ 2]
    exact (Nat.mul_le_mul_left (2*j-1) hS).trans
      ((Nat.mul_assoc (2*j-1) j A).symm.le.trans (Nat.mul_le_mul_right A hu))

/-- Upper bound from the histogram of a minimal cover. The hypotheses are
the layer capacities, the private-column toggles, the unit bound in the
presence of a visible pair, and the incidence inequality at every threshold.
No logarithm or dyadic range condition on q is needed for this upper bound. -/
theorem envelope {b q j r n : ℕ} (N : ℕ → ℕ)
    (hj : 3 ≤ j) (hjb : j ≤ b) (hr : r ≤ b) (hz : N 0 = 0)
    (hc : ∀ i, N i ≤ Binary.binom r i * 2^(b-r))
    (ha : ∀ i, (i+1) * N (i+1) + (r-i) * N i ≤ (i+1) * (Binary.binom r (i+1) * 2^(b-r)))
    (hp : 0 < N 2 → N 1 ≤ (r-1) * 2^(b-r))
    (ht : ∀ t, t*n ≤ r*q + Binary.deficit N t) :
    n ≤ max (j*q) ((j+1)*(q+2^(b-j))/3) := by
  by_cases hl : r ≤ j
  · have h := ht 1
    rw [deficit_one N hz, Nat.one_mul, Nat.add_zero] at h
    exact le_max_of_le_left (h.trans (Nat.mul_le_mul_right q hl))
  by_cases hm : r = j+1
  · subst r
    exact middle N hj hr hz hc hp ht
  exact high N hj hjb (by omega) hr hz hc ha ht

end H11
