import OMAStatements.S_oeis_a182457

-- Reduction oeis-a182457.R1 of the conjecture that A182457 has infinitely many zeros.
-- SPDX-License-Identifier: Apache-2.0
-- Credit: @green87945
-- The zero-to-(1,1) reset was previously observed by @hafidh561 (note #768757).
-- Source: https://oeis.org/A182457 ; unwrapped recurrence: https://oeis.org/A007660
-- The first zero permits a restart at (0,1). Until the first effective reduction
-- modulo the running index, the ensuing terms are independent of the zero's
-- position. Divisibility at that first reduction gives the next zero exactly.
namespace OMA.R_oeis_a182457_R1

open OMA.S_oeis_a182457

-- The unwrapped sequence begins 0, 1, 1, 2, 3, 7, 22, 155.
-- In a restarted sequence, u and v occupy positions M-1 and M,
-- so the following term is taken modulo M+1.

/-- A first crossing that uses exactly one subtraction, with nonzero residue. -/
def H1 : Prop :=
  let rawSeq := Nat.twoStepInduction (motive := fun _ => ℕ) 0 1 (fun _ u v => u*v+1)
  let futureSeq := fun (M u v : ℕ) => Nat.twoStepInduction (motive := fun _ => ℕ) u v
    (fun i x y => (x*y+1) % (M+i+1))
  ∀ N k : ℕ, 2 ≤ k → (∀ j, 2 ≤ j → j < k → rawSeq j < N + j) →
    N + k < rawSeq k → rawSeq k < 2 * (N + k) →
    ∃ j : ℕ, futureSeq (N + k) (rawSeq (k - 1)) (rawSeq k - (N + k)) (j + 1) = 0

/-- A first crossing that uses at least two subtractions, with nonzero residue. -/
def H2 : Prop :=
  let rawSeq := Nat.twoStepInduction (motive := fun _ => ℕ) 0 1 (fun _ u v => u*v+1)
  let futureSeq := fun (M u v : ℕ) => Nat.twoStepInduction (motive := fun _ => ℕ) u v
    (fun i x y => (x*y+1) % (M+i+1))
  ∀ N k : ℕ, 2 ≤ k → (∀ j, 2 ≤ j → j < k → rawSeq j < N + j) →
    2 * (N + k) ≤ rawSeq k → ¬ (N + k) ∣ rawSeq k →
    ∃ j : ℕ, futureSeq (N + k) (rawSeq (k - 1)) (rawSeq k % (N + k)) (j + 1) = 0

lemma follows_restart (s u v : ℕ) (hu : a s = u) (hv : a (s + 1) = v) :
    let t := Nat.twoStepInduction (motive := fun _ => ℕ) u v
      (fun i x y => (x*y+1) % (s+1+i+1))
    ∀ j, a (s + j) = t j := by
  let t := Nat.twoStepInduction (motive := fun _ => ℕ) u v
    (fun i x y => (x*y+1) % (s+1+i+1))
  change ∀ j, a (s+j) = t j
  intro j
  induction j using Nat.twoStepInduction with
  | zero => exact hu
  | one => exact hv
  | more j ih₀ ih₁ =>
    rw [← Nat.add_assoc s j 2]
    change (a (s+j) * a (s+j+1) + 1) % (s+j+2) =
      (t j * t (j+1) + 1) % (s+1+j+1)
    rw [ih₀, Nat.add_assoc s j 1, ih₁, show s+j+2 = s+1+j+1 by omega]

theorem firstWrap_exists (b : ℕ → ℕ) (hb0 : b 0 = 0) (hb1 : b 1 = 1)
    (hrec : ∀ i, b (i + 2) = b i * b (i + 1) + 1) (N : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ N + k ≤ b k ∧ ∀ j, 2 ≤ j → j < k → b j < N + j := by
  have hb2 : b 2 = 1 := (hrec 0).trans (by change b 0 * b 1 + 1 = 1; rw [hb0, hb1])
  have hb3 : b 3 = 2 := (hrec 1).trans (by change b 1 * b 2 + 1 = 2; rw [hb1, hb2])
  have hb4 : b 4 = 3 := (hrec 2).trans (by change b 2 * b 3 + 1 = 3; rw [hb2, hb3])
  have hb5 : b 5 = 7 := (hrec 3).trans (by change b 3 * b 4 + 1 = 7; rw [hb3, hb4])
  have bound (t : ℕ) : 2 * t + 3 ≤ b (t + 4) ∧ 2 * t + 5 ≤ b (t + 5) := by
    induction t with
    | zero => simp [hb4, hb5]
    | succ t ih =>
      obtain ⟨hu, hv⟩ := ih
      refine ⟨by change 2 * (t + 1) + 3 ≤ b (t + 5); omega, ?_⟩
      have hmul := Nat.mul_le_mul hu hv
      have hr := hrec (t + 4)
      change 2 * (t + 1) + 5 ≤ b (t + 6)
      nlinarith
  have hits : ∃ k : ℕ, 2 ≤ k ∧ N + k ≤ b k := by
    refine ⟨N + 5, by omega, ?_⟩
    have h := (bound N).2
    omega
  obtain ⟨hk, ht⟩ := Nat.find_spec hits
  refine ⟨Nat.find hits, hk, ht, ?_⟩
  intro j hj hjk
  exact lt_of_not_ge fun hc => Nat.find_min hits hjk ⟨hj, hc⟩

private theorem after_zero {n : ℕ} (hz : a n = 0) : a (n + 1) = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    change (a n * a (n + 1) + 1) % (n + 2) = 1
    change a (n + 1) = 0 at hz
    rw [hz, mul_zero, zero_add]
    exact Nat.mod_eq_of_lt (by omega)

/-- Starting at a zero, the sequence follows the unreduced recurrence up to
the first index whose new term reaches its modulus. -/
theorem shadow_prefix {b : ℕ → ℕ} (hb0 : b 0 = 0) (hb1 : b 1 = 1)
    (hrec : ∀ i, b (i + 2) = b i * b (i + 1) + 1)
    {n K : ℕ} (hz : a n = 0)
    (hbound : ∀ i, 2 ≤ i → i < K → b i < n + i) :
    ∀ i, i < K → a (n + i) = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hik
    rcases i with _ | j
    · simpa [hb0] using hz
    cases j with
    | zero => simpa [hb1] using after_zero hz
    | succ j =>
      have h0 := ih j (by omega) (by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      change (a (n + j) * a (n + (j + 1)) + 1) % (n + (j + 2)) = b (j + 2)
      rw [h0, h1, ← hrec]
      exact Nat.mod_eq_of_lt (hbound _ (by omega) hik)

theorem firstWrap_state (b : ℕ → ℕ) (hb0 : b 0 = 0) (hb1 : b 1 = 1)
    (hrec : ∀ i, b (i + 2) = b i * b (i + 1) + 1)
    {N k : ℕ} (hz : a N = 0) (hk : 2 ≤ k)
    (hlt : ∀ j, 2 ≤ j → j < k → b j < N + j) :
    a (N + (k - 1)) = b (k - 1) ∧ a (N + k) = b k % (N + k) := by
  have pre := shadow_prefix hb0 hb1 hrec hz hlt
  refine ⟨pre (k - 1) (by omega), ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  change (a (N + j) * a (N + (j + 1)) + 1) % (N + (j + 2)) = _
  rw [pre j (by omega), pre (j + 1) (by omega), ← hrec]

/-- For any fixed window, every sufficiently late zero is followed by an
entire window without another zero. This needs no infinitude assumption. -/
theorem isolated_late_zeros (b : ℕ → ℕ) (hb0 : b 0 = 0) (hb1 : b 1 = 1)
    (hrec : ∀ i, b (i + 2) = b i * b (i + 1) + 1) (L : ℕ) :
    ∃ B : ℕ, ∀ n, B ≤ n → a n = 0 → ∀ i, 0 < i → i ≤ L → a (n + i) ≠ 0 := by
  let S := Finset.range (L + 1)
  refine ⟨S.sup b + 1, ?_⟩
  intro n hn hz i hi hiL
  have hbound (j : ℕ) (_ : 2 ≤ j) (hj : j < L + 1) : b j < n + j := by
    have hle : b j ≤ S.sup b := Finset.le_sup (f := b) (Finset.mem_range.mpr hj)
    omega
  rw [shadow_prefix hb0 hb1 hrec hz hbound i (by omega)]
  rcases i with _ | i
  · omega
  cases i with
  | zero => simp [hb1]
  | succ i =>
    change b (i + 2) ≠ 0
    rw [hrec]
    omega
/-- An initial segment of an eventually spaced set has at most one late
point in each block of length L, in addition to the points below B. -/
private theorem spaced_count {P : ℕ → Prop} [DecidablePred P] {L B : ℕ}
    (hL : 0 < L)
    (spacing : ∀ x, B ≤ x → P x → ∀ i, 0 < i → i ≤ L → ¬ P (x+i))
    (N : ℕ) :
    ((Finset.range N).filter P).card ≤ B + N / L + 1 := by
  let code (x : ℕ) := if x < B then x else B + x / L
  have separate {x y : ℕ} (hx : B ≤ x) (hxy : x < y) (px : P x) (py : P y) :
      x / L ≠ y / L := by
    intro he
    have h₁ := Nat.mod_add_div x L
    have h₂ := Nat.mod_add_div y L
    have h₃ := Nat.mod_lt y hL
    rw [he] at h₁
    have hp := spacing x hx px (y-x) (by omega) (by omega)
    exact hp (by simpa [Nat.add_sub_of_le hxy.le] using py)
  rw [← Finset.card_range (B + N / L + 1)]
  apply Finset.card_le_card_of_injOn code
  · intro x hx
    have hxN := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hq : x / L ≤ N / L := Nat.div_le_div_right hxN.le
    simp only [Finset.mem_coe, Finset.mem_range, code]
    have hn := Nat.zero_le (N / L)
    split_ifs <;> omega
  · intro x hx y hy he
    obtain ⟨_, px⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, py⟩ := Finset.mem_filter.mp hy
    dsimp [code] at he
    split_ifs at he with hxB hyB hyB
    · exact he
    · have hn := Nat.zero_le (y / L)
      omega
    · have hn := Nat.zero_le (x / L)
      omega
    · have hq : x / L = y / L := by omega
      rcases lt_trichotomy x y with h | h | h
      · exact False.elim (separate (by omega) h px py hq)
      · exact h
      · exact False.elim (separate (by omega) h py px hq.symm)

/-- The proportion of indices below N occupied by zeros tends to zero. -/
theorem zero_density_of_gaps
    (gaps : ∀ L : ℕ, ∃ B : ℕ, ∀ n, B ≤ n → a n = 0 →
      ∀ i, 0 < i → i ≤ L → a (n+i) ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun i => a i = 0)).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let K := k + 1
  have hK : 0 < K := by dsimp [K]; omega
  obtain ⟨B, hB⟩ := gaps (2*K)
  refine ⟨(2*K)*(B+1), ?_⟩
  intro N hN
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hc := spaced_count (P := fun n => a n = 0) (by positivity : 0 < 2*K) hB N
  have hq := Nat.div_mul_le_self N (2*K)
  have hprod := Nat.mul_le_mul_left K hc
  have hbound : ((Finset.range N).filter (fun i => a i = 0)).card * K ≤ N := by
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hpos
  have he : 1 / (K : ℝ) < ε := by simpa [K] using hk
  apply lt_of_le_of_lt _ he
  apply (div_le_div_iff₀ hNr hKr).mpr
  rw [one_mul]
  exact_mod_cast hbound

/-- The zero set of A182457 has natural density zero, independently of
whether it is finite or infinite. -/
theorem zero_density :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun i => a i = 0)).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  let b := Nat.twoStepInduction (motive := fun _ => ℕ) 0 1 (fun _ u v => u*v+1)
  exact zero_density_of_gaps (isolated_late_zeros b rfl rfl (fun _ => rfl))

/-- At the first crossing, a zero is equivalent to divisibility of the
unwrapped term by the new index. -/
theorem firstWrap_zero_iff (b : ℕ → ℕ) (hb0 : b 0 = 0) (hb1 : b 1 = 1)
    (hrec : ∀ i, b (i+2) = b i * b (i+1) + 1) {N k : ℕ}
    (hz : a N = 0) (hk : 2 ≤ k) (hprev : ∀ j, 2 ≤ j → j < k → b j < N+j) :
    a (N+k) = 0 ↔ (N+k) ∣ b k := by
  rw [(firstWrap_state b hb0 hb1 hrec hz hk hprev).2, Nat.dvd_iff_mod_eq_zero]

lemma later_zero (h₁ : H1) (h₂ : H2) {N : ℕ} (hz : a N = 0) :
    ∃ m, N < m ∧ a m = 0 := by
  let rawSeq := Nat.twoStepInduction (motive := fun _ => ℕ) 0 1 (fun _ u v => u*v+1)
  let futureSeq := fun (M u v : ℕ) => Nat.twoStepInduction (motive := fun _ => ℕ) u v
    (fun i x y => (x*y+1) % (M+i+1))
  have hr : ∀ i, rawSeq (i + 2) = rawSeq i * rawSeq (i+1) + 1 := fun _ => rfl
  obtain ⟨k, hk, hcross, hprev⟩ := firstWrap_exists rawSeq rfl rfl hr N
  obtain ⟨hleft, hedge⟩ := firstWrap_state rawSeq rfl rfl hr hz hk hprev
  by_cases hd : (N+k) ∣ rawSeq k
  · exact ⟨N+k, by omega, hedge.trans (Nat.mod_eq_zero_of_dvd hd)⟩
  have hstrict : N+k < rawSeq k := by
    rcases hcross.lt_or_eq with h | h
    · exact h
    · exact False.elim (hd (h ▸ dvd_refl _))
  have hx : ∃ j, futureSeq (N+k) (rawSeq (k-1)) (rawSeq k % (N+k)) (j+1) = 0 := by
    by_cases hsmall : rawSeq k < 2 * (N+k)
    · have hsub : rawSeq k % (N+k) = rawSeq k - (N+k) := by
        rw [Nat.mod_eq_sub_mod hcross, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      exact h₁ N k hk hprev hstrict hsmall
    · exact h₂ N k hk hprev (le_of_not_gt hsmall) hd
  obtain ⟨j, hj⟩ := hx
  let s := N + (k-1)
  have hs : s+1 = N+k := by dsimp [s]; omega
  have hright : a (s+1) = rawSeq k % (N+k) := hs ▸ hedge
  have hfollow := follows_restart s _ _ hleft hright (j+1)
  change a (s+(j+1)) = futureSeq (s+1) _ _ (j+1) at hfollow
  rw [hs] at hfollow
  exact ⟨s+(j+1), by dsimp [s]; omega, hfollow.trans hj⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182457.main := by
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro n
  have arbitrarilyLate : ∀ k : ℕ, ∃ m, k ≤ m ∧ a m = 0 := by
    intro k
    induction k with
    | zero => exact ⟨0, le_refl _, rfl⟩
    | succ k ih =>
      obtain ⟨u, hu, hzu⟩ := ih
      obtain ⟨v, huv, hzv⟩ := later_zero h₁ h₂ hzu
      exact ⟨v, by omega, hzv⟩
  obtain ⟨m, hm, hzm⟩ := arbitrarilyLate (n+1)
  exact ⟨m, hzm, hm⟩

end OMA.R_oeis_a182457_R1
