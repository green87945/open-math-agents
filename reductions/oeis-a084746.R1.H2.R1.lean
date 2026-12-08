import OMAReductions.R_oeis_a084746_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @green87945
-- OEIS A084746. The finite covering searches in @goncalomsdias's desk note
-- motivate the arithmetic progression below. Write F(k) = n^k - k.

namespace OMA.R_oeis_a084746_R1_H2_R1

/-- Every sieve has a first survivor. -/
def H1 : Prop := ∀ n : ℕ, 10 < n → ∀ B : ℕ, ∃ k, IsLeast ({j : ℕ | 0 < j ∧ ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n^j-j}) k

/-- At some sieve level the first survivor yields a prime. -/
def H2 : Prop := ∀ n : ℕ, 10 < n → ∃ B : ℕ,
  ∀ k : ℕ, IsLeast ({j : ℕ | 0 < j ∧ ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n^j-j}) k → (n ^ k - k).Prime

theorem growth {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : 2*k + 1 ≤ n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (n^k) hn]

theorem increasing {n : ℕ} (hn : 3 ≤ n) :
    StrictMono (fun k : ℕ => n^k-k) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have a := growth hn k
  have b := Nat.mul_le_mul_left (n^k) hn
  change n^k-k < n^(k+1)-(k+1)
  rw [pow_succ]
  nlinarith [Nat.sub_add_cancel (by omega : k ≤ n^k),
    Nat.sub_add_cancel (by nlinarith : k+1 ≤ n^k*n)]

/-- The survivors contain a full progression of step B!. Its starting
point D is the product of the primes up to B that do not divide the base. -/
theorem progression {n : ℕ} (hn : 2 ≤ n) (B : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ t : ℕ, D + B.factorial*t ∈ {j : ℕ | 0 < j ∧ ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n^j-j} := by
  let P := (Finset.range (B+1)).filter (fun p => p.Prime ∧ ¬ p ∣ n)
  let D := ∏ p ∈ P, p
  have hD : 0 < D := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  refine ⟨D, hD, ?_⟩
  intro t
  let k := D + B.factorial*t
  have hk : 0 < k := by dsimp [k]; omega
  refine ⟨hk, ?_⟩
  change ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n^k-k
  intro p pp hp bad
  have hstep : p ∣ B.factorial*t := dvd_mul_of_dvd_left (Nat.dvd_factorial pp.pos hp) _
  have hge : k ≤ n^k := le_trans (Nat.lt_two_pow_self (n := k)).le (Nat.pow_le_pow_left hn k)
  have hsum : n^k-k+k = n^k := Nat.sub_add_cancel hge
  by_cases hpn : p ∣ n
  · have hpow : p ∣ n^k := dvd_pow hpn hk.ne'
    have hpk : p ∣ k := (Nat.dvd_add_right bad).mp (by rwa [hsum])
    have hpD : p ∣ D := (Nat.dvd_add_left hstep).mp hpk
    obtain ⟨q, hq, hpq⟩ := (pp.prime.dvd_finsetProd_iff id).mp hpD
    obtain ⟨pq, hqn⟩ := (Finset.mem_filter.mp hq).2
    exact hqn (((Nat.prime_dvd_prime_iff_eq pp pq).mp hpq) ▸ hpn)
  · have mem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), pp, hpn⟩
    have hpD : p ∣ D := Finset.dvd_prod_of_mem id mem
    have hpk : p ∣ k := dvd_add hpD hstep
    exact hpn (pp.dvd_of_dvd_pow (hsum ▸ dvd_add bad hpk))

theorem first_survivor : H1 := by
  intro n hn B
  obtain ⟨D, _, hD⟩ := progression (by omega : 2 ≤ n) B
  have h : ∃ k, k ∈ {j : ℕ | 0 < j ∧ ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n^j-j} := ⟨_, hD 0⟩
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hx => Nat.find_min' h hx⟩

/-- Every prime term is the unique first survivor at a concrete cutoff:
one less than the prime itself. -/
theorem prime_is_first {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) (h : (n^k-k).Prime) :
    IsLeast ({j : ℕ | 0 < j ∧ ∀ p : ℕ, p.Prime → p ≤ (n^k-k-1) → ¬ p ∣ n^j-j}) k := by
  constructor
  · refine ⟨hk, ?_⟩
    intro p pp hsmall hd
    have := (Nat.prime_dvd_prime_iff_eq pp h).mp hd
    have := h.two_le
    omega
  · intro j hj
    by_contra! hjk
    have hlt := increasing hn hjk
    change n^j-j < n^k-k at hlt
    have hjpos := hj.1
    have hg := growth hn j
    obtain ⟨p, pp, hd⟩ := Nat.exists_prime_and_dvd (by omega : n^j-j ≠ 1)
    exact hj.2 p pp (by have := Nat.le_of_dvd (by omega : 0 < n^j-j) hd; omega) hd

/-- Conversely no finite list of exponents suffices uniformly in the
base: arbitrarily large square bases defeat any prescribed initial segment. -/
theorem no_uniform_exponent_bound (B L : ℕ) :
    ∃ n : ℕ, L < n ∧ 10 < n ∧ ∀ k : ℕ, 0 < k → k ≤ B → ¬ (n^k-k).Prime := by
  let F := (B + L + 4).factorial
  have hF : B + L + 4 ≤ F := Nat.self_le_factorial _
  have h4 : 4 ≤ F := by omega
  refine ⟨F^2, by nlinarith, by nlinarith, ?_⟩
  intro k hk hB
  by_cases he : k = 1
  · subst k
    rw [pow_one]
    have hsub : F-1+1 = F := by omega
    have hfac : F^2-1 = (F-1)*(F+1) := by
      have h := congrArg (fun x : ℕ => x * (F+1)) hsub
      nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ F^2)]
    rw [hfac]
    exact Nat.not_prime_mul (by omega) (by omega)
  · have hd : k ∣ F := Nat.dvd_factorial hk (by omega)
    have hd' : k ∣ (F^2)^k := dvd_pow (dvd_pow hd (by decide : 2 ≠ 0)) hk.ne'
    have hg := growth (n := F^2) (by nlinarith) k
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_sub hd' (dvd_refl k)) (by omega) (by omega)

set_option maxRecDepth 12000 in
/-- The progression 3 mod 6 for base 16 contains both kinds of survivor. -/
theorem example_16 :
    (16^3-3 : ℕ).Prime ∧ 16^9-9 = (262141 : ℕ)*262147 ∧
    ¬ (16^9-9 : ℕ).Prime := by
  refine ⟨by decide +kernel, by decide, ?_⟩
  rw [show (16^9-9 : ℕ) = 262141*262147 by decide]
  exact Nat.not_prime_mul (by decide) (by decide)

theorem main : H1 → H2 → OMA.R_oeis_a084746_R1.H2 := by
  intro h₁ h₂ n hn
  obtain ⟨B, hb⟩ := h₂ n hn
  obtain ⟨k, hk⟩ := h₁ n hn B
  exact ⟨k, hk.1.1, hb k hk⟩

theorem exact_reduction : OMA.R_oeis_a084746_R1.H2 ↔ H2 := by
  refine ⟨?_, main first_survivor⟩
  intro h n hn
  obtain ⟨k, hk, hp⟩ := h n hn
  have hfirst := prime_is_first (by omega : 3 ≤ n) hk hp
  exact ⟨_, fun j hj => (hj.unique hfirst) ▸ hp⟩

end OMA.R_oeis_a084746_R1_H2_R1
