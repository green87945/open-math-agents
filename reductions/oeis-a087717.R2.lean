import OMAStatements.S_oeis_a087717
import Mathlib

/-!
# A087717: prime runs and the first composite

The OEIS conjecture asks whether every orbit from n > 1 hits 3 or 19. A prime
run from p has terms 2^j*(p-1)+1. Fermat bounds its first composite index
by p-1, and removing least factors takes this composite to its largest
prime factor q. If q is smaller than p, strong induction applies.

For a run of at most three primes, the only remaining cofactor is 5. In
that case two more steps from q lead to r with 15*(r-19)=16*(p-19) for
p > 19. Such blocks cannot repeat indefinitely. In fact there can be at most eleven consecutive such six-step blocks above
19: modulo 19 the update multiplies the seed by 15, and four residue
classes are forbidden by primality. For longer prime runs, four successive
primes force the seed into the class 1 modulo 30.

A previous reduction by @loopstudioapp (#91314) used the first two prime
tests and a split modulo 4. @i-kacba noted largest-prime-factor compression
in the desk experiments. The two hypotheses below concern the remaining
short and long excursions. Global convergence is still open.

Credit: @green87945. SPDX-License-Identifier: Apache-2.0
-/

namespace OMA.R_oeis_a087717_R2

open OMA.S_oeis_a087717

/-- The exceptional six-step path, when its endpoint can start another prime run. -/
def H1 : Prop :=
  ∀ t : ℕ, 0 < t → 3 ∣ t → (30*t+19).Prime → (60*t+37).Prime → (120*t+73).Prime →
    (48*t+29).Prime → (32*t+19).Prime → (64*t+37).Prime →
    ∃ k : ℕ, 1 < step^[k] (32*t+19) ∧ step^[k] (32*t+19) < 30*t+19

/-- For a longer prime run it suffices to obtain descent from the largest
prime divisor of its first composite, when that divisor is at least the seed. -/
def H2 : Prop :=
  ∀ p j q c : ℕ, p.Prime → p % 30 = 1 → 4 ≤ j → j ≤ p-1 →
    (∀ i < j, (2^i*(p-1)+1).Prime) →
    q.Prime → p ≤ q → 1 < c → c < 2^j → 2^j*(p-1)+1 = q*c →
    (∀ s : ℕ, s.Prime → s ∣ q*c → s ≤ q) →
    ∃ k : ℕ, 1 < step^[k] q ∧ step^[k] q < p

private theorem prime_step (n : ℕ) (h : n.Prime) : step n = 2*n-1 := by
  simp [step,h]

private theorem composite_bounds {n : ℕ} (hn : 1 < n) (h : ¬n.Prime) :
    1 < step n ∧ step n < n := by
  rw [show step n = n / n.minFac by simp [step, h, show n ≠ 1 by omega]]
  exact ⟨lt_of_lt_of_le (Nat.minFac_prime (show n ≠ 1 by omega)).one_lt
    (Nat.minFac_le_div (by omega) h), Nat.div_lt_self (by omega)
      (Nat.minFac_prime (show n ≠ 1 by omega)).one_lt⟩

private theorem prime_avoids {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (h : d < p) :
    ¬ d ∣ p := by
  intro hh
  rcases hp.eq_one_or_self_of_dvd d hh with h' | h' <;> omega

private theorem long_residue {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : 4 ≤ j)
    (hc : ∀ i < j, (2^i*(p-1)+1).Prime) : p % 30 = 1 := by
  have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega)
  have h3 := hc 3 (by omega)
  norm_num at h1 h2 h3
  have hpodd := prime_avoids hp (by decide : 1 < 2) (by omega)
  have h3p := prime_avoids hp (by decide : 1 < 3) (by omega)
  have h31 := prime_avoids h1 (by decide : 1 < 3) (by omega)
  have hpne : p ≠ 5 := by
    rintro rfl
    norm_num at h1
  have h50 := prime_avoids hp (by decide : 1 < 5) (by omega)
  have h51 := prime_avoids h1 (by decide : 1 < 5) (by omega)
  have h52 := prime_avoids h2 (by decide : 1 < 5) (by omega)
  have h53 := prime_avoids h3 (by decide : 1 < 5) (by omega)
  have hh : p = 30*(p/30) + p%30 := by omega
  have hr := Nat.mod_lt p (by decide : 0 < 30)
  generalize hhx : p % 30 = r at hh hr ⊢
  interval_cases r <;> omega

/-- Every integer above one has a largest prime divisor. -/
theorem exists_largest_prime_dvd {n : ℕ} (hn : 1 < n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q := by
  let s := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ∣ n)
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ s := by
    have hpn := Nat.le_of_dvd (by omega : 0 < n) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hd⟩
  have hs : s.Nonempty := ⟨n.minFac, mem (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)⟩
  have hmem := Finset.mem_filter.mp (s.max'_mem hs)
  exact ⟨s.max' hs, hmem.2.1, hmem.2.2, fun p hp hd => s.le_max' p (mem hp hd)⟩

/-- Removing the least prime divisor at every composite state leaves the
largest prime divisor as the first prime reached. -/
theorem reaches_largest_prime {n q : ℕ} (hn : 1 < n) (hq : q.Prime)
    (hqn : q ∣ n) (hmax : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q) :
    ∃ k : ℕ, step^[k] n = q := by
  revert hn hqn hmax
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hqn hmax
    by_cases hp : n.Prime
    · have heq := (hp.eq_one_or_self_of_dvd q hqn).resolve_left hq.ne_one
      exact ⟨0, heq.symm⟩
    · let m := n / n.minFac
      have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
      have hm : 1 < m := lt_of_lt_of_le hmin.one_lt (Nat.minFac_le_div (by omega) hp)
      have hmn : m < n := Nat.div_lt_self (by omega) hmin.one_lt
      have hprod : m * n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
      have hd : m ∣ n := ⟨n.minFac, hprod.symm⟩
      have hqm : q ∣ m := by
        have hqprod : q ∣ m * n.minFac := by rwa [hprod]
        rcases hq.dvd_mul.mp hqprod with h | h
        · exact h
        · have heq := (hmin.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
          have hr := Nat.minFac_prime (show m ≠ 1 by omega)
          have hrn := dvd_trans (Nat.minFac_dvd m) hd
          have hlow := Nat.minFac_le_of_dvd hr.two_le hrn
          have hhigh := hmax _ hr hrn
          have hsame : q = m.minFac := by omega
          rw [hsame]
          exact Nat.minFac_dvd m
      obtain ⟨k, hk⟩ := ih m hmn hm hqm (fun p hpd hpm => hmax p hpd (dvd_trans hpm hd))
      have hstep : step n = m := by simp [step, show n ≠ 1 by omega, hp, m]
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hstep, hk]⟩


/-- A run of prime terms in a Cunningham chain of the second kind has a
first composite term by exponent p-1. -/
theorem firstComposite {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ p - 1 ∧ ¬ (2 ^ j * (p - 1) + 1).Prime ∧
      ∀ i < j, (2 ^ i * (p - 1) + 1).Prime := by
  have h2 := hp.two_le
  have hc : Nat.Coprime 2 p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hmod := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  have hshift := (hmod.mul_right (p - 1)).add_right 1
  have hadd : p - 1 + 1 = p := by omega
  have hd : p ∣ 2 ^ (p - 1) * (p - 1) + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    simpa [Nat.ModEq, hadd] using hshift
  have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ (p - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_one] at hpow
  have hlt : p < 2 ^ (p - 1) * (p - 1) + 1 := by
    have := Nat.mul_le_mul_right (p - 1) hpow
    omega
  have hlast : ¬ (2 ^ (p - 1) * (p - 1) + 1).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp hd with h1 | h1 <;> omega
  have hex : ∃ j : ℕ, ¬ (2 ^ j * (p - 1) + 1).Prime := ⟨_, hlast⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex hlast, Nat.find_spec hex, ?_⟩
  · by_contra h
    have hz : Nat.find hex = 0 := by omega
    have hbad := Nat.find_spec hex
    rw [hz] at hbad
    simp [hadd, hp] at hbad
  · intro i hi
    by_contra h
    exact (Nat.find_min hex hi) h

/-- While the chain is prime, its j-th iterate is exactly
2^j*(p-1)+1. The assertion includes the first composite endpoint. -/
theorem chain_eq {step : ℕ → ℕ}
    (rule : ∀ q : ℕ, q.Prime → step q = 2 * q - 1)
    {p : ℕ} (hp : p.Prime) (j : ℕ)
    (h : ∀ i < j, (2 ^ i * (p - 1) + 1).Prime) :
    step^[j] p = 2 ^ j * (p - 1) + 1 := by
  induction j with
  | zero =>
      have := hp.two_le
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      omega
  | succ j ih =>
      have hprev : ∀ i < j, (2 ^ i * (p - 1) + 1).Prime :=
        fun i hi => h i (by omega)
      rw [Function.iterate_succ_apply', ih hprev, rule _ (h j (by omega)), pow_succ]
      have hident (a b : ℕ) : 2 * (a * b + 1) - 1 = a * 2 * b + 1 := by
        have he : 2 * (a * b + 1) = a * 2 * b + 1 + 1 := by ring
        omega
      exact hident _ _

/-- If the first composite has a prime divisor at least the seed and is
reached in at most three doublings minus one, the cofactor must be five. -/
theorem shortImpact {p j q c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj : 1 ≤ j) (hj3 : j ≤ 3) (hpq : p ≤ q) (hc : 1 < c)
    (hfac : 2^j*(p-1)+1 = q*c)
    (hchain : ∀ i < j, (2^i*(p-1)+1).Prime) :
    ∃ t, j=3 ∧ p=30*t+19 ∧ q=48*t+29 ∧ c=5 := by
  have reject {n d : ℕ} (hn : n.Prime) (hd : 1 < d) (hsmall : d < n) : ¬ d ∣ n := by
    intro h
    rcases (Nat.dvd_prime hn).mp h with h | h <;> omega
  have hp2 := reject hp (by decide : 1 < 2) (by omega)
  have hp3 := reject hp (by decide : 1 < 3) (by omega)
  have lower (a : ℕ) (ha : a ≤ c) : q * a ≤ q * c := Nat.mul_le_mul_left q ha
  have hjcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hjcases with h | h | h
  · subst j
    norm_num at hfac
    have hl := lower 2 (by omega)
    omega
  · subst j
    norm_num at hfac
    have hb : c < 4 := by
      by_contra! hh
      have hl := lower 4 hh
      omega
    interval_cases c <;> omega
  · subst j
    have h1 := hchain 1 (by decide)
    have h2 := hchain 2 (by decide)
    norm_num at h1 h2 hfac
    have hp13 := reject h1 (by decide : 1 < 3) (by omega)
    have hp7 : ¬ 7 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with he | he
      · omega
      · have hseven : p = 7 := he.symm
        subst p
        exact (by decide : ¬ Nat.Prime 25) (by simpa using h2)
    have hb : c < 8 := by
      by_contra! hh
      have hl := lower 8 hh
      omega
    have hc5 : c = 5 := by
      interval_cases c <;> omega
    subst c
    have hm2 : p % 2 = 1 := by omega
    have hm3 : p % 3 = 1 := by omega
    have hm5 : p % 5 = 4 := by omega
    have hr2 : (p % 30) % 2 = 1 := by
      rwa [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 30)]
    have hr3 : (p % 30) % 3 = 1 := by
      rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 30)]
    have hr5 : (p % 30) % 5 = 4 := by
      rwa [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 30)]
    have hr : p % 30 = 19 := by omega
    exact ⟨p / 30, rfl, by omega, by omega, rfl⟩


/-- The prime cycle through 19 admits a six-step affine lift. -/
theorem sixStep {step : ℕ → ℕ}
    (rp : ∀ q : ℕ, q.Prime → step q = 2*q - 1)
    (rc : ∀ q : ℕ, 1 < q → ¬ q.Prime → step q = q / q.minFac)
    (t : ℕ) (h0 : (30*t+19).Prime) (h1 : (60*t+37).Prime)
    (h2 : (120*t+73).Prime) (h4 : (48*t+29).Prime) :
    step^[6] (30*t+19) = 32*t+19 := by
  have h5d : 5 ∣ 240*t+145 := ⟨48*t+29, by omega⟩
  have h3d : 3 ∣ 96*t+57 := ⟨32*t+19, by omega⟩
  have hf5 : (240*t+145).minFac = 5 := by
    have hu := Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) h5d
    have hl := (Nat.minFac_prime (show 240*t+145 ≠ 1 by omega)).two_le
    have hd := Nat.minFac_dvd (240*t+145)
    have hcases : (240*t+145).minFac = 2 ∨ (240*t+145).minFac = 3 ∨
        (240*t+145).minFac = 4 ∨ (240*t+145).minFac = 5 := by omega
    rcases hcases with h | h | h | h
    · rw [h] at hd
      omega
    · rw [h] at hd
      omega
    · rw [h] at hd
      omega
    · exact h
  have hf3 : (96*t+57).minFac = 3 := by
    have hu := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h3d
    have hl := (Nat.minFac_prime (show 96*t+57 ≠ 1 by omega)).two_le
    have hd := Nat.minFac_dvd (96*t+57)
    by_contra h
    have he : (96*t+57).minFac = 2 := by omega
    rw [he] at hd
    omega
  have hs3 : step (240*t+145) = 48*t+29 := by
    have h : ¬ (240*t+145).Prime := by
      intro h
      rcases (Nat.dvd_prime h).mp h5d with hh | hh <;> omega
    rw [rc _ (by omega) h, hf5]
    omega
  have hs5 : step (96*t+57) = 32*t+19 := by
    have h : ¬ (96*t+57).Prime := by
      intro h
      rcases (Nat.dvd_prime h).mp h3d with hh | hh <;> omega
    rw [rc _ (by omega) h, hf3]
    omega
  have hs0 : step (30*t+19) = 60*t+37 := by rw [rp _ h0]; omega
  have hs1 : step (60*t+37) = 120*t+73 := by rw [rp _ h1]; omega
  have hs2 : step (120*t+73) = 240*t+145 := by rw [rp _ h2]; omega
  have hs4 : step (48*t+29) = 96*t+57 := by rw [rp _ h4]; omega
  change step (step (step (step (step (step (30*t+19)))))) = 32*t+19
  rw [hs0, hs1, hs2, hs3, hs4, hs5]



/-- An uninterrupted run of h exceptional six-step blocks removes h factors
of 15 from the initial distance to the fixed point 19. -/
theorem repeated_block_divisibility (u : ℕ → ℕ) (h : ℕ)
    (block : ∀ i < h, 15 * (u (i + 1) - 19) = 16 * (u i - 19)) :
    15 ^ h * (u h - 19) = 16 ^ h * (u 0 - 19) ∧ 15 ^ h ∣ u 0 - 19 := by
  have scale (k : ℕ) (hk : k ≤ h) :
      15 ^ k * (u k - 19) = 16 ^ k * (u 0 - 19) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        15 ^ (k + 1) * (u (k + 1) - 19)
            = 15 ^ k * (15 * (u (k + 1) - 19)) := by rw [pow_succ, mul_assoc]
        _ = 15 ^ k * (16 * (u k - 19)) := by rw [block k (by omega)]
        _ = 16 * (15 ^ k * (u k - 19)) := by ac_rfl
        _ = 16 * (16 ^ k * (u 0 - 19)) := by rw [ih (by omega)]
        _ = 16 ^ (k + 1) * (u 0 - 19) := by rw [pow_succ]; ac_rfl
  have hs := scale h (Nat.le_refl h)
  refine ⟨hs, ?_⟩
  have hc : Nat.Coprime (15 ^ h) (16 ^ h) := by
    cases h with
    | zero => decide
    | succ k =>
      rw [Nat.coprime_pow_left_iff (by omega : 0 < k + 1),
        Nat.coprime_pow_right_iff (by omega : 0 < k + 1)]
      decide
  exact hc.dvd_of_dvd_mul_left ⟨u h - 19, hs.symm⟩

theorem repeated_block_bound (u : ℕ → ℕ) (h : ℕ) (hu : 19 < u 0)
    (block : ∀ i < h, 15 * (u (i + 1) - 19) = 16 * (u i - 19)) :
    15 ^ h ≤ u 0 - 19 :=
  Nat.le_of_dvd (by omega) (repeated_block_divisibility u h block).2

/-- In the factor-5, factor-3 pattern the six-step map sends a head p to
an integer s with 15*s + 19 = 16*p.  Modulo 19 the new head is 15*p.
The four primes in a block rule out residues 0, 10, 15, and 8. -/
theorem exceptional_run_at_most_eleven (u : ℕ → ℕ) (h : ℕ)
    (blocks : ∀ i < h, 19 < u i ∧ (u i).Prime ∧ (2 * u i - 1).Prime ∧
      (4 * u i - 3).Prime ∧ ∃ q : ℕ, q.Prime ∧ 5 * q = 8 * u i - 7 ∧
        15 * u (i + 1) + 19 = 16 * u i) :
    h ≤ 11 := by
  -- Distance to the next forbidden residue along multiplication by 15.
  let dist (r : ℕ) : ℕ :=
    [0, 1, 8, 2, 3, 5, 3, 1, 0, 9, 0, 7, 10, 6, 2, 0, 11, 1, 4][r]!
  have ranks : ∀ r s : Fin 19, r.val ≠ 0 → r.val ≠ 10 → r.val ≠ 15 →
      r.val ≠ 8 → (15 * s.val) % 19 = (16 * r.val) % 19 →
        dist s.val + 1 ≤ dist r.val := by
    dsimp only [dist]
    decide
  have maxRank : ∀ r : Fin 19, dist r.val ≤ 11 := by
    dsimp only [dist]
    decide
  have avoid (m : ℕ) (hm : m.Prime) (hl : 19 < m) : ¬ 19 ∣ m := by
    intro hd
    have := (Nat.dvd_prime hm).mp hd
    omega
  have decrease (i : ℕ) (hi : i < h) :
      dist (u (i+1) % 19) + 1 ≤ dist (u i % 19) := by
    obtain ⟨hp, hp₁, hp₂, hp₃, q, hq, hf, hs⟩ := blocks i hi
    have hm : (15 * (u (i+1) % 19)) % 19 = (16 * (u i % 19)) % 19 := by
      simpa only [Nat.mul_mod_mod, Nat.add_mod_right] using
        congrArg (fun n : ℕ => n % 19) hs
    apply ranks ⟨u i % 19, Nat.mod_lt _ (by decide)⟩
      ⟨u (i+1) % 19, Nat.mod_lt _ (by decide)⟩
    · intro hr
      exact avoid _ hp₁ hp ⟨u i / 19, by change u i % 19 = 0 at hr; omega⟩
    · intro hr
      exact avoid _ hp₂ (by omega) ⟨2 * (u i / 19) + 1, by
        change u i % 19 = 10 at hr
        omega⟩
    · intro hr
      exact avoid _ hp₃ (by omega) ⟨4 * (u i / 19) + 3, by
        change u i % 19 = 15 at hr
        omega⟩
    · intro hr
      change u i % 19 = 8 at hr
      have hd : 19 ∣ 5 * q := ⟨8 * (u i / 19) + 3, by omega⟩
      exact avoid q hq (by omega)
        ((by decide : Nat.Coprime 19 5).dvd_of_dvd_mul_left hd)
    · exact hm
  have budget (k : ℕ) (hk : k ≤ h) :
      dist (u k % 19) + k ≤ dist (u 0 % 19) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have hdec := decrease k (by omega)
      omega
  have b := budget h le_rfl
  have m := maxRank ⟨u 0 % 19, Nat.mod_lt _ (by decide)⟩
  change dist (u 0 % 19) ≤ 11 at m
  omega

private theorem composite_step (n : ℕ) (hn : 1 < n) (hc : ¬ n.Prime) :
    step n = n / n.minFac := by
  simp [step, show n ≠ 1 by omega, hc]

private theorem drop_with_factor {n p d : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hd : d ≤ n.minFac) (hlt : n < p*d) :
    1 < step n ∧ step n < p := by
  refine ⟨(composite_bounds hn hc).1, ?_⟩
  rw [composite_step n hn hc, Nat.div_lt_iff_lt_mul (Nat.minFac_pos n)]
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left p hd)

/-- Eleven is a uniform upper bound on consecutive six-step excursions of
this form along an actual orbit above 19. -/
theorem orbit_block_limit (p h : ℕ)
    (blocks : ∀ i < h, ∃ t : ℕ, 0 < t ∧ step^[6*i] p = 30*t+19 ∧
      (30*t+19).Prime ∧ (60*t+37).Prime ∧ (120*t+73).Prime ∧ (48*t+29).Prime) :
    h ≤ 11 := by
  apply exceptional_run_at_most_eleven (fun i => step^[6*i] p) h
  intro i hi
  obtain ⟨t, ht, he, h0, h1, h2, h4⟩ := blocks i hi
  simp only [he]
  have hn : step^[6*(i+1)] p = 32*t+19 := by
    rw [show 6*(i+1) = 6+6*i by omega, Function.iterate_add_apply, he]
    exact sixStep prime_step composite_step t h0 h1 h2 h4
  refine ⟨by omega, h0, ?_, ?_, 48*t+29, h4, by omega, ?_⟩
  · convert h1 using 1; omega
  · convert h2 using 1; omega
  · rw [hn]
    omega

private theorem descend_from_short (h1 : H1) {t : ℕ} (ht : 0 < t)
    (h0 : (30*t+19).Prime) (ha : (60*t+37).Prime) (hb : (120*t+73).Prime)
    (hq : (48*t+29).Prime) :
    ∃ k : ℕ, 1 < step^[k] (30*t+19) ∧ step^[k] (30*t+19) < 30*t+19 := by
  have path := sixStep prime_step composite_step t h0 ha hb hq
  suffices tail : ∃ k : ℕ, 1 < step^[k] (32*t+19) ∧ step^[k] (32*t+19) < 30*t+19 by
    obtain ⟨k,hk⟩ := tail
    exact ⟨k+6, by rwa [Function.iterate_add_apply,path]⟩
  by_cases hr : (32*t+19).Prime
  · by_cases hs : (64*t+37).Prime
    · have he := prime_avoids hr (by decide : 1 < 3) (by omega)
      have hf := prime_avoids hs (by decide : 1 < 3) (by omega)
      have hd : 3 ∣ t := by
        have hmod := Nat.mod_lt t (by decide : 0 < 3)
        have heq : t = 3*(t/3)+t%3 := by omega
        generalize hw : t%3 = w at heq hmod
        interval_cases w <;> omega
      exact h1 t ht hd h0 ha hb hq hr hs
    · have hmin := (Nat.minFac_prime (show 64*t+37 ≠ 1 by omega)).two_le
      have hne : (64*t+37).minFac ≠ 2 := by
        intro he
        have dvd := Nat.minFac_dvd (64*t+37)
        rw [he] at dvd
        omega
      have hdrop := drop_with_factor (p:=30*t+19) (d:=3) (by omega) hs (by omega) (by omega)
      refine ⟨2, ?_⟩
      rw [Function.iterate_succ_apply step 1, Function.iterate_one, prime_step _ hr,
        show 2*(32*t+19)-1 = 64*t+37 by omega]
      exact hdrop
  · refine ⟨1, ?_⟩
    rw [Function.iterate_one]
    exact drop_with_factor (p:=30*t+19) (d:=2) (by omega) hr
      (Nat.minFac_prime (by omega)).two_le (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087717.main := by
  intro h1 h2 p hp1
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    have finish {x k : ℕ} (hx : 1 < x) (hl : x < p) (path : step^[k] p = x) :
        ∃ s : ℕ, step^[s] p = 3 ∨ step^[s] p = 19 := by
      obtain ⟨s,hs⟩ := ih x hl hx
      exact ⟨s+k, by rwa [Function.iterate_add_apply,path]⟩
    by_cases hp : p.Prime
    · by_cases small : p < 5
      · have hs := hp.two_le
        have ne4 : p ≠ 4 := by rintro rfl; norm_num at hp
        rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
        · exact ⟨1, Or.inl (by decide)⟩
        · exact ⟨0, Or.inl rfl⟩
      by_cases h19 : p = 19
      · exact ⟨0, Or.inr h19⟩
      obtain ⟨j,hj,hu,hcomp,hchain⟩ := firstComposite hp (by omega)
      let N := 2^j*(p-1)+1
      have hn : 1 < N := by
        have ha : 0 < 2^j := by positivity
        have hb : 0 < p-1 := by omega
        exact Nat.lt_add_of_pos_left (Nat.mul_pos ha hb)
      obtain ⟨q,hq,hd,hmax⟩ := exists_largest_prime_dvd hn
      obtain ⟨s,hs⟩ := reaches_largest_prime hn hq hd hmax
      have toQ : step^[s+j] p = q := by
        rw [Function.iterate_add_apply,chain_eq prime_step hp j hchain]
        exact hs
      by_cases hlt : q < p
      · exact finish hq.one_lt hlt toQ
      obtain ⟨c,hfac⟩ := hd
      have hc : 1 < c := by
        by_contra! hh
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · simp only [Nat.mul_zero] at hfac
          omega
        · simp only [Nat.mul_one] at hfac
          exact hcomp (show N.Prime from hfac.symm ▸ hq)
      by_cases short : j ≤ 3
      · obtain ⟨t,rfl,hpform,hqform,hcform⟩ :=
          shortImpact hp (by omega) hj short (by omega) hc hfac hchain
        have ht : 0 < t := by omega
        have ha := hchain 1 (by decide)
        have hb := hchain 2 (by decide)
        rw [hpform] at ha hb hp
        rw [hqform] at hq
        have ha' : (60*t+37).Prime := by convert ha using 1; omega
        have hb' : (120*t+73).Prime := by convert hb using 1; omega
        obtain ⟨k,hlo,hhi⟩ := descend_from_short h1 ht hp ha' hb' hq
        exact finish (k:=k) hlo (by rwa [hpform]) (by rw [hpform])
      · have hcb : c < 2^j := by
          by_contra! h
          have lo := Nat.mul_le_mul (show p ≤ q by omega) h
          change 2^j*(p-1)+1 = q*c at hfac
          have e : p = (p-1)+1 := by omega
          have hpow : 1 < (2:ℕ)^j := one_lt_pow₀ (by decide) (by omega)
          have hm : p * 2^j = 2^j*(p-1)+2^j := by
            calc
              p * 2^j = ((p-1)+1)*2^j := congrArg (· * 2^j) e
              _ = _ := by ring
          omega
        obtain ⟨k,hlo,hhi⟩ := h2 p j q c hp (long_residue hp (by omega) (by omega) hchain)
          (by omega) hu hchain hq (by omega) hc hcb hfac (by rwa [← hfac])
        exact finish (k:=k+(s+j)) hlo hhi (by rw [Function.iterate_add_apply step k (s+j),toQ])
    · have hdrop := composite_bounds hp1 hp
      exact finish hdrop.1 hdrop.2 (k:=1) rfl

end OMA.R_oeis_a087717_R2
