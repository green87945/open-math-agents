import OMAStatements.S_oeis_a080735

/-!
The weak conjecture is a consequence of convergence. If the multiplier is
one the sequence is at most linear. If x and y share a divisor d > 1, the
first multiplication, if it occurs, produces a multiple of d greater than
d. All later additions preserve this and no later term is prime. Both
cases therefore have normalized logarithmic limit zero. The only
remaining strong limits are the unit-step and larger-step coprime cases.
Dirichlet's theorem separately shows that prime hits in the coprime
regime cannot stop: a tail without primes would traverse one entire
reduced arithmetic progression.
-/

namespace OMA.R_oeis_a080735_R1
open OMA.S_oeis_a080735 Filter
open scoped Topology

theorem step (x y n : ℕ) (hn : 1 ≤ n) :
    a x y (n + 1) = if (a x y n).Prime then x * a x y n else a x y n + y := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem pos_a (x y : ℕ) (hx : 0 < x) (n : ℕ) (hn : 1 ≤ n) : 0 < a x y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simp [h, a]
    · rw [step x y n (by omega)]
      have hp := ih (by omega)
      split
      · exact Nat.mul_pos hx hp
      · omega

theorem elementary_bound (x y : ℕ) (hx : 0 < x) (hxy : x = 1 ∨ ¬ x.Coprime y)
    (n : ℕ) (hn : 1 ≤ n) : a x y n ≤ x * (1 + n * y) := by
  rcases hxy with rfl | hc
  · induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · simp [h, a]
      · specialize ih (by omega)
        rw [step 1 y n (by omega), Nat.add_mul, Nat.one_mul]
        simp only [one_mul] at *
        split <;> omega
  let d := x.gcd y
  have hd : 1 < d := by
    have hp : 0 < x.gcd y := Nat.gcd_pos_of_pos_left y hx
    change x.gcd y ≠ 1 at hc
    omega
  have hdx : d ∣ x := Nat.gcd_dvd_left x y
  have hdy : d ∣ y := Nat.gcd_dvd_right x y
  suffices ∀ n, 1 ≤ n →
      a x y n ≤ 1 + n * y ∨
      (d ∣ a x y n ∧ d < a x y n ∧ a x y n ≤ x * (1 + n*y)) by
    rcases this n hn with h | h
    · exact h.trans (Nat.le_mul_of_pos_left _ hx)
    · exact h.2.2
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · left
      simp [hz, a]
    have hk' : 1 ≤ k := by omega
    specialize ih hk'
    rw [step x y k hk', Nat.succ_mul]
    have hmono : 1 + k * y ≤ 1 + (k * y + y) := by omega
    have hadd : y ≤ x * y := Nat.le_mul_of_pos_left _ hx
    rcases ih with h | ⟨hdiv, hlt, hb⟩
    · by_cases hp : (a x y k).Prime
      · rw [if_pos hp]
        right
        refine ⟨dvd_mul_of_dvd_left hdx _, ?_, Nat.mul_le_mul_left x (h.trans hmono)⟩
        have hh := Nat.le_of_dvd hx hdx
        have hpp := hp.two_le
        calc
          d ≤ x := hh
          _ < x * a x y k := by nlinarith
      · rw [if_neg hp]
        left
        omega
    · have hp : ¬ (a x y k).Prime := by
        intro hp
        rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
      rw [if_neg hp]
      right
      refine ⟨dvd_add hdiv hdy, by omega, ?_⟩
      rw [show 1 + (k*y+y) = 1 + k*y + y by omega, Nat.mul_add]
      omega

theorem zero_limit (x y : ℕ) (hx : 0 < x) (hxy : x = 1 ∨ ¬ x.Coprime y) :
    Tendsto (fun n : ℕ => Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  let c : ℝ := (x : ℝ) * ((y : ℝ) + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hf := (isLittleO_log_rpow_atTop (r := (1/2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      hf.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc' : Tendsto (fun n : ℕ => Real.log c / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    exact Tendsto.div_atTop tendsto_const_nhds
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hh : Tendsto (fun n : ℕ => Real.log c / Real.sqrt (n : ℝ) +
      Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa using hc'.add hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp := pos_a x y hx n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp : 1 ≤ (a x y n : ℝ))) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp := pos_a x y hx n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hb : (a x y n : ℝ) ≤ c * n := by
      have h := elementary_bound x y hx hxy n hn
      have h' : a x y n ≤ x * ((y+1)*n) := by
        apply h.trans
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm y n]
        omega
      dsimp [c]
      rw [mul_assoc]
      exact_mod_cast h'
    rw [← add_div, ← Real.log_mul hc.ne' hn'.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp) hb) (Real.sqrt_nonneg _)

theorem strong_implies_weak {f : ℕ → ℝ} {C : ℝ} (h : Tendsto f atTop (𝓝 C)) :
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → |f n| ≤ B := by
  have he : ∀ᶠ n in atTop, |f n - C| < 1 := by
    have ht : Tendsto (fun n => |f n - C|) atTop (𝓝 0) := by
      simpa using (h.sub (tendsto_const_nhds (x := C))).abs
    exact ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let S : ℝ := ∑ i ∈ Finset.range N, |f i|
  refine ⟨max S (|C| + 1), fun n _ => ?_⟩
  by_cases hn : N ≤ n
  · apply le_trans _ (le_max_right _ _)
    have ht := abs_add_le (f n - C) C
    rw [sub_add_cancel] at ht
    have := hN n hn
    linarith
  · apply le_trans _ (le_max_left _ _)
    exact Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_range.mpr (by omega))


/-- In the coprime regime, there cannot be a final prime: after a hypothetical
last prime the values would follow one reduced arithmetic progression. -/
theorem primes_keep_returning (x y : ℕ) (hy : 0 < y) (hxy : x.Coprime y)
    (N : ℕ) : ∃ n, N ≤ n ∧ (a x y n).Prime := by
  have hcop : ∀ n, 1 ≤ n → (a x y n).Coprime y := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · simp [hz, a]
      specialize ih (by omega)
      rw [step x y n (by omega)]
      split
      · exact hxy.mul_left ih
      · exact Nat.coprime_add_self_left.mpr ih
  let m := max N 1
  have hm : 1 ≤ m := le_max_right _ _
  by_contra h
  push Not at h
  have hlin (k : ℕ) : a x y (m+k) = a x y m + k*y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, step x y (m+k) (by omega),
        if_neg (h (m+k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))), ih, Nat.succ_mul]
      omega
  obtain ⟨p, hgt, hp, heq⟩ := Nat.forall_exists_prime_gt_and_modEq (a x y m) hy.ne' (hcop m hm)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hgt.le).mp heq.symm
  have hval : a x y (m+k) = p := by
    rw [hlin, Nat.mul_comm k y, ← hk]
    omega
  apply h (m+k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  rwa [hval]

def H1 : Prop := ∀ x : ℕ, 1 < x →
  ∃ C : ℝ, Tendsto (fun n : ℕ => Real.log (a x 1 n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 C)

def H2 : Prop := ∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y →
  ∃ C : ℝ, Tendsto (fun n : ℕ => Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 C)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080735.main := by
  intro h1 h2 x y hx hy
  have hs : ∃ C : ℝ, Tendsto (fun n : ℕ => Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 C) := by
    by_cases htriv : x = 1 ∨ ¬ x.Coprime y
    · exact ⟨0, zero_limit x y hx htriv⟩
    have hgt : 1 < x := by
      have hn : x ≠ 1 := fun hx0 => htriv (Or.inl hx0)
      omega
    by_cases hy1 : y = 1
    · subst y
      exact h1 x hgt
    · exact h2 x y hgt (by omega) (by by_contra hc; exact htriv (Or.inr hc))
  exact ⟨hs, by obtain ⟨C, hC⟩ := hs; exact strong_implies_weak hC⟩
end OMA.R_oeis_a080735_R1
