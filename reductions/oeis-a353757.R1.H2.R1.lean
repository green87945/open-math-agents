import OMAReductions.R_oeis_a353757_R1

/-! Separate two infinite families of A353757 by opposite strict signs.
For odd k, every local prime-power factor in f(k) is at least the
corresponding prime power. For even k, the factor at 2 supplies a
factor-of-four saving compared with k². For a sufficiently large prime p,
Bertrand gives a previous prime at least (p+1)/2; then f(p) beats the
upper bound for f(p+1). Conversely the sum of divisors of 2^j is odd and
its lower bound exceeds f(2^j). -/

namespace A353757Signs

open OMA.S_oeis_a353757

private theorem prev_spec {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    let q := Nat.nth Nat.Prime (Nat.primeCounting p - 2)
    (2 ≤ q ∧ q < p) ∧ (∀ r < p, r.Prime → r ≤ q) := by
  let j := Nat.primeCounting' p
  have hj : 0 < j := by
    have h := Nat.primeCounting'_eq_zero_iff (n:=p)
    dsimp [j]
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
  have hcount : Nat.primeCounting p = j+1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    simp [Nat.count_succ, hp, j, Nat.primeCounting']
  have hidx : Nat.primeCounting p - 2 = k := by omega
  have hpn : Nat.nth Nat.Prime (k+1) = p := by
    have he : Nat.count Nat.Prime p = k+1 := by
      change j = k+1
      omega
    rw [←he]
    exact Nat.nth_count hp
  dsimp
  rw [hidx]
  refine ⟨⟨(Nat.prime_nth_prime k).two_le, ?_⟩, ?_⟩
  · rw [← hpn]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  · intro r hr hrp
    exact Nat.le_nth_of_lt_nth_succ (by simpa only [hpn] using hr) hrp

private theorem local_product {n : ℕ} (hn : n ≠ 0) :
    f n = ∏ p ∈ n.primeFactors,
      (p^(n.factorization p - 1)*(p-1)) *
        (if p=2 then 1 else Nat.nth Nat.Prime (Nat.primeCounting p - 2)) ^ n.factorization p := by
  unfold f shiftDown
  rw [Nat.totient_eq_prod_factorization hn, ← Finsupp.prod_mul]
  rfl

theorem odd_lower {n : ℕ} (hn : 0 < n) (hodd : Odd n) : n ≤ f n := by
  rw [local_product hn.ne']
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  apply Finset.prod_le_prod' 
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp2 : 2 < p := by
    have hpmin := hp'.two_le
    have hne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    omega
  have hf : 0 < n.factorization p := hp'.factorization_pos_of_dvd hn.ne' hpd
  let e := n.factorization p - 1
  have he : n.factorization p = e+1 := by dsimp [e]; omega
  have hpnot : p ≠ 2 := by omega
  simp only [if_neg hpnot]
  change p ^ n.factorization p ≤
    (p^(n.factorization p-1)*(p-1))* (Nat.nth Nat.Prime (Nat.primeCounting p-2)) ^ n.factorization p
  have hb : 2 ≤ (Nat.nth Nat.Prime (Nat.primeCounting p-2)) ^ n.factorization p := by
    calc
      2 ≤ Nat.nth Nat.Prime (Nat.primeCounting p-2) := (prev_spec hp' hp2).1.1
      _ ≤ _ := by simpa using Nat.pow_le_pow_right (Nat.prime_nth_prime _).pos (show 1 ≤ n.factorization p by omega)
  conv_lhs => rw [he, pow_succ]
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul_left (p-1) hb
  nlinarith only [h, hp2, show p=(p-1)+1 by omega]

theorem even_upper {n : ℕ} (hn : 0 < n) (hev : Even n) : 4 * f n ≤ n^2 := by
  have ht : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hev, hn.ne'⟩
  let w := fun p : ℕ => if p=2 then (4:ℕ) else 1
  have hw : ∏ p ∈ n.primeFactors, w p = 4 := by simp [w,ht]
  rw [←hw,local_product hn.ne',←Finset.prod_mul_distrib]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  rw [pow_two, show n.factorization.prod (· ^ ·) = ∏ p ∈ n.primeFactors, p^n.factorization p from rfl,
    ←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  let k := n.factorization p
  have hk : 0 < k := hp'.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  change w p * ((p^(k-1)*(p-1))*(if p=2 then 1 else Nat.nth Nat.Prime (Nat.primeCounting p-2))^k) ≤ p^k*p^k
  by_cases h : p=2
  · subst p
    have hke : k = (k-1)+1 := by omega
    simp [w]
    conv_rhs => rw [hke,pow_succ]
    have hpos : 1 ≤ (2:ℕ)^(k-1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
    nlinarith
  · have hq : Nat.nth Nat.Prime (Nat.primeCounting p-2) ≤ p :=
      (prev_spec hp' (by have := hp'.two_le; omega)).1.2.le
    have hpow := Nat.pow_le_pow_left hq k
    have hdec : p^(k-1)*(p-1) ≤ p^k := by
      conv_rhs => rw [show k=(k-1)+1 by omega,pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
    simpa [w,h] using Nat.mul_le_mul hdec hpow

private theorem sigma_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p+1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hp
  simpa [Finset.sum_range_succ, add_comm] using h

theorem prime_sign {p : ℕ} (hp : p.Prime) (hp7 : 5 ≤ p) : a p < 0 := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hmod : p%2=1 := Nat.odd_iff.mp ho
  let r := (p-1)/2
  have h2r : 2*r=p-1 := by dsimp [r]; omega
  obtain ⟨q,hqp,hqr,hqhi⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
  have hprev := (prev_spec hp (by omega)).2 q (by omega) hqp
  have hlow : p+1 ≤ 2 * Nat.nth Nat.Prime (Nat.primeCounting p-2) := by omega
  have he : Even (p+1) := by
    rw [even_iff_two_dvd]; exact Nat.dvd_of_mod_eq_zero (by omega)
  have hup := even_upper (show 0 < p+1 by omega) he
  have hv : f p = (p-1) * Nat.nth Nat.Prime (Nat.primeCounting p-2) := by
    unfold f shiftDown
    simp [Nat.totient_prime hp, hp.factorization, show p ≠ 2 by omega]
  have ht : f (p+1) < f p := by
    rw [hv]
    have h := Nat.mul_le_mul_left (2*(p-1)) hlow
    have hp' : p=(p-1)+1 := by omega
    nlinarith only [h, hup, hp7, hp', sq_nonneg (p-1-3 : ℤ)]
  unfold a
  rw [sigma_prime hp]
  exact sub_neg.mpr (by exact_mod_cast ht)

private theorem sigma_two (k : ℕ) :
    ArithmeticFunction.sigma 1 (2^(k+1)) = 2^(k+2)-1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h (t : ℕ) : (∑ i ∈ Finset.range t, (2:ℕ)^i)+1 = 2^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ,pow_succ]; omega
  have hh := h (k+2)
  exact Nat.eq_sub_of_add_eq hh

theorem two_power_sign (k : ℕ) : 0 < a (2^(k+1)) := by
  have hb : 1 ≤ (2:ℕ)^k := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hform : 2^(k+2) = 4 * (2:ℕ)^k := by
    rw [pow_add]; ring
  have ho : Odd ((2:ℕ)^(k+2)-1) := ⟨2*(2:ℕ)^k-1,by omega⟩
  have hlow := odd_lower (show 0 < (2:ℕ)^(k+2)-1 by omega) ho
  have hval : f (2^(k+1)) = 2^k := by
    unfold f shiftDown
    rw [Nat.totient_prime_pow_succ Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_two]
    rw [Finsupp.prod_single_index (by simp)]
    simp
  have hgt : f (2^(k+1)) < f (ArithmeticFunction.sigma 1 (2^(k+1))) := by
    rw [hval, sigma_two]
    omega
  unfold a
  exact sub_pos.mpr (by exact_mod_cast hgt)

end A353757Signs

namespace OMA.R_oeis_a353757_R1_H2_R1

open OMA.S_oeis_a353757

/-- Odd composite inputs beyond the checked range. -/
def H1 : Prop := ∀ n : ℕ, 100000 < n → Odd n → ¬ n.Prime → a n ≠ 0

/-- Even inputs beyond the checked range other than powers of 2. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → Even n → (∀ k : ℕ, n ≠ 2^(k+1)) → a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a353757_R1.H2 := by
  intro oddCase evenCase n hn
  by_cases hp : n.Prime
  · exact (A353757Signs.prime_sign hp (by omega)).ne
  · by_cases he : Even n
    · by_cases h : ∃ k : ℕ, n = 2^(k+1)
      · obtain ⟨k,rfl⟩ := h
        exact (A353757Signs.two_power_sign k).ne'
      · exact evenCase n hn he (by simpa only [not_exists] using h)
    · exact oddCase n hn (Nat.not_even_iff_odd.mp he) hp

end OMA.R_oeis_a353757_R1_H2_R1
