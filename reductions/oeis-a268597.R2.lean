import OMAStatements.S_oeis_a268597

/-!
# A268597: exact doubling of the least witness

An output congruent to 3 modulo 4 forces the input to be divisible by 4.
Halving and doubling then identify whole witness sets, including empty ones.
For the remaining two classes we give explicit witnesses from prime pairs and odd prime powers.
The project desk notes of 2026-12-02 (scaling) and 2026-11-30 (semiprimes)
supply the forward constructions. Reduction R1 splits at the finite cutoff 200.
The converse below forces divisibility by four and gives equality of the minima.
-/

namespace OMA.R_oeis_a268597_R2

open OMA.S_oeis_a268597

/-- Realize the even remainder for an odd core outside the two explicit families. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 1 < m →
    (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ m + 1 = p + q) →
    (¬ ∃ p j : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ m = p ^ j) →
    ∃ x : ℕ, 0 < x ∧ (x - 1) % Nat.totient x = m - 1

/-- Realize the first doubled remainder for the same exceptional odd cores. -/
def H2 : Prop := ∀ m : ℕ, Odd m → 1 < m →
    (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ m + 1 = p + q) →
    (¬ ∃ p j : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ m = p ^ j) →
    ∃ x : ℕ, 0 < x ∧ (x - 1) % Nat.totient x = 2 * m - 1

/-- A divisor common to the totient and the shifted remainder divides the input. -/
theorem common_dvd {x d : ℕ} (hx : 0 < x) (ht : d ∣ x.totient) (hr : d ∣ ((x - 1) % x.totient + 1)) : d ∣ x := by
  have he := Nat.mod_add_div (x - 1) x.totient
  have he' : ((x - 1) % x.totient + 1) + x.totient * ((x - 1) / x.totient) = x := by omega
  exact he' ▸ dvd_add hr (dvd_mul_of_dvd_left ht _)

private theorem shifted_remainder {x q r : ℕ} (he : x = q * x.totient + r)
    (hr : 0 < r) (hle : r ≤ x.totient) : ((x - 1) % x.totient + 1) = r := by
  rw [Nat.mul_comm q _] at he
  have hh : x - 1 = (r - 1) + x.totient * q := by omega
  rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show r - 1 < x.totient by omega)]
  omega

/-- Two nontrivial coprime odd factors each supply a factor of two in the totient. -/
private theorem split_odd (y : ℕ) : y % 2 = 1 → 1 < y →
    (∃ p k : ℕ, p.Prime ∧ p % 2 = 1 ∧ y = p ^ (k + 1)) ∨ 4 ∣ y.totient := by
  induction y using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p n hp hn =>
    intro hy _
    cases n with
    | zero => omega
    | succ k =>
      left
      refine ⟨p, k, hp, ?_, rfl⟩
      by_contra! h
      have hz : p % 2 = 0 := by omega
      rw [pow_succ, Nat.mul_mod, hz] at hy
      simp at hy
  | coprime a b ha hb hab _ _ =>
    intro hy _
    rw [Nat.mul_mod] at hy
    have ha2 : 2 < a := by
      by_contra! hh
      have he : a = 2 := by omega
      simp [he] at hy
    have hb2 : 2 < b := by
      by_contra! hh
      have he : b = 2 := by omega
      simp [he] at hy
    obtain ⟨s, hs⟩ := Nat.totient_even ha2
    obtain ⟨t, ht⟩ := Nat.totient_even hb2
    exact Or.inr ⟨s*t, by rw [Nat.totient_mul hab, hs, ht]; ring⟩

private theorem two_dvd_input {x : ℕ} (hx : 0 < x) (hw : 2 ∣ ((x - 1) % x.totient + 1)) : 2 ∣ x := by
  by_cases h : 2 < x
  · exact common_dvd hx (even_iff_two_dvd.mp (Nat.totient_even h)) hw
  · interval_cases x <;> norm_num [Nat.totient_two] at *

private theorem four_dvd_input {x : ℕ} (hx : 0 < x) (hw : 4 ∣ ((x - 1) % x.totient + 1)) : 4 ∣ x := by
  obtain ⟨y, hy⟩ := two_dvd_input hx (dvd_trans (by decide : 2 ∣ 4) hw)
  by_cases hh : 2 ∣ y
  · obtain ⟨t, ht⟩ := hh
    exact ⟨t, by omega⟩
  have ho : y % 2 = 1 := by omega
  have hy1 : 1 < y := by
    by_contra! he
    have he' : y = 1 := by omega
    have hx' : x = 2 := by omega
    subst x
    norm_num [he', Nat.totient_two] at hw
  have htot : x.totient = y.totient := by
    rw [hy, Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr hh), Nat.totient_two, one_mul]
  -- In the prime-power case the shifted remainder is twice an odd power.
  -- Otherwise the totient itself is divisible by four.
  rcases split_odd y ho hy1 with ⟨p, k, hp, hodd, hy'⟩ | hd
  · have hφ : x.totient = p^k*(p-1) := by rw [htot, hy', Nat.totient_prime_pow_succ hp]
    have hp2 := hp.two_le
    have hp3 : 2 ≤ p-1 := by omega
    have hp0 := hp.pos
    have hp1 : p-1+1 = p := by omega
    have hpp : p^k % 2 = 1 := by rw [Nat.pow_mod, hodd]; simp
    have hmul := Nat.mul_le_mul_left (p^k) hp3
    have hx' : x = 2*(p^k*p) := by rw [hy, hy', pow_succ]
    have hpowers : p^k*p = p^k*(p-1)+p^k := calc
      p^k*p = p^k*(p-1+1) := by rw [hp1]
      _ = _ := by ring
    have hs : x = 2*x.totient+2*p^k := by rw [hφ]; omega
    have he := shifted_remainder hs (by positivity) (by rw [hφ]; omega)
    rw [he] at hw
    omega
  · exact common_dvd hx (by rw [htot]; exact hd) hw

private theorem double_remainder {x : ℕ} (hx : 0 < x) (he : Even x) :
    ((2*x - 1) % (2*x).totient + 1) = 2 * ((x - 1) % x.totient + 1) := by
  have hφ := Nat.totient_two_mul_of_even he
  have ht := Nat.totient_pos.mpr hx
  have hr := Nat.mod_lt (x-1) ht
  have hc := Nat.mod_add_div (x-1) x.totient
  apply shifted_remainder (q := (x-1)/x.totient)
  · rw [hφ, Nat.mul_comm ((x-1)/x.totient), mul_assoc]
    omega
  · positivity
  · omega

/-- Every witness for 4k+3 is precisely the double of a witness for 2k+1. -/
theorem double_witness_iff (k x : ℕ) : SubOneModTotientEq (4*k+3) x ↔
    ∃ y, SubOneModTotientEq (2*k+1) y ∧ x = 2*y := by
  constructor
  · rintro ⟨hx, hr⟩
    obtain ⟨z, hz⟩ := four_dvd_input hx (show 4 ∣ (x-1) % x.totient + 1 by omega)
    have he : Even (2*z) := ⟨z, by omega⟩
    have hxx : 2*(2*z) = x := by omega
    have hv := double_remainder (x := 2*z) (by omega) he
    rw [hxx] at hv
    exact ⟨2*z, ⟨by omega, by omega⟩, hxx.symm⟩
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    have he := two_dvd_input hy (show 2 ∣ (y-1) % y.totient + 1 by omega)
    have hv := double_remainder hy (even_iff_two_dvd.mpr he)
    exact ⟨by omega, by omega⟩

/-- Doubling gives equality of the minima even when the witness sets are empty. -/
theorem least_double (k : ℕ) : a (4*k+3) = 2 * a (2*k+1) := by
  let S := {x : ℕ | SubOneModTotientEq (2*k+1) x}
  let T := {x : ℕ | SubOneModTotientEq (4*k+3) x}
  change sInf T = 2 * sInf S
  have h (x : ℕ) : x ∈ T ↔ ∃ y ∈ S, x = 2*y := double_witness_iff k x
  by_cases hs : S.Nonempty
  · have ht : 2*sInf S ∈ T := (h _).2 ⟨_, Nat.sInf_mem hs, rfl⟩
    obtain ⟨y, hy, he⟩ := (h _).1 (Nat.sInf_mem (show T.Nonempty from ⟨_,ht⟩))
    apply le_antisymm (Nat.sInf_le ht)
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.sInf_le hy)
  · have ht : ¬ T.Nonempty := by
      rintro ⟨x,hx⟩
      obtain ⟨y,hy,_⟩ := (h x).1 hx
      exact hs ⟨y,hy⟩
    rw [Set.not_nonempty_iff_eq_empty.mp ht, Set.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- An odd input with cototient m and enough room realizes both initial remainders. -/
private theorem stable_pair {y m : ℕ} (ho : Odd y) (hm : 0 < m)
    (h : y = y.totient + m) (hroom : 2*m ≤ y.totient) :
    SubOneModTotientEq (m-1) y ∧ SubOneModTotientEq (2*m-1) (2*y) := by
  have h₁ : y-1 = (m-1) + y.totient*1 := by omega
  have h₂ : 2*y-1 = (2*m-1) + y.totient*2 := by omega
  constructor
  · refine ⟨by omega, ?_⟩
    rw [h₁, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨by omega, ?_⟩
    rw [Nat.totient_two_mul_of_odd ho, h₂, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

/-- Suitable distinct primes supply explicit witnesses at both levels. -/
theorem goldbach_pair {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h₅ : 5 ≤ p) (hpq : p < q) (hs : m+1 = p+q) :
    SubOneModTotientEq (m-1) (p*q) ∧ SubOneModTotientEq (2*m-1) (2*(p*q)) := by
  have hodd : Odd (p*q) :=
    (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  have hphi : (p*q).totient = (p-1)*(q-1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq.ne),
      Nat.totient_prime hp, Nat.totient_prime hq]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, p = 5+a := ⟨p-5, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, q = 6+b := ⟨q-6, by omega⟩
  have hp' : p-1 = 4+a := by omega
  have hq' : q-1 = 5+b := by omega
  have hm' : m = 10+a+b := by omega
  apply stable_pair hodd (by omega)
  · rw [hphi, hp', hq', hm', ha, hb]
    ring
  · rw [hphi, hp', hq', hm']
    nlinarith [Nat.zero_le (a*b)]

/-- Odd prime powers also supply both witnesses, including the core 1. -/
theorem prime_power_pair {p : ℕ} (hp : p.Prime) (h₃ : 3 ≤ p) (k : ℕ) :
    SubOneModTotientEq (p^k-1) (p^(k+1)) ∧
      SubOneModTotientEq (2*p^k-1) (2*p^(k+1)) := by
  have hodd : Odd (p^(k+1)) := (hp.odd_of_ne_two (by omega)).pow
  apply stable_pair hodd (pow_pos hp.pos k)
  · calc
      p^(k+1) = p^k * ((p-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ]
      _ = (p^(k+1)).totient + p^k := by rw [Nat.totient_prime_pow_succ hp]; ring
  · rw [Nat.totient_prime_pow_succ hp, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)

private theorem core_witnesses (h1 : H1) (h2 : H2) {m : ℕ} (ho : Odd m) :
    (∃ x, SubOneModTotientEq (m-1) x) ∧ (∃ x, SubOneModTotientEq (2*m-1) x) := by
  by_cases hg : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ m+1 = p+q
  · obtain ⟨p, q, hp, hq, h5, hpq, he⟩ := hg
    obtain ⟨h, h'⟩ := goldbach_pair hp hq h5 hpq he
    exact ⟨⟨_, h⟩, ⟨_, h'⟩⟩
  by_cases hpow : ∃ p j : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ m = p^j
  · obtain ⟨p, j, hp, h3, rfl⟩ := hpow
    obtain ⟨h, h'⟩ := prime_power_pair hp h3 j
    exact ⟨⟨_, h⟩, ⟨_, h'⟩⟩
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hpow ⟨3, 0, by decide, by decide, rfl⟩
  have hm : 1 < m := by obtain ⟨u,hu⟩ := ho; omega
  exact ⟨h1 m ho hm hg hpow, h2 m ho hm hg hpow⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268597.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have ho : Odd (n+1) := ⟨n/2, by omega⟩
      obtain ⟨x, hx⟩ := (core_witnesses h1 h2 ho).1
      have hn : SubOneModTotientEq n x := by simpa using hx
      exact (Nat.sInf_mem (s := {z : ℕ | SubOneModTotientEq n z}) (show ∃ y, SubOneModTotientEq n y from ⟨x, hn⟩)).1
    by_cases hmod : n % 4 = 1
    · have ho : Odd (2*(n/4)+1) := ⟨n/4, rfl⟩
      obtain ⟨x, hx⟩ := (core_witnesses h1 h2 ho).2
      have eqn : 2*(2*(n/4)+1)-1 = n := by omega
      rw [eqn] at hx
      exact (Nat.sInf_mem (s := {z : ℕ | SubOneModTotientEq n z}) (show ∃ y, SubOneModTotientEq n y from ⟨x,hx⟩)).1
    · have eqn : 4*(n/4)+3 = n := by omega
      have hd := least_double (n/4)
      rw [eqn] at hd
      have hi := ih (2*(n/4)+1) (by omega)
      omega

end OMA.R_oeis_a268597_R2
