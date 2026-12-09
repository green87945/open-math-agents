import OMAReductions.R_oeis_a348058_R1

namespace OMA.R_oeis_a348058_R1_H3_R3

open Finset

/-!
For the even squarefree numbers 6pr with distinct primes p,r > 6, classify
the admissible offsets below the witness. In the first branch the equation
is equivalent to (p-6)(r-6)=m+36. The second branch accounts for the total
reaching twice the witness, and is not needed for offset 19.

This complements the two-odd-prime families in PR #196639 and the lifts of
existing primes in PR #220844. It uses the merged R1 reduction as its target.
-/


/-- Offsets divisible by three are not reached by the four-prime recipe. -/
def H1 : Prop := ∀ m : ℕ, m % 2 = 1 → m % 3 = 0 → (∃ k : ℕ, m < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + m)

/-- Other odd offsets not reached by the four-prime recipe. -/
def H2 : Prop := ∀ m : ℕ, m % 2 = 1 → m % 3 ≠ 0 → ¬ (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ 6 < p ∧ 6 < r ∧
      (m + 6*p + 6*r = p*r ∨ (m + 6*p + 6*r = 7*p*r ∧ m < 6*p*r))) → (∃ k : ℕ, m < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + m)

theorem sum_formula (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) (hpu : 6 < p) (hrv : 6 < r) :
    (∑ q ∈ (6*p*r).primeFactors, (6*p*r) / q) = 5*p*r + 6*r + 6*p := by
  let k := 2 * 3 * p * r
  have hp_f : p.primeFactors = {p} := hp.primeFactors
  have hr_f : r.primeFactors = {r} := hr.primeFactors
  have hk_f : k.primeFactors = {2, 3, p, r} := by
    dsimp [k]
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by decide) (by positivity), hp_f, hr_f]
    have h6 : (2 * 3 : ℕ).primeFactors = {2,3} := by
      have htwo : (2 : ℕ).primeFactors = {2} := Nat.prime_two.primeFactors
      have hthree : (3 : ℕ).primeFactors = {3} := Nat.prime_three.primeFactors
      rw [Nat.primeFactors_mul (by decide) (by decide), htwo, hthree]
      simp
    rw [h6]
    ext i
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have h2div : k / 2 = 3*p*r := by
    dsimp [k]
    rw [show 2*3*p*r = 2*(3*p*r) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have h3div : k / 3 = 2*p*r := by
    dsimp [k]
    rw [show 2*3*p*r = 3*(2*p*r) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hpdiv : k / p = 6*r := by
    dsimp [k]
    rw [show 2*3*p*r = p*(6*r) by ring, Nat.mul_div_cancel_left _ (by omega)]
  have hrdiv : k / r = 6*p := by
    dsimp [k]
    rw [show 2*3*p*r = r*(6*p) by ring, Nat.mul_div_cancel_left _ (by omega)]
  have hsum : (∑ q ∈ k.primeFactors, k / q) = 5*p*r + 6*r + 6*p := by
    rw [hk_f, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
      h2div, h3div, hpdiv, hrdiv]
    · ring
    · simpa using hne
    · simp; omega
    · simp; omega
  exact hsum

theorem four_prime_iff (m p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) (hpu : 6 < p) (hrv : 6 < r) :
    (m < 6*p*r ∧ 6*p*r ∣ (∑ q ∈ (6*p*r).primeFactors, (6*p*r) / q) + m) ↔
      (m + 6*p + 6*r = p*r ∨ (m + 6*p + 6*r = 7*p*r ∧ m < 6*p*r)) := by
  rw [sum_formula p r hp hr hne hpu hrv]
  have hpos : 0 < p*r := by positivity
  constructor
  · rintro ⟨hm, c, hc⟩
    have hsum : 5*p*r + 6*r + 6*p < 12*p*r := by
      have hp' : 6*p ≤ p*r := by nlinarith only [Nat.mul_le_mul_left p (show 6 ≤ r by omega)]
      have hr' : 6*r ≤ p*r := by nlinarith only [Nat.mul_le_mul_right r (show 6 ≤ p by omega)]
      nlinarith only [hp',hr',hpos]
    have hcpos : c ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hc
      nlinarith only [hc,hpos]
    have hcle : c < 3 := by
      by_contra hn
      have hu := Nat.mul_le_mul_left (6*p*r) (show 3 ≤ c by omega)
      nlinarith only [hu,hc,hsum,hm]
    interval_cases c
    · omega
    · exact Or.inl (by nlinarith only [hc])
    · exact Or.inr ⟨by nlinarith only [hc],hm⟩
  · rintro (h|⟨h,hm⟩)
    · refine ⟨?_,1,?_⟩ <;> nlinarith only [h,hpos, show 0 ≤ 6*p by omega, show 0 ≤ 6*r by omega]
    · exact ⟨hm,2,by nlinarith only [h]⟩

theorem factor_recipe_covers (m : ℕ) (h : (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ 6 < p ∧ 6 < r ∧
      (m + 6*p + 6*r = p*r ∨ (m + 6*p + 6*r = 7*p*r ∧ m < 6*p*r)))) : (∃ k : ℕ, m < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + m) := by
  obtain ⟨p,r,hp,hr,hn,hp6,hr6,h⟩ := h
  obtain ⟨hl,hd⟩ := (four_prime_iff m p r hp hr hn hp6 hr6).mpr h
  exact ⟨6*p*r,hl,⟨3*p*r,by ring⟩,hd⟩

theorem offset_nineteen : (∃ k : ℕ, 19 < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + 19) := by
  apply factor_recipe_covers
  exact ⟨11,17,by decide,by decide,by decide,by decide,by decide,Or.inl (by decide)⟩

theorem main : H1 → H2 → OMA.R_oeis_a348058_R1.H3 := by
  intro h1 h2 m hm
  by_cases h : (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ 6 < p ∧ 6 < r ∧
      (m + 6*p + 6*r = p*r ∨ (m + 6*p + 6*r = 7*p*r ∧ m < 6*p*r)))
  · exact factor_recipe_covers m h
  · by_cases h3 : m % 3 = 0
    · exact h1 m hm h3
    · exact h2 m hm h3 h

end OMA.R_oeis_a348058_R1_H3_R3
