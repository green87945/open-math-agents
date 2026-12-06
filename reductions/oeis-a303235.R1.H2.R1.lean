import OMAReductions.R_oeis_a303235_R1
import Mathlib

namespace OMA.R_oeis_a303235_R1_H2_R1

-- OEIS A303235 (Zhi-Wei Sun): triangular sums via the two-squares criterion.
-- Only simultaneous obstructions for all 28 small shifts remain.
-- The split follows the limit of the numerical check reported on OEIS.

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 400000000 →
    (∀ x y : ℕ, x ≤ y → y ≤ 6 →
      ∃ q ∈ (8*(n-(2^x+2^y))+2).primeFactors,
        q % 4 = 3 ∧ ¬ Even (padicValNat q (8*(n-(2^x+2^y))+2))) →
    ∃ x y : ℕ, x ≤ y ∧ 6 < y ∧ 2^x+2^y ≤ n ∧
      ∀ q ∈ (8*(n-(2^x+2^y))+2).primeFactors,
        q % 4 = 3 → Even (padicValNat q (8*(n-(2^x+2^y))+2))

def H2 : Prop :=
  ∀ n : ℕ, 400000000 < n →
    (∀ x y : ℕ, x ≤ y → y ≤ 6 →
      ∃ q ∈ (8*(n-(2^x+2^y))+2).primeFactors,
        q % 4 = 3 ∧ ¬ Even (padicValNat q (8*(n-(2^x+2^y))+2))) →
    ∃ x y : ℕ, x ≤ y ∧ 6 < y ∧ 2^x+2^y ≤ n ∧
      ∀ q ∈ (8*(n-(2^x+2^y))+2).primeFactors,
        q % 4 = 3 → Even (padicValNat q (8*(n-(2^x+2^y))+2))

lemma twiceTri (a : ℕ) : 2 * (a * (a + 1) / 2) = a * (a + 1) := by
  have : 2 ∣ a * (a + 1) := by
    rcases (show 2 ∣ a ∨ 2 ∣ a + 1 by omega) with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  omega

lemma sqmod (u : ℕ) : u^2 % 4 = u % 2 := by
  rw [Nat.pow_mod]
  have h : u % 4 < 4 := by omega
  interval_cases e : u % 4 <;> norm_num <;> omega

lemma criterion (m : ℕ) :
    (∃ a b : ℕ, m = a * (a+1)/2 + b * (b+1)/2) ↔
    ∀ q ∈ (8*m+2).primeFactors, q % 4 = 3 → Even (padicValNat q (8*m+2)) := by
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨2*a+1, 2*b+1, ?_⟩
    nlinarith only [h, twiceTri a, twiceTri b]
  · rintro ⟨u,v,h⟩
    have hu := sqmod u
    have hv := sqmod v
    obtain ⟨a, rfl⟩ : ∃ a, u = 2*a+1 := ⟨u/2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, v = 2*b+1 := ⟨v/2, by omega⟩
    exact ⟨a,b, by nlinarith only [h, twiceTri a, twiceTri b]⟩

theorem main : H1 → H2 → OMA.R_oeis_a303235_R1.H2 := by
  classical
  intro h1 h2 n hn _
  have make (x y : ℕ) (hle : x ≤ y) (hs : 2^x+2^y ≤ n)
      (hc : ∀ q ∈ (8*(n-(2^x+2^y))+2).primeFactors,
        q % 4 = 3 → Even (padicValNat q (8*(n-(2^x+2^y))+2))) :
      ∃ x y a b : ℕ, x ≤ y ∧ n = 2^x + 2^y + a*(a+1)/2 + b*(b+1)/2 := by
    obtain ⟨a,b,hab⟩ := (criterion _).mpr hc
    exact ⟨x,y,a,b,hle,by omega⟩
  by_cases h : ∀ x y : ℕ, x ≤ y → y ≤ 6 →
      ∃ q ∈ (8*(n-(2^x+2^y))+2).primeFactors,
        q % 4 = 3 ∧ ¬ Even (padicValNat q (8*(n-(2^x+2^y))+2))
  · by_cases hb : n ≤ 400000000
    · obtain ⟨x,y,hxy,_,hs,hc⟩ := h1 n hn hb h
      exact make x y hxy hs hc
    · obtain ⟨x,y,hxy,_,hs,hc⟩ := h2 n (by omega) h
      exact make x y hxy hs hc
  · push_neg at h
    obtain ⟨x,y,hxy,hy,hc⟩ := h
    have bound (z : ℕ) (hz : z ≤ 6) : 2^z ≤ 64 := by
      interval_cases z <;> norm_num
    have hx' := bound x (hxy.trans hy)
    have hy' := bound y hy
    exact make x y hxy (by omega) hc

end OMA.R_oeis_a303235_R1_H2_R1
