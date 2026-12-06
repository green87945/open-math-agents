import OMAReductions.R_oeis_a214891_R1
import Mathlib

-- Reduction oeis-a214891.R1.H2.R1 of oeis-a214891.R1.H2
-- Credit: @green87945
namespace OMA.R_oeis_a214891_R1_H2_R1

-- The fourth-power-free core of the even case.
def H1 : Prop := ∀ n : ℕ, 0 < n → n % 2 = 0 →
    (¬ ∃ p : ℕ, p.Prime ∧ p ^ 4 ∣ n) → n ≠ 44 → n ≠ 184 → n ≠ 4024 →
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

-- A single prime factor suffices to lift each exceptional base.
def H2 : Prop := ∀ e p : ℕ, (e = 44 ∨ e = 184 ∨ e = 4024) → p.Prime → 100 < p →
    ∃ a b c d : ℕ, e * p ^ 4 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

lemma scale (m t : ℕ) (h : ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4) :
    ∃ a b c d : ℕ, m * t ^ 4 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  obtain ⟨a, b, c, d, h⟩ := h
  refine ⟨a * t ^ 2, b * t ^ 2, c * t, d * t, ?_⟩
  rw [h]
  ring

set_option maxHeartbeats 2000000 in
lemma prime_cases (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hle : p ≤ 100) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨
    p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨
    p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨
    p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 := by
  have sieve (q : ℕ) (hq : 1 < q) : p % q ≠ 0 ∨ p = q := by
    by_cases hd : p % q = 0
    · have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd)
      omega
    · exact Or.inl hd
  have hodd : p % 2 ≠ 0 := (sieve 2 (by decide)).resolve_right h2
  have cert : ∀ i : Fin 101, 1 < i.val → i.val % 2 ≠ 0 →
      (i.val % 3 ≠ 0 ∨ i.val = 3) → (i.val % 5 ≠ 0 ∨ i.val = 5) →
      (i.val % 7 ≠ 0 ∨ i.val = 7) →
      i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨
      i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 ∨
      i.val = 43 ∨ i.val = 47 ∨ i.val = 53 ∨ i.val = 59 ∨ i.val = 61 ∨ i.val = 67 ∨
      i.val = 71 ∨ i.val = 73 ∨ i.val = 79 ∨ i.val = 83 ∨ i.val = 89 ∨ i.val = 97 := by decide +kernel
  exact cert ⟨p, by omega⟩ hp.one_lt hodd (sieve 3 (by decide))
    (sieve 5 (by decide)) (sieve 7 (by decide))

lemma base44 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hle : p ≤ 100) :
    ∃ a b c d : ℕ, 44 * p ^ 4 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  rcases prime_cases p hp h2 hle with
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨9, 59, 1, 1, by decide⟩ -- 3
  · exact ⟨93, 137, 3, 1, by decide⟩ -- 5
  · exact ⟨51, 321, 1, 1, by decide⟩ -- 7
  · exact ⟨51, 801, 1, 1, by decide⟩ -- 11
  · exact ⟨331, 1071, 3, 1, by decide⟩ -- 13
  · exact ⟨599, 1821, 3, 1, by decide⟩ -- 17
  · exact ⟨131, 2391, 3, 1, by decide⟩ -- 19
  · exact ⟨1097, 3333, 5, 3, by decide⟩ -- 23
  · exact ⟨2431, 5021, 3, 3, by decide⟩ -- 29
  · exact ⟨2673, 5787, 5, 1, by decide⟩ -- 31
  · exact ⟨601, 9061, 3, 3, by decide⟩ -- 37
  · exact ⟨961, 11109, 3, 1, by decide⟩ -- 41
  · exact ⟨2291, 12049, 3, 3, by decide⟩ -- 43
  · exact ⟨8481, 11949, 1, 1, by decide⟩ -- 47
  · exact ⟨8457, 16603, 5, 3, by decide⟩ -- 53
  · exact ⟨9421, 21081, 3, 1, by decide⟩ -- 59
  · exact ⟨16111, 18699, 3, 1, by decide⟩ -- 61
  · exact ⟨18479, 23349, 3, 1, by decide⟩ -- 67
  · exact ⟨8419, 32361, 3, 1, by decide⟩ -- 71
  · exact ⟨20651, 28689, 3, 1, by decide⟩ -- 73
  · exact ⟨6409, 40899, 3, 1, by decide⟩ -- 79
  · exact ⟨13969, 43509, 3, 1, by decide⟩ -- 83
  · exact ⟨319, 52541, 3, 3, by decide⟩ -- 89
  · exact ⟨2809, 62349, 3, 1, by decide⟩ -- 97

lemma base184 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hle : p ≤ 100) :
    ∃ a b c d : ℕ, 184 * p ^ 4 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  rcases prime_cases p hp h2 hle with
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 122, 2, 0, by decide⟩ -- 3
  · exact ⟨78, 330, 2, 0, by decide⟩ -- 5
  · exact ⟨254, 614, 4, 2, by decide⟩ -- 7
  · exact ⟨154, 1634, 4, 2, by decide⟩ -- 11
  · exact ⟨514, 2234, 4, 2, by decide⟩ -- 13
  · exact ⟨854, 3826, 4, 2, by decide⟩ -- 17
  · exact ⟨166, 4894, 4, 2, by decide⟩ -- 19
  · exact ⟨3402, 6318, 2, 0, by decide⟩ -- 23
  · exact ⟨706, 11386, 4, 2, by decide⟩ -- 29
  · exact ⟨206, 13034, 4, 2, by decide⟩ -- 31
  · exact ⟨386, 18566, 4, 2, by decide⟩ -- 37
  · exact ⟨594, 22794, 12, 2, by decide⟩ -- 41
  · exact ⟨4998, 24578, 6, 0, by decide⟩ -- 43
  · exact ⟨5654, 29426, 8, 2, by decide⟩ -- 47
  · exact ⟨11934, 36186, 6, 4, by decide⟩ -- 53
  · exact ⟨26774, 38894, 8, 2, by decide⟩ -- 59
  · exact ⟨12214, 48974, 4, 2, by decide⟩ -- 61
  · exact ⟨27162, 54498, 2, 0, by decide⟩ -- 67
  · exact ⟨13358, 67062, 6, 0, by decide⟩ -- 71
  · exact ⟨47494, 54494, 4, 2, by decide⟩ -- 73
  · exact ⟨58782, 60922, 6, 0, by decide⟩ -- 79
  · exact ⟨60866, 70906, 4, 2, by decide⟩ -- 83
  · exact ⟨17578, 105998, 10, 4, by decide⟩ -- 89
  · exact ⟨4842, 127538, 6, 0, by decide⟩ -- 97

lemma base4024 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hle : p ≤ 100) :
    ∃ a b c d : ℕ, 4024 * p ^ 4 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  rcases prime_cases p hp h2 hle with
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨166, 546, 4, 2, by decide⟩ -- 3
  · exact ⟨798, 1370, 6, 0, by decide⟩ -- 5
  · exact ⟨198, 3102, 2, 0, by decide⟩ -- 7
  · exact ⟨2566, 7234, 4, 2, by decide⟩ -- 11
  · exact ⟨1118, 10662, 6, 0, by decide⟩ -- 13
  · exact ⟨1466, 18274, 4, 2, by decide⟩ -- 17
  · exact ⟨2474, 22766, 4, 2, by decide⟩ -- 19
  · exact ⟨12766, 31034, 4, 2, by decide⟩ -- 23
  · exact ⟨29062, 44738, 10, 4, by decide⟩ -- 29
  · exact ⟨1354, 60946, 4, 2, by decide⟩ -- 31
  · exact ⟨5898, 86642, 6, 0, by decide⟩ -- 37
  · exact ⟨70638, 79882, 6, 0, by decide⟩ -- 41
  · exact ⟨5062, 117182, 10, 4, by decide⟩ -- 43
  · exact ⟨18314, 138926, 4, 2, by decide⟩ -- 47
  · exact ⟨39154, 173834, 4, 2, by decide⟩ -- 53
  · exact ⟨109942, 191502, 6, 0, by decide⟩ -- 59
  · exact ⟨122894, 201526, 4, 2, by decide⟩ -- 61
  · exact ⟨86994, 271146, 6, 4, by decide⟩ -- 67
  · exact ⟨6082, 319718, 10, 8, by decide⟩ -- 71
  · exact ⟨175962, 288638, 6, 0, by decide⟩ -- 73
  · exact ⟨82126, 387286, 4, 2, by decide⟩ -- 79
  · exact ⟨75102, 430502, 6, 0, by decide⟩ -- 83
  · exact ⟨220050, 451722, 10, 0, by decide⟩ -- 89
  · exact ⟨17682, 596598, 2, 0, by decide⟩ -- 97

-- Each certified example gives infinitely many representations by scaling.
lemma small_factor (e p t : ℕ) (he : e = 44 ∨ e = 184 ∨ e = 4024)
    (hp : p.Prime) (h2 : p ≠ 2) (hle : p ≤ 100) (hd : p ∣ t) :
    ∃ a b c d : ℕ, e * t ^ 4 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  obtain ⟨u, rfl⟩ := hd
  rw [mul_pow, ← mul_assoc]
  apply scale
  rcases he with rfl | rfl | rfl
  · exact base44 p hp h2 hle
  · exact base184 p hp h2 hle
  · exact base4024 p hp h2 hle

-- Remove one prime fourth power. The quotient stays even and is smaller.
-- If the quotient is exceptional, lift it directly instead of recursing.
theorem main : H1 → H2 → OMA.R_oeis_a214891_R1.H2 := by
  intro core liftBase n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro even hn he
    by_cases hd : ∃ p : ℕ, p.Prime ∧ p ^ 4 ∣ n
    · obtain ⟨p, hp, m, hm⟩ := hd
      have eqn : n = m * p ^ 4 := hm.trans (mul_comm _ _)
      have h2 : p ≠ 2 := by
        rintro rfl
        norm_num at hm
        omega
      have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
      have me : m % 2 = 0 := by
        rw [eqn, Nat.mul_mod, Nat.pow_mod, ho] at even
        simpa using even
      have m16 : m % 16 ≠ 0 := by
        intro h
        rw [eqn, Nat.mul_mod, h] at hn
        simp at hn
      have lt : m < n := by
        rw [eqn]
        exact lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ hp.one_lt (by decide))
      rw [eqn]
      by_cases ex : m = 44 ∨ m = 184 ∨ m = 4024
      · by_cases small : p ≤ 100
        · exact small_factor m p p ex hp h2 small (dvd_refl p)
        · exact liftBase m p ex hp (by omega)
      · have excl : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact scale m p (ih m lt me m16 excl)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      exact core n (by omega) even hd (by omega) (by omega) (by omega)

end OMA.R_oeis_a214891_R1_H2_R1
