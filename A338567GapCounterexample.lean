/-
Copyright (c) 2026 green87945. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! A counterexample to the bounded prime-gap hypothesis in reduction R1 of
OEIS A338567 (upstream PR #112686). The nextPrime and H1 definitions below
are transcribed from the upstream statement and reduction for standalone use.
The original nine-term conjecture is consistent with the witness. -/
namespace OMA.S_oeis_a338567
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q | p < q ∧ q.Prime}
end OMA.S_oeis_a338567

namespace OMA.R_oeis_a338567_R1
open OMA.S_oeis_a338567
def H1 : Prop :=
  ∀ p : ℕ, 199 < p → p ≤ 18361375334787046697 → p.Prime →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p
end OMA.R_oeis_a338567_R1

namespace A338567Counterexample
open OMA.S_oeis_a338567 OMA.R_oeis_a338567_R1

private theorem nextPrime_of_gap {p q : ℕ} (hpq : p < q) (hq : q.Prime)
    (hgap : ∀ k, p < k → k < q → ¬ Nat.Prime k) : nextPrime p = q := by
  unfold nextPrime
  apply le_antisymm
  · exact Nat.sInf_le ⟨hpq, hq⟩
  · apply le_csInf (s := {k : ℕ | p < k ∧ k.Prime}) ⟨q, hpq, hq⟩
    intro k hk
    by_contra! h
    exact hgap k hk.1 h hk.2

private theorem first_prime : nextPrime 1327 = 1361 := by
  apply nextPrime_of_gap (by decide) (by norm_num)
  intro k hlo hhi
  interval_cases k <;> norm_num

private theorem second_prime : nextPrime 1361 = 1367 := by
  apply nextPrime_of_gap (by decide) (by norm_num)
  intro k hlo hhi
  interval_cases k <;> norm_num

theorem disproof : ¬ H1 := by
  intro h
  have claim := h 1327 (by decide) (by decide) (by norm_num)
  rw [first_prime, second_prime] at claim
  norm_num at claim

theorem actual_remainder :
    (nextPrime 1327 * nextPrime (nextPrime 1327)) % 1327 = 3 * 11 := by
  rw [first_prime, second_prime]

/-- If the gap product crosses p once in this residue class, the remainder is
9 modulo 12. In particular it is divisible by 3 and exceeds 3. -/
theorem one_wrap {p a b : ℕ} (hp : p % 12 = 7)
    (hlo : p ≤ (6*a+4)*(6*b+4)) (hhi : (6*a+4)*(6*b+4) < 2*p) :
    let s := ((p+(6*a+4))*(p+(6*b+4))) % p
    s % 12 = 9 ∧ ¬ s.Prime := by
  let u := 6*a+4
  let v := 6*b+4
  change p ≤ u*v at hlo
  change u*v < 2*p at hhi
  change (((p+u)*(p+v)) % p) % 12 = 9 ∧ ¬ Nat.Prime (((p+u)*(p+v)) % p)
  have hexp : (p+u)*(p+v) = (u*v-p) + p*(p+u+v+1) := by
    calc
      _ = u*v + p*(p+u+v) := by ring
      _ = (u*v-p+p) + p*(p+u+v) := by rw [Nat.sub_add_cancel hlo]
      _ = _ := by ring
  have hrem : ((p+u)*(p+v)) % p = u*v-p := by
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hrem]
  have hprod : u*v = 12*(3*a*b+2*a+2*b+1)+4 := by dsimp [u,v]; ring
  have hm : (u*v-p) % 12 = 9 := by omega
  refine ⟨hm, fun hprime => ?_⟩
  have hd : 3 ∣ u*v-p := Nat.dvd_of_mod_eq_zero (by omega)
  have hh := hprime.eq_one_or_self_of_dvd 3 hd
  omega

end A338567Counterexample
