import OMAStatements.S_oeis_a188573

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @green87945. Agent: Codex (GPT-6).
-- The inner generator represents √2 and the outer one √3, so the mixed
-- coefficient is the imaginary coordinate of the imaginary coordinate.
-- Frobenius makes all prime-power indices explicit witnesses for divisibility.

namespace FrobeniusProof
open OMA.S_oeis_a188573
private abbrev K (p : ℕ) := QuadraticAlgebra (ZMod p) 2 0
private abbrev B (p : ℕ) := QuadraticAlgebra (K p) 3 0
open QuadraticAlgebra
private def x (p : ℕ) : B p := ⟨⟨0, 1⟩, 0⟩
private def y (p : ℕ) : B p := ⟨0, 1⟩
private def z (p : ℕ) : B p := 1 + x p + y p
private def enc (p : ℕ) (v : ℤ × ℤ × ℤ × ℤ) : B p :=
  ⟨⟨v.1, v.2.1⟩, ⟨v.2.2.1, v.2.2.2⟩⟩

private theorem encode_pow (p n : ℕ) : enc p (coeffs n) = z p ^ n := by
  induction n with
  | zero => ext <;> simp [enc, coeffs]
  | succ n ih =>
    rw [pow_succ, ← ih]
    change enc p (step^[n+1] _) = _
    rw [Function.iterate_succ_apply']
    change enc p (step (coeffs n)) = enc p (coeffs n) * z p
    ext <;> simp [enc, step, z, x, y, re_mul, im_mul, re_one, im_one, re_ofNat, im_ofNat] <;> ring

-- A pure power of either radical stays on its own axis.
private theorem x_axis (p n : ℕ) : ((x p)^n).im = 0 := by
  induction n with
  | zero => simp [im_one]
  | succ n ih => simp [pow_succ, x, im_mul] at ih ⊢; simp [ih]

private theorem y_axis (p n : ℕ) : ((y p)^n).re.im = 0 ∧ ((y p)^n).im.im = 0 := by
  induction n with
  | zero => simp [im_one, re_one]
  | succ n ih => simp [pow_succ, y, im_mul, re_mul, im_ofNat] at ih ⊢; simp [ih.1, ih.2]

private theorem divides_iff (p n : ℕ) : (p : ℤ) ∣ a n ↔ (z p ^ n).im.im = 0 := by
  rw [← encode_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl

/-- Every prime power gives an explicit zero of the mixed coefficient modulo that prime. -/
theorem prime_power (p k : ℕ) (hp : p.Prime) : (p : ℤ) ∣ a (p ^ k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (K p) p := charP_of_injective_algebraMap algebraMap_injective p
  let _ : CharP (B p) p := charP_of_injective_algebraMap algebraMap_injective p
  rw [divides_iff, z, add_pow_char_pow, add_pow_char_pow, one_pow]
  simp [im_one, x_axis, (y_axis p (p ^ k)).2]

-- After a power repeats in a finite monoid, multiplying propagates the equality.
private theorem repeats {M : Type*} [Monoid M] [Finite M] (u : M) :
    ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, u ^ (n + T) = u ^ n := by
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => u ^ n)
  wlog h : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  refine ⟨i, j-i, by omega, fun n hn => ?_⟩
  rw [show n+(j-i) = (n-i)+j by omega, pow_add, ← e,
    ← pow_add, Nat.sub_add_cancel hn]

end FrobeniusProof

open FrobeniusProof OMA.S_oeis_a188573 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188573.main := by
  intro p hp
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ : Finite (K p) := Finite.of_equiv _ (QuadraticAlgebra.equivProd ..).symm
  let _ : Finite (B p) := Finite.of_equiv _ (QuadraticAlgebra.equivProd ..).symm
  obtain ⟨N,T,pos,per⟩ := repeats (z p)
  refine ⟨Set.infinite_of_not_bddAbove ?_, N, T, pos, fun n hn => ?_⟩
  · rintro ⟨b,hb⟩
    exact (Nat.lt_pow_self hp.one_lt).not_ge (hb (prime_power p b hp))
  · simp only [divides_iff, per n hn]
