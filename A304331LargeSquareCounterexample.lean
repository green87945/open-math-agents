-- SPDX-License-Identifier: Apache-2.0
import OMAReductions.R_oeis_a304331_R1_H2_R1

/-!
# A304331: a counterexample to the proposed large-prime obstruction bound

For each index in the certificate, the entry is either zero or a proposed
prime p >= 7. The checker counts it only after verifying the residue mod 4,
primality, the size bound, and divisibility by p squared. Advancing the
Fibonacci pair one position at a time prevents counting an index twice.
The certificate refutes the named reduction hypothesis.
-/

namespace A304331Counterexample

/-- Check one proposed square divisor of n - a. A zero entry skips that position. -/
def hit (n a p : ℕ) : Bool :=
  decide (7 ≤ p) && decide (a % 4 ≠ n % 4) && decide p.Prime &&
    decide (p*p ≤ n-a) && decide ((n-a) % (p*p) = 0)

/-- Read one prime per Fibonacci index, keeping just two adjacent Fibonacci numbers. -/
def countHits (n a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (if hit n a p then 1 else 0) + countHits n b (a+b) ps

/-- The finite set in the published upper bound, with its two filters combined. -/
def obstructions (n m : ℕ) : Finset ℕ :=
  ((Finset.Icc 2 m).filter fun k => Nat.fib k % 4 ≠ n % 4).filter fun k =>
    ∃ p ∈ Finset.Icc 7 (Nat.sqrt (n - Nat.fib k)), p.Prime ∧ p*p ∣ n - Nat.fib k

private theorem hit_mem {n m k p : ℕ} (hk : 2 ≤ k) (hm : k ≤ m)
    (h : hit n (Nat.fib k) p = true) : k ∈ obstructions n m := by
  simp [hit] at h
  obtain ⟨⟨⟨⟨h7,h4⟩,hp⟩,hs⟩,hd⟩ := h
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hm⟩,h4⟩,
    p, Finset.mem_Icc.mpr ⟨h7, Nat.le_sqrt.mpr hs⟩, hp, Nat.dvd_of_mod_eq_zero hd⟩

private theorem count_le (n m : ℕ) (ps : List ℕ) (k : ℕ)
    (hk : 2 ≤ k) (hm : k + ps.length ≤ m+1) :
    countHits n (Nat.fib k) (Nat.fib (k+1)) ps ≤
    ((obstructions n m).filter fun i => k ≤ i).card := by
  induction ps generalizing k with
  | nil => simp [countHits]
  | cons p ps ih =>
    simp only [List.length_cons] at hm
    have ht := ih (k+1) (by omega) (by omega)
    have sub : ((obstructions n m).filter fun i => k+1 ≤ i) ⊆
        ((obstructions n m).filter fun i => k ≤ i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, by have := (Finset.mem_filter.mp hi).2; omega⟩
    simp only [countHits, ← Nat.fib_add_two]
    split
    next hh =>
      have hmem := hit_mem hk (by omega : k ≤ m) hh
      have hproper := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
        intro he
        have hk' : k ∈ ((obstructions n m).filter fun i => k ≤ i) := Finset.mem_filter.mpr ⟨hmem, le_rfl⟩
        rw [← he] at hk'
        have := (Finset.mem_filter.mp hk').2
        omega⟩)
      change countHits n (Nat.fib (k+1)) (Nat.fib (k+2)) ps ≤ _ at ht
      omega
    next => simpa using le_trans ht (Finset.card_le_card sub)

/-- One prime per index from 2 through 621. A zero means that no witness is claimed. -/
private def labels : List ℕ := [
  0, 0, 7, 0, 0, 0, 0, 19, 41, 0, 23, 0, 0, 11, 2207, 0, 1217, 0, 0, 29, 43, 0, 1103, 0,
  0, 19, 0, 0, 2521, 0, 0, 199, 67, 0, 7, 0, 0, 79, 47, 0, 83, 0, 0, 11, 0, 0, 13, 0,
  0, 139, 7, 0, 107, 0, 0, 0, 0, 0, 23, 0, 0, 19, 127, 0, 307, 0, 0, 0, 281, 0, 47, 0,
  0, 11, 0, 0, 0, 0, 0, 19, 0, 0, 7, 0, 0, 0, 191, 0, 41, 0, 0, 0, 0, 0, 1087, 0,
  0, 19, 7, 0, 0, 0, 0, 11, 0, 0, 23, 0, 0, 17, 0, 0, 0, 0, 0, 19, 0, 0, 1103, 0,
  0, 0, 0, 0, 107, 0, 0, 0, 41, 0, 7, 0, 0, 11, 47, 0, 0, 0, 0, 0, 0, 0, 2207, 0,
  0, 29, 7, 0, 2521, 0, 0, 19, 307, 0, 23, 0, 0, 31, 0, 0, 0, 0, 0, 11, 0, 0, 47, 0,
  0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 167, 0,
  0, 11, 7, 0, 43, 0, 0, 0, 0, 0, 23, 0, 0, 19, 2207, 0, 41, 0, 0, 0, 31, 0, 1103, 0,
  0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 7, 0, 0, 29, 47, 0, 0, 0, 0, 0, 281, 0, 0, 0,
  0, 19, 7, 0, 0, 0, 0, 0, 41, 0, 23, 0, 0, 11, 0, 0, 0, 0, 0, 19, 0, 0, 47, 0,
  0, 0, 0, 0, 107, 0, 0, 29, 0, 0, 7, 0, 0, 19, 211, 0, 0, 0, 0, 11, 43, 0, 139, 0,
  0, 0, 7, 0, 281, 0, 0, 19, 331, 0, 23, 0, 0, 43, 0, 0, 67, 0, 0, 131, 0, 0, 1103, 0,
  0, 11, 0, 0, 0, 0, 0, 37, 0, 0, 7, 0, 0, 331, 47, 0, 41, 0, 0, 19, 0, 0, 2207, 0,
  0, 0, 7, 0, 107, 0, 0, 11, 149, 0, 23, 0, 0, 19, 1087, 0, 0, 0, 0, 29, 1427, 0, 47, 0,
  0, 199, 0, 0, 0, 0, 0, 19, 41, 0, 7, 0, 0, 11, 0, 0, 83, 0, 0, 0, 0, 0, 0, 0,
  0, 19, 7, 0, 2521, 0, 0, 0, 0, 0, 23, 0, 0, 29, 2207, 0, 0, 0, 0, 11, 281, 0, 1103, 0,
  0, 0, 13, 0, 107, 0, 0, 0, 307, 0, 7, 0, 0, 19, 47, 0, 0, 0, 0, 79, 0, 0, 73, 0,
  0, 11, 7, 0, 37, 0, 0, 19, 67, 0, 23, 0, 0, 73, 0, 0, 41, 0, 0, 0, 0, 0, 47, 0,
  0, 19, 89, 0, 43, 0, 0, 11, 0, 0, 7, 0, 0, 13, 0, 0, 0, 0, 0, 19, 0, 0, 1087, 0,
  0, 29, 7, 0, 107, 0, 0, 0, 41, 0, 23, 0, 0, 11, 0, 0, 13, 0, 0, 17, 0, 0, 1103, 0,
  0, 79, 0, 0, 2521, 0, 0, 19, 0, 0, 7, 0, 0, 167, 47, 0, 0, 0, 0, 11, 0, 0, 2207, 0,
  0, 19, 7, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 83, 0, 0, 19, 43, 0, 47, 0,
  0, 11, 0, 0, 107, 0, 0, 199, 131, 0, 7, 0, 0, 19, 0, 0, 41, 0, 0, 89, 281, 0, 127, 0,
  0, 0, 7, 0, 0, 0, 0, 11, 0, 0, 23, 0, 0, 53, 2207, 0, 307, 0, 0, 0, 0, 0, 1103, 0,
  0, 19, 53, 0, 0, 0, 0, 29, 41, 0, 7, 0, 0, 11, 47, 0, 0, 0, 0, 13]

private def n₀ : ℕ := 2726990968397786773074846819304930103572854345601706222635416461913731079058871200417861003150111320751331073202672191474715369037

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem counterexample : ¬ OMA.R_oeis_a304331_R1_H2_R1.H2 := by
  intro H
  have low : Nat.fib 621 ≤ n₀ - 1 := by norm_num [n₀]
  have high : n₀ - 1 < Nat.fib 622 := by norm_num [n₀]
  have hm : Nat.greatestFib (n₀-1) = 621 := by
    have hl := Nat.le_greatestFib.mpr low
    have hu := Nat.greatestFib_lt.mpr high
    omega
  have bound := H n₀ (by decide)
  dsimp only at bound
  rw [hm] at bound
  change (obstructions n₀ 621).card ≤ (if n₀ % 4 = 1 then (621-4)/3 else (621-6)/2) at bound
  have upper : (obstructions n₀ 621).card ≤ 205 := bound
  have hcount : countHits n₀ 1 2 labels = 206 := by decide +kernel
  have hlen : 2 + labels.length ≤ 621+1 := by decide
  have hp := count_le n₀ 621 labels 2 (by decide) hlen
  change countHits n₀ 1 2 labels ≤ _ at hp
  rw [hcount] at hp
  exact (by decide : ¬ 206 ≤ 205) (hp.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans upper))

end A304331Counterexample
