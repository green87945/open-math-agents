import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Credit: green87945
Prime-power sign failures in the multiplicative partition poset (OEIS A369713).
For a prime p, the sign condition holds at every factorization of p^k for
1 <= k <= 21, and has at least one counterexample for every k >= 22.
Run this standalone file with Lean and Mathlib. The transfer and coverage
theorems are kernel proofs. The finite Moebius computations use #eval.
The (7,6) seed is due to jacksundaynature, Left to Solve issue #192761.
This file verifies its transfer to every exponent k >= 103 and checks the finite threshold.

A layout distributes seven tokens of the first kind and six of the second
among thirteen named boxes. Empty boxes are padding. Relabelling each box by
its product gives a multiplicative partition, padded with ones. Merging boxes
means composing both assignments with the same map on box names.
-/
namespace MobiusWeights

theorem blockCode_injective {a b : ℕ} (ha : 0 < a) (hgap : 7 * a < b)
    {i j u v : ℕ} (hi : i ≤ 7) (hu : u ≤ 7) :
    a * i + b * j = a * u + b * v ↔ i = u ∧ j = v := by
  constructor
  · intro he
    have small₁ : a * i < b := lt_of_le_of_lt
      (Nat.mul_le_mul_left a hi) (by simpa [Nat.mul_comm] using hgap)
    have small₂ : a * u < b := lt_of_le_of_lt
      (Nat.mul_le_mul_left a hu) (by simpa [Nat.mul_comm] using hgap)
    have hlow : a*i = a*u := by
      have := congrArg (fun n : ℕ => n % b) he
      simpa [Nat.add_mod, Nat.mod_eq_of_lt small₁, Nat.mod_eq_of_lt small₂] using this
    have hhigh : b*j = b*v := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_left ha hlow, Nat.eq_of_mul_eq_mul_left (by omega) hhigh⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem weights_exist {k : ℕ} (hk : 295 ≤ k) :
    ∃ a b : ℕ, 0 < a ∧ 7*a < b ∧ 7*a + 6*b = k := by
  refine ⟨(k-1)%6+1, (k-7*((k-1)%6+1))/6, ?_, ?_, ?_⟩ <;> omega

def separates (a b : Nat) : Bool :=
  (List.range 8).all fun r => (List.range 7).all fun s =>
    decide (a*r = b*s → r = 0 ∧ s = 0)

def fits (k a : Nat) : Bool :=
  let b := (k-7*a)/6
  decide (0 < a ∧ 0 < b ∧ 7*a+6*b=k) && separates a b

private theorem separated {a b : ℕ} (hs : separates a b = true)
    {r s : ℕ} (hr : r ≤ 7) (ht : s ≤ 6) (he : a*r = b*s) :
    r = 0 ∧ s = 0 := by
  have h := List.all_eq_true.mp hs r (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true (List.all_eq_true.mp h s (List.mem_range.mpr (by omega)))) he

private theorem decode {a b : ℕ} (hb : 0 < b) (hs : separates a b = true)
    {i j u v : ℕ} (hi : i ≤ 7) (hj : j ≤ 6) (hu : u ≤ 7) (hv : v ≤ 6)
    (he : a*i + b*j = a*u + b*v) : i=u ∧ j=v := by
  have ordered (I J U V : ℕ) (hIU : I ≤ U) (hU : U ≤ 7) (hJ : J ≤ 6)
      (e : a*I + b*J = a*U + b*V) : I=U ∧ J=V := by
    have hmul := Nat.mul_le_mul_left a hIU
    by_cases hVJ : V ≤ J
    · have hbmul := Nat.mul_le_mul_left b hVJ
      have eq : a*(U-I) = b*(J-V) := by rw [Nat.mul_sub, Nat.mul_sub]; omega
      obtain ⟨hz, hw⟩ := separated hs (by omega) (by omega) eq
      omega
    · have hlt := Nat.mul_lt_mul_of_pos_left (show J < V by omega) hb
      omega
  by_cases h : i ≤ u
  · exact ordered i j u v h hu hj he
  · obtain ⟨h₁,h₂⟩ := ordered u v i j (by omega) hi hv he.symm
    exact ⟨h₁.symm,h₂.symm⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem small_table :
    (List.range 192).all (fun d => (List.range 43).any (fits (103+d))) = true := by
  decide +kernel

theorem weights103 {k : ℕ} (hk : 103 ≤ k) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 7*a+6*b=k ∧
      ∀ i j u v : ℕ, i ≤ 7 → j ≤ 6 → u ≤ 7 → v ≤ 6 →
        (a*i+b*j=a*u+b*v ↔ i=u ∧ j=v) := by
  by_cases hlarge : 295 ≤ k
  · obtain ⟨a,b,ha,hgap,he⟩ := weights_exist hlarge
    exact ⟨a,b,ha,by omega,he,fun _ _ _ _ hi _ hu _ => blockCode_injective ha hgap hi hu⟩
  · have found := List.all_eq_true.mp small_table (k-103) (List.mem_range.mpr (by omega))
    rw [show 103+(k-103)=k by omega] at found
    obtain ⟨a,_,ha⟩ := List.any_eq_true.mp found
    change (_ && _) = true at ha
    simp only [Bool.and_eq_true_iff] at ha
    obtain ⟨hnum,hsep⟩ := ha
    obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true hnum
    refine ⟨a,_,h₁,h₂,h₃,?_⟩
    intro i j u v hi hj hu hv
    exact ⟨decode h₂ hsep hi hj hu hv, by rintro ⟨rfl,rfl⟩; rfl⟩

end MobiusWeights

namespace PrimePowerTransfer

abbrev Box := Fin 8 × Fin 7
abbrev Slot := Fin 13
abbrev Layout := (Fin 7 → Slot) × (Fin 6 → Slot)

def count {n : ℕ} (f : Fin n → Slot) (s : Slot) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i => f i = s)).card, by
    have h := Finset.card_le_card (Finset.filter_subset (fun i => f i = s) Finset.univ)
    simpa using Nat.lt_succ_of_le h⟩

def signature (l : Layout) : Multiset Box :=
  (Finset.univ : Finset Slot).val.map (fun s => (count l.1 s, count l.2 s))

def values {α : Type} (f : Box → α) (l : Layout) := (signature l).map f

def regroup (l : Layout) (g : Slot → Slot) : Layout := (g ∘ l.1, g ∘ l.2)

def Below {α : Type} (f : Box → α) (x y : Layout) : Prop :=
  ∃ g : Slot → Slot, values f (regroup x g) = values f y

lemma recover {α : Type} {f : Box → α} (hf : Function.Injective f) (x y : Layout) :
    values f x = values f y ↔ signature x = signature y := by
  exact ⟨fun h => Multiset.map_injective hf h, congrArg (Multiset.map f)⟩

lemma same_order {α β : Type} {f : Box → α} {g : Box → β}
    (hf : Function.Injective f) (hg : Function.Injective g) (x y : Layout) :
    Below f x y ↔ Below g x y := by
  simp only [Below, recover hf, recover hg]

def original (x : Box) : ℕ := 2^x.1.val * 3^x.2.val

theorem original_injective : Function.Injective original := by decide +kernel

def encoded (p a b : ℕ) (x : Box) : ℕ := p ^ (a * x.1.val + b * x.2.val)

theorem transfer {k p : ℕ} (hk : 103 ≤ k) (hp : 2 ≤ p) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 7*a + 6*b = k ∧
      (∀ x y, values original x = values original y ↔ values (encoded p a b) x = values (encoded p a b) y) ∧
      (∀ x y, Below original x y ↔ Below (encoded p a b) x y) := by
  obtain ⟨a,b,ha,hb,hab,hin⟩ := MobiusWeights.weights103 hk
  have hi : Function.Injective (encoded p a b) := by
    intro x y h
    have e := Nat.pow_right_injective hp h
    obtain ⟨h₁,h₂⟩ := (hin x.1.val x.2.val y.1.val y.2.val (by omega) (by omega) (by omega) (by omega)).mp e
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  exact ⟨a,b,ha,hb,hab,fun x y => (recover original_injective x y).trans (recover hi x y).symm,
    same_order original_injective hi⟩
end PrimePowerTransfer

namespace FactorSign
abbrev Factors := List Nat

-- Select one occurrence, returning the factors that remain.
def picks : Factors → List (Nat × Factors)
  | [] => []
  | a :: xs => (a,xs) :: (picks xs).map (fun (b,ys) => (b,a::ys))

def joins (xs : Factors) : List Factors :=
  (picks xs).flatMap fun (a,ys) => (picks ys).map fun (b,zs) =>
    ((a*b) :: zs).mergeSort (· ≤ ·)

-- All strict coarsenings begin with a pair merge. The inclusive upper sets
-- of the immediate coarsenings can thus be united as bit sets.
def levels : Nat → List Factors → List (List Factors) → List (List Factors)
  | 0, xs, acc => xs :: acc
  | n+1, xs, acc =>
    let next := (xs.flatMap joins).foldl (fun (s : Std.HashSet Factors) x => s.insert x) ∅
    levels n next.toList (xs::acc)

def markedSum (v : Array Int) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | f+1, m, acc => if m = 0 then acc else
    let rest := m &&& (m-1)
    markedSum v f rest (acc + v[Nat.log2 (m-rest)]!)

def evaluate (base : Factors) : Option (Nat × Int × Nat) := do
  let x := base.mergeSort (· ≤ ·)
  let mut known : Std.HashMap Factors Nat := ∅
  let mut vals : Array Int := #[]
  let mut bad := 0
  for layer in levels (x.length-1) [x] [] do
    for z in layer do
      let mut above := 0
      for y in joins z do
        let mask ← known.get? y
        above := above ||| mask
      let mu : Int := if z.length = 1 then 1 else -(markedSum vals vals.size above 0)
      if (-1 : Int) ^ (z.length+1) * mu < 0 then bad := bad+1
      known := known.insert z (above ||| (1 <<< vals.size))
      vals := vals.push mu
  return (vals.size, ← vals.back?, bad)

def witness : Factors := List.replicate 7 2 ++ List.replicate 6 3
-- Exhaust every row of the prime-power column for k=1,...,21.
def smallColumnsPass := (List.range 21).all fun i =>
  match evaluate (List.replicate (i+1) 2) with
  | some (_, _, bad) => bad == 0
  | none => false

-- (exponent, multiplicity) for the short list of exceptional intervals.
def seeds : List (List (Nat × Nat)) := [
    [(1,6), (2,5), (3,2)],
    [(1,8), (3,5)],
    [(1,6), (3,6)],
    [(1,7), (3,6)],
    [(1,8), (3,6)],
    [(1,6), (3,7)],
    [(1,7), (3,7)],
    [(1,8), (3,7)],
    [(1,6), (3,8)],
    [(1,7), (4,6)],
    [(2,7), (3,6)],
    [(2,6), (3,7)],
    [(1,6), (4,7)],
    [(1,7), (4,7)],
    [(2,6), (3,8)],
    [(1,7), (5,6)],
    [(1,6), (4,8)],
    [(1,7), (4,8)],
    [(1,8), (4,8)],
    [(1,6), (5,7)],
    [(1,7), (5,7)],
    [(1,7), (6,6)],
    [(3,7), (4,6)],
    [(2,6), (5,7)],
    [(1,7), (7,6)],
    [(3,7), (5,6)],
    [(3,6), (5,7)],
    [(1,8), (7,7)],
    [(4,6), (5,7)],
    [(3,7), (7,6)],
    [(2,8), (7,7)],
    [(5,7), (6,6)],
    [(5,7), (7,6)]]

def exps (row : List (Nat × Nat)) := row.flatMap fun (e,c) => List.replicate c e

def wrong (row : List (Nat × Nat)) : Bool :=
  let es := exps row
  match evaluate (es.map (fun e => 2^e)) with
  | some (_, mu, _) => decide ((-1 : Int) ^ (es.length+1) * mu < 0)
  | none => false

def covered (k : Nat) : Bool :=
  seeds.any (fun row => k % (exps row).sum == 0) ||
    (List.range (k+1)).any (MobiusWeights.fits k)

-- Scaling every exponent by one positive constant preserves every grouping.
-- The other finite cases use exactly the two-weight injection used in transfer.
theorem middle_coverage : (List.range 81).all (fun d => covered (22+d)) = true := by
  decide +kernel

#eval evaluate ((exps [(1,6),(2,5),(3,2)]).map (fun e => 2^e))
#eval evaluate witness             -- some (1752,-57,1)
#eval smallColumnsPass             -- true
#eval seeds.all wrong              -- true
end FactorSign
