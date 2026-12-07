import Mathlib

/-!
# When two blocks cannot be divided into two nearly equal sums (OEIS A399793)

SPDX-License-Identifier: Apache-2.0
Contributor: @green87945, with OpenAI Codex (GPT-6).

The declarations Bad and H2 below reproduce the definitions in the Left to Solve
statement and reduction. This standalone file can be checked with Mathlib.
Upstream: https://github.com/lefttosolve2/open-math-agents/pull/53704
Reduction: https://lefttosolve.com/p/oeis-a399793.R1.H2
Prior witnesses at n = 13,...,17: https://github.com/lefttosolve2/open-math-agents/issues/185273

Use the low block 1,...,s and the disjoint high block b,...,b+2r, centered
at c=b+r. Put T=s(s+1)/2. Every signing has absolute sum at least
c-r(r+1)-T, and equality is attained when this is nonnegative (exact_gap).
If that quantity is at most one, balanced_choices constructs two subsets of
indices of total weight floor(total/2), so there is a balanced signing.
The first possible largest entry for a bad set with k entries in this family
is floor(k(k+3)/6)+2 (best_size); the five official counterexamples follow.
-/

namespace OMA.S_oeis_a399793

def Bad (s : Finset ℕ) : Prop :=
  ¬ ∃ f : ℕ → ℤ, (∀ x ∈ s, f x = -1 ∨ f x = 1) ∧
    |s.sum (fun x => (x : ℤ) * f x)| ≤ 1
end OMA.S_oeis_a399793

namespace OMA.R_oeis_a399793_R1
open OMA.S_oeis_a399793
def H2 : Prop := ∀ n : ℕ, 13 ≤ n → ∀ m ∈ {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 n ∧ Bad s ∧ s.card = k}, m ≤ (if n % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) then n / 2 else n / 2 - 1)
end OMA.R_oeis_a399793_R1

namespace TwoBlocks

/-- Sums of independently signed small entries 1,...,s. -/
def small (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | s+1 => small f s + (s+1 : ℕ) * f (s+1)

/-- Begin with the signed center, then add the pair at each distance 1,...,r. -/
def band (c m : ℤ) (u v : ℕ → ℤ) : ℕ → ℤ
  | 0 => c*m
  | r+1 => band c m u v r + (c-(r+1)) * u (r+1) + (c+(r+1)) * v (r+1)

def Sign (z : ℤ) : Prop := z = -1 ∨ z = 1

private theorem small_bound (s : ℕ) (f : ℕ → ℤ) (hf : ∀ j, Sign (f j)) :
    2 * |small f s| ≤ (s : ℤ) * (s+1) := by
  induction s with
  | zero => simp [small]
  | succ s ih =>
    rw [small]
    have h := abs_add_le (small f s) (((s+1 : ℕ) : ℤ) * f (s+1))
    rw [abs_mul] at h
    have he : |f (s+1)| = 1 := by rcases hf (s+1) with e|e <;> simp [e]
    rw [he, mul_one, abs_of_nonneg (show (0 : ℤ) ≤ ((s+1 : ℕ) : ℤ) by positivity)] at h
    push_cast at *
    nlinarith

/-- The sum is c times an odd integer, up to an error of at most r(r+1). -/
private theorem band_bound (c m : ℤ) (u v : ℕ → ℤ) (hm : Sign m)
    (hu : ∀ j, Sign (u j)) (hv : ∀ j, Sign (v j)) (r : ℕ) :
    ∃ k : ℤ, |band c m u v r - c*(2*k+1)| ≤ (r : ℤ)*(r+1) := by
  induction r with
  | zero => rcases hm with h|h <;> subst m
            · exact ⟨-1, by simp [band]⟩
            · exact ⟨0, by simp [band]⟩
  | succ r ih =>
    obtain ⟨k,h⟩ := ih
    rw [abs_le] at h
    rcases hu (r+1) with a|a <;> rcases hv (r+1) with b|b
    · refine ⟨k-1, ?_⟩
      rw [abs_le]; simp [band,a,b]; constructor <;> nlinarith [h.1,h.2]
    · refine ⟨k, ?_⟩
      rw [abs_le]; simp [band,a,b]; constructor <;> nlinarith [h.1,h.2]
    · refine ⟨k, ?_⟩
      rw [abs_le]; simp [band,a,b]; constructor <;> nlinarith [h.1,h.2]
    · refine ⟨k+1, ?_⟩
      rw [abs_le]; simp [band,a,b]; constructor <;> nlinarith [h.1,h.2]

theorem gap_lower (s r : ℕ) (c m : ℤ) (hc : 0 ≤ c) (f u v : ℕ → ℤ)
    (hm : Sign m) (hf : ∀ j, Sign (f j)) (hu : ∀ j, Sign (u j)) (hv : ∀ j, Sign (v j)) :
    2*c - 2*(r : ℤ)*(r+1) - (s : ℤ)*(s+1) ≤ 2 * |small f s + band c m u v r| := by
  obtain ⟨k,h⟩ := band_bound c m u v hm hu hv r
  have hs := small_bound s f hf
  have hodd : (1 : ℤ) ≤ |2*k+1| := by
    by_cases hk : 0 ≤ k
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  have hlarge : c ≤ |c*(2*k+1)| := by rw [abs_mul, abs_of_nonneg hc]; nlinarith [mul_nonneg hc (sub_nonneg.mpr hodd)]
  have ht := abs_sub_le (c*(2*k+1)) (band c m u v r) 0
  have hu' := abs_sub_le (band c m u v r) (small f s + band c m u v r) 0
  rw [abs_sub_comm] at h
  simp only [sub_zero] at ht hu'
  rw [show band c m u v r - (small f s + band c m u v r) = -small f s by ring, abs_neg] at hu'
  linarith

/-- Assign + to the center and lower half, − to the upper half and small entries. -/
theorem attained (s r : ℕ) (c : ℤ) :
    2 * (small (fun _ => -1) s + band c 1 (fun _ => 1) (fun _ => -1) r) =
    2*c - 2*(r : ℤ)*(r+1) - (s : ℤ)*(s+1) := by
  have lo : 2 * small (fun _ => -1) s = -(s : ℤ)*(s+1) := by
    induction s with
    | zero => simp [small]
    | succ s ih => simp [small]; nlinarith
  have hi : band c 1 (fun _ => 1) (fun _ => -1) r = c-(r : ℤ)*(r+1) := by
    induction r with
    | zero => simp [band]
    | succ r ih => simp [band, ih]; ring
  rw [hi]; linarith


/-- In the separated range the lower bound is the exact minimum over every signing. -/
theorem exact_gap (s r : ℕ) (c : ℤ) (hc : 0 ≤ c)
    (hn : 0 ≤ 2*c - 2*(r : ℤ)*(r+1) - (s : ℤ)*(s+1)) :
    IsLeast {d : ℤ | ∃ (f u v : ℕ → ℤ) (m : ℤ), Sign m ∧ (∀ j, Sign (f j)) ∧
      (∀ j, Sign (u j)) ∧ (∀ j, Sign (v j)) ∧ d = 2*|small f s + band c m u v r|}
      (2*c - 2*(r : ℤ)*(r+1) - (s : ℤ)*(s+1)) := by
  constructor
  · refine ⟨fun _ => -1,fun _ => 1,fun _ => -1,1,Or.inr rfl,
      fun _ => Or.inl rfl,fun _ => Or.inr rfl,fun _ => Or.inl rfl,?_⟩
    have e := attained s r c
    have nonneg : 0 ≤ small (fun _ => -1) s + band c 1 (fun _ => 1) (fun _ => -1) r := by omega
    rw [abs_of_nonneg nonneg]; exact e.symm
  · rintro _ ⟨f,u,v,m,hm,hf,hu,hv,rfl⟩
    exact gap_lower s r c m hc f u v hm hf hu hv

theorem cutoff (n s r : ℕ) (hn : 18 ≤ n)
    (hgap : r^2+2*r+s*(s+1)/2+2 ≤ n) : 2*(s+2*r+2) ≤ n := by
  have hdiv : s*(s+1) ≤ 2*(s*(s+1)/2)+1 := by omega
  by_contra! bad
  have hb : n+1 ≤ 2*(s+2*r+2) := by omega
  by_cases hr : 3 ≤ r
  · have hrr := Nat.mul_le_mul_right r hr
    by_cases hs : 3 ≤ s
    · have hss := Nat.mul_le_mul_left s (show 4 ≤ s+1 by omega)
      nlinarith
    · interval_cases s <;> norm_num at * <;> nlinarith
  · have hs : 4 ≤ s := by omega
    have hss := Nat.mul_le_mul_left s (show 5 ≤ s+1 by omega)
    interval_cases r <;> norm_num at * <;> nlinarith


/-- Sums of k distinct offsets in [0,m) fill an interval, without gaps. -/
theorem choices (m k w : ℕ) (hk : k ≤ m) (hw : w ≤ k*(m-k)) :
    ∃ t : Finset ℕ, t ⊆ Finset.range m ∧ t.card = k ∧
      2*(∑ i ∈ t, i) + k = k*k + 2*w := by
  induction m generalizing k w with
  | zero =>
    have : k = 0 := by omega
    subst k
    have : w = 0 := by simpa using hw
    subst w
    exact ⟨∅, by simp⟩
  | succ m ih =>
    cases k with
    | zero =>
      have : w = 0 := by simpa using hw
      subst w
      exact ⟨∅, by simp⟩
    | succ k =>
      obtain ⟨d,rfl⟩ : ∃ d, m = k+d := ⟨m-k, by omega⟩
      have hd : (k+d+1)-(k+1) = d := by omega
      rw [hd] at hw
      by_cases h : d ≤ w
      · obtain ⟨t,ht,hcard,hsum⟩ := ih k (w-d) (by omega) (by
          rw [Nat.add_sub_cancel_left]; rw [Nat.succ_mul] at hw; omega)
        have hnot : k+d ∉ t := fun hm => (Nat.lt_irrefl _) (Finset.mem_range.mp (ht hm))
        refine ⟨insert (k+d) t, ?_, by simp [hnot,hcard], ?_⟩
        · rw [Finset.range_add_one]; exact Finset.insert_subset_insert _ ht
        · rw [Finset.sum_insert hnot]
          have hh := Nat.sub_add_cancel h
          nlinarith
      · have hle : k+1 ≤ k+d := by omega
        have hge := Nat.mul_le_mul_right (d-1) (show 1 ≤ k+1 by omega)
        obtain ⟨t,ht,hcard,hsum⟩ := ih (k+1) w hle (by
          rw [show k+d-(k+1) = d-1 by omega]; omega)
        exact ⟨t, ht.trans (Finset.range_mono (by omega)), hcard, hsum⟩

/-- The small block 1,...,s has a subset of every sum up to its total. -/
def tri : ℕ → ℕ
  | 0 => 0
  | s+1 => tri s + (s+1)

theorem tri_twice (s : ℕ) : 2*tri s = s*(s+1) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [tri]; nlinarith

theorem small_choices (s w : ℕ) (hw : w ≤ tri s) :
    ∃ t : Finset ℕ, t ⊆ Finset.range s ∧ (∑ i ∈ t, (i+1)) = w := by
  induction s generalizing w with
  | zero => simp [tri] at hw; subst w; exact ⟨∅, by simp⟩
  | succ s ih =>
    have hlin : s ≤ tri s := by
      cases s with
      | zero => decide
      | succ j => simp [tri]
    rw [tri] at hw
    by_cases hz : w ≤ tri s
    · obtain ⟨t,ht,hs⟩ := ih _ hz
      exact ⟨t,ht.trans (Finset.range_mono (by omega)),hs⟩
    · obtain ⟨t,ht,hs⟩ := ih (w-(s+1)) (by omega)
      have hnot : s ∉ t := fun hm => (Nat.lt_irrefl _) (Finset.mem_range.mp (ht hm))
      refine ⟨insert s t, ?_, ?_⟩
      · rw [Finset.range_add_one]; exact Finset.insert_subset_insert _ ht
      · rw [Finset.sum_insert hnot,hs]; omega

/-- If the separation bound is at most one, these two actual subsets split the union
within one. Negate exactly the chosen entries; indices in hi are offsets from b. -/
theorem balanced_choices (s r b : ℕ) (h : b+r ≤ tri s+r*(r+1)+1) :
    ∃ lo hi : Finset ℕ, lo ⊆ Finset.range s ∧ hi ⊆ Finset.range (2*r+1) ∧ hi.card=r ∧
      let chosen := (∑ i ∈ lo, (i+1)) + r*b + ∑ i ∈ hi, i
      let total := tri s + (2*r+1)*(b+r)
      2*chosen ≤ total ∧ total ≤ 2*chosen+1 := by
  let target := (tri s+(b+r)+r*(r+1))/2
  have ht : target ≤ tri s + r*(r+1) := by dsimp [target]; omega
  let low := min (tri s) target
  have hlo : low ≤ tri s := min_le_left _ _
  have hlow : low ≤ target := min_le_right _ _
  have hrest : target-low ≤ r*(r+1) := by dsimp [low]; omega
  obtain ⟨lo,hlo',hl⟩ := small_choices s low hlo
  obtain ⟨hi,hhi,hcard,hh⟩ := choices (2*r+1) r (target-low) (by omega) (by
    rw [show 2*r+1-r=r+1 by omega]; exact hrest)
  refine ⟨lo,hi,hlo',hhi,hcard,?_⟩
  dsimp only
  rw [hl]
  have hpart := Nat.sub_add_cancel hlow
  have hround : 2*target ≤ tri s+(b+r)+r*(r+1) ∧ tri s+(b+r)+r*(r+1) ≤ 2*target+1 := by
    dsimp [target]; omega
  constructor <;> nlinarith [hround.1,hround.2]

/-- Least possible largest element at which c entries in two blocks force a gap. -/
def firstBad (s r : ℕ) := r^2 + 2*r + tri s + 2

theorem best_size (c : ℕ) (hc : 0 < c) :
    IsLeast {n : ℕ | ∃ s r : ℕ, c=s+2*r+1 ∧ n=firstBad s r} (c*(c+3)/6+2) := by
  have bound (s r : ℕ) : (s+2*r+1)*(s+2*r+4) ≤ 6*(firstBad s r-2)+4 := by
    have htri := tri_twice s
    have hsub : firstBad s r-2 = r^2+2*r+tri s := by simp [firstBad]
    rw [hsub]
    by_cases h : r ≤ s
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      cases d with
      | zero => nlinarith
      | succ d => nlinarith
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ r by omega)
      nlinarith
  constructor
  · let q := (c-1)/3
    let t := (c-1)%3
    have he : c = 3*q+t+1 := by dsimp [q,t]; omega
    refine ⟨q+t,q,by omega,?_⟩
    have ht : t < 3 := Nat.mod_lt _ (by decide)
    have htri := tri_twice (q+t)
    dsimp [firstBad]
    have h1 : 6*(q^2+2*q+tri (q+t)) ≤ c*(c+3) ∧ c*(c+3) < 6*(q^2+2*q+tri (q+t)+1) := by
      rw [he]
      interval_cases t <;> constructor <;> nlinarith
    omega
  · rintro n ⟨s,r,rfl,rfl⟩
    have hb := bound s r
    rw [show s+2*r+1+3=s+2*r+4 by omega]
    have hn : 2 ≤ firstBad s r := by simp [firstBad]
    omega

open OMA.S_oeis_a399793

/-- Transport the lower bound from signed blocks to the problem's finite-set predicate. -/
private theorem bad_of_gap (S : Finset ℕ) (s r c : ℕ)
    (gap : (2 : ℤ) < 2*(c : ℤ)-2*(r : ℤ)*(r+1)-(s : ℤ)*(s+1))
    (split : ∀ f : ℕ → ℤ, S.sum (fun x => (x : ℤ) * f x) =
      small f s + band c (f c) (fun j => f (c-j)) (fun j => f (c+j)) r) : Bad S := by
  rintro ⟨f,hf,balanced⟩
  let g (x : ℕ) : ℤ := if f x = 1 then 1 else -1
  have hg (x : ℕ) : Sign (g x) := by dsimp [g,Sign]; split <;> simp
  have eq : S.sum (fun x => (x : ℤ)*f x) = S.sum (fun x => (x : ℤ)*g x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rcases hf x hx with h|h <;> simp [g,h]
  rw [eq,split] at balanced
  have low := gap_lower s r c (g c) (by positivity) g (fun j => g (c-j))
    (fun j => g (c+j)) (hg _) hg (fun _ => hg _) (fun _ => hg _)
  omega

private theorem seven_bad : Bad {1,2,9,10,11,12,13} := by
  apply bad_of_gap _ 2 2 11 (by decide)
  intro f
  norm_num [small,band]; ring

private theorem eight_bad : Bad {1,2,3,12,13,14,15,16} := by
  apply bad_of_gap _ 3 2 14 (by decide)
  intro f
  norm_num [small,band]; ring

def proposed (n : ℕ) : ℕ := if n%8 ∈ ({2,3,4,5} : Finset ℕ) then n/2 else n/2-1

theorem counterexamples (n : ℕ) (hl : 13 ≤ n) (hu : n ≤ 17) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ Bad S ∧ proposed n < S.card := by
  interval_cases n <;> first
    | exact ⟨{1,2,9,10,11,12,13}, by decide, seven_bad, by decide⟩
    | exact ⟨{1,2,3,12,13,14,15,16}, by decide, eight_bad, by decide⟩

end TwoBlocks
open TwoBlocks in
theorem OMA.disproof : ¬ (OMA.R_oeis_a399793_R1.H2) := by
  intro bound
  obtain ⟨S,hS,hbad,hcard⟩ := counterexamples 17 (by decide) (by decide)
  exact hcard.not_ge (bound 17 (by decide) S.card ⟨S,hS,hbad,rfl⟩)

