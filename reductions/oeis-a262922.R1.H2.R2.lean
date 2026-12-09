import OMAReductions.R_oeis_a262922_R1
import Mathlib.Tactic

/-!
A262922: constant lanes require long excursions before a reset.

During an affine tail with period T, write the value j updates after a
constant lane as c_j + k*d_j. If the first modulus is m, the quantity
T*c_j - (m+R)*d_j is strictly positive until the next reset: an addition
increases it by T*j and an ordinary fixed division rescales it. At a
positive-to-constant reset the input is proportional to its modulus, so
the quantity equals (j-R)*d_j. Hence j > R. In particular a tail with
both a constant and a growing lane requires T >= R+2. This excludes
all short-period constant-lane templates without an enumeration.

The remaining cases separate near-minimal periods from periods long
enough to fit two such excursions.
-/

namespace OMA.R_oeis_a262922_R1_H2_R2
open OMA.S_oeis_a262922

/-- All affine states before the next reset retain a positive intercept
relative to the modulus of the first update plus the constant addition R. -/
theorem intercept_gt {T m R L : Nat} (hT : 0 < T)
    (c d : Nat → Nat) (hc : 0 < c 0) (hd : d 0 = 0)
    (updates : ∀ j < L,
      (c (j+1) = c j + m + j + R ∧ d (j+1) = d j + T) ∨
      (∃ g : Nat, 0 < g ∧ g * c (j+1) = c j ∧ g * d (j+1) = d j)) :
    ∀ j ≤ L, (m+R) * d j < T * c j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [hd,mul_zero]
    exact Nat.mul_pos hT hc
  | succ j ih =>
    intro hj
    have old := ih (by omega)
    rcases updates j (by omega) with ⟨h1,h2⟩ | ⟨g,hg,h1,h2⟩
    · rw [h1,h2]
      nlinarith
    · exact Nat.lt_of_mul_lt_mul_left (a := g) (by
        calc
          g * ((m+R) * d (j+1)) = (m+R) * d j := by
            rw [← h2]; ac_rfl
          _ < T * c j := old
          _ = g * (T * c (j+1)) := by
            rw [← h1]; ac_rfl)

theorem gap_gt_parameter {T m R L : Nat} (hT : 0 < T)
    (c d : Nat → Nat) (hc : 0 < c 0) (hd : d 0 = 0)
    (updates : ∀ j < L,
      (c (j+1) = c j + m + j + R ∧ d (j+1) = d j + T) ∨
      (∃ g : Nat, 0 < g ∧ g * c (j+1) = c j ∧ g * d (j+1) = d j))
    (reset : T * c L = (m+L) * d L) :
    R < L := by
  have old := intercept_gt hT c d hc hd updates L (le_refl L)
  rw [reset] at old
  exact Nat.lt_of_add_lt_add_left (Nat.lt_of_mul_lt_mul_right old)

/-- Affine divisor comparison via its integer determinant, working with natural
additions on both sides so the proof requires no coercion lemmas. -/
theorem determinant_eq_zero_of_affine_dvd {a b c d N : Nat} (hb : 0 < b)
    (h : ∀ k ≥ N, a + k*b ∣ c + k*d) : b*c = d*a := by
  let k := N + b*c + d*a + 1
  have large : b*c < a+k*b ∧ d*a < a+k*b := by
    have hk := Nat.le_mul_of_pos_right k hb
    dsimp [k] at *
    omega
  have v := h k (by dsimp [k]; omega)
  have hv1 : a+k*b ∣ b*(c+k*d) := Nat.dvd_mul_left_of_dvd v b
  have hv2 : a+k*b ∣ d*(a+k*b) := Nat.dvd_mul_left _ _
  have sum_eq : b*(c+k*d) + d*a = d*(a+k*b) + b*c := by ring
  have h₁ : a+k*b ∣ b*c - d*a := by
    have e : b*(c+k*d) - d*(a+k*b) = b*c-d*a := by omega
    rw [← e]
    exact Nat.dvd_sub hv1 hv2
  have h₂ : a+k*b ∣ d*a - b*c := by
    have e : d*(a+k*b) - b*(c+k*d) = d*a-b*c := by omega
    rw [← e]
    exact Nat.dvd_sub hv2 hv1
  have hzero₁ : b*c - d*a = 0 := by
    by_contra hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h₁
    omega
  have hzero₂ : d*a - b*c = 0 := by
    by_contra hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h₂
    omega
  omega


theorem compare_coeffs {a b c d k : Nat} (ha : a < k) (hc : c < k)
    (h : a+k*b = c+k*d) : a = c ∧ b = d := by
  have mb := congrArg (fun x : Nat => x % k) h
  have hb : (a + k * b) % k = a := by simp [Nat.mod_eq_of_lt ha]
  have hd : (c + k * d) % k = c := by simp [Nat.mod_eq_of_lt hc]
  change (a+k*b)%k = (c+k*d)%k at mb
  rw [hb,hd] at mb
  have h0 : 0 < k := by omega
  have he : k*b = k*d := by omega
  exact ⟨mb,Nat.eq_of_mul_eq_mul_left h0 he⟩

theorem fixed_transition {T m R a b c d : Nat} (hd : 0 < d)
    (updates : ∀ k : Nat, (if (a+k*b).gcd (m+k*T) = 1 then (a+k*b)+(m+k*T)+R else (a+k*b)/(a+k*b).gcd (m+k*T)) = c+k*d) :
    (c = a+m+R ∧ d = b+T) ∨
    (∃ g : Nat, 0 < g ∧ g*c = a ∧ g*d = b) := by
  let k := a + m + R + c + (a+b)*c + 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  by_cases h : (a+k*b).gcd (m+k*T) = 1
  · have eq := updates k
    rw [if_pos h] at eq
    have eq' : (a+m+R)+k*(b+T) = c+k*d := by nlinarith only [eq]
    have coeff := compare_coeffs (by dsimp [k]; omega) (by dsimp [k]; omega) eq'
    exact Or.inl ⟨coeff.1.symm,coeff.2.symm⟩
  · let g := (a+k*b).gcd (m+k*T)
    have dv : g ∣ a+k*b := Nat.gcd_dvd_left _ _
    have eq := updates k
    rw [if_neg h] at eq
    change (a+k*b) / g = c+k*d at eq
    have mulEq : a+k*b = g*(c+k*d) := by
      
      calc
        a+k*b = ((a+k*b)/g)*g := (Nat.div_mul_cancel dv).symm
        _ = g*(c+k*d) := by rw [eq,Nat.mul_comm]
    have hg : 0 < g := by
      by_contra! hz
      have zero : g = 0 := by omega
      rw [zero,Nat.div_zero] at eq
      have := Nat.mul_le_mul_left k hd
      omega
    have bound : g ≤ a+b := by
      have l1 := Nat.mul_le_mul_left k hd
      have l2 : k ≤ c+k*d := by omega
      have l3 := Nat.mul_le_mul_left g l2
      have l4 := Nat.mul_le_mul_right a hk
      have l5 : k*g ≤ k*(a+b) := by nlinarith only [mulEq,l3,l4]
      exact Nat.le_of_mul_le_mul_left l5 (by omega)
    have rhs : g*c < k := by
      have := Nat.mul_le_mul_right c bound
      dsimp [k]
      omega
    have eq' : a+k*b = g*c+k*(g*d) := by nlinarith only [mulEq]
    have coeff := compare_coeffs (by dsimp [k]; omega) rhs eq'
    exact Or.inr ⟨g,hg,coeff.1.symm,coeff.2.symm⟩

theorem proportional_reset {T m R a b c : Nat} (_hT : 0 < T) (hb : 0 < b) (hc : 0 < c)
    (updates : ∀ k : Nat, (if (a+k*b).gcd (m+k*T) = 1 then (a+k*b)+(m+k*T)+R else (a+k*b)/(a+k*b).gcd (m+k*T)) = c) :
    T*a = m*b := by
  have affDvd (k : Nat) (hk : c+1 ≤ k) : a+k*b ∣ c*m+k*(c*T) := by
    have hupdate := updates k
    have h : (a+k*b).gcd (m+k*T) ≠ 1 := by
      intro h
      rw [if_pos h] at hupdate
      have hk' := Nat.mul_le_mul_left k hb
      omega
    rw [if_neg h] at hupdate
    let g := (a+k*b).gcd (m+k*T)
    have g1 : g ∣ a+k*b := Nat.gcd_dvd_left _ _
    have g2 : g ∣ m+k*T := Nat.gcd_dvd_right _ _
    have he : a+k*b = c*g := by
      rw [← hupdate,Nat.div_mul_cancel g1]
    rw [he,show c*m+k*(c*T) = c*(m+k*T) by ring]
    exact Nat.mul_dvd_mul_left c g2
  have det := determinant_eq_zero_of_affine_dvd hb affDvd
  have he : c*(T*a) = c*(m*b) := by nlinarith only [det]
  exact Nat.eq_of_mul_eq_mul_left hc he

theorem reset_separation {T m R L : Nat} (hT : 0 < T)
    (c d : Nat → Nat) (hc0 : 0 < c 0) (hcL : 0 < c (L+1))
    (hd0 : d 0 = 0) (hd : ∀ j, 0 < j → j ≤ L → 0 < d j)
    (hL : 0 < L) (hdL : d (L+1) = 0)
    (updates : ∀ j k : Nat, j ≤ L →
      (if (c j+k*d j).gcd (m+j+k*T) = 1 then (c j+k*d j)+(m+j+k*T)+R else (c j+k*d j)/(c j+k*d j).gcd (m+j+k*T)) = c (j+1)+k*d (j+1)) :
    R < L := by
  have u j (hj : j < L) :
      (c (j+1) = c j + m + j + R ∧ d (j+1) = d j + T) ∨
      (∃ g : Nat, 0 < g ∧ g * c (j+1) = c j ∧ g * d (j+1) = d j) := by
    simpa [Nat.add_assoc] using
      fixed_transition (hd (j+1) (by omega) (by omega)) (fun k => updates j k (by omega))
  have reset := proportional_reset hT (hd L hL (le_refl _)) hcL (fun k => by simpa [hdL] using updates L k (le_refl _))
  have r' : T*c L = (m+L)*d L := by rw [reset]
  exact gap_gt_parameter hT c d hc0 hd0 u r'

/-- A reset in an eventually affine tail requires period at least R+2.
The function a is the tail, and m is its first update modulus. -/
theorem period_lower_bound {m R T : Nat} (hT : 0 < T)
    (a d : Nat → Nat) (ha : ∀ n, 0 < a n)
    (period : ∀ n, d (n+T) = d n)
    (affine : ∀ n, a (n+T) = a n + d n)
    (step : ∀ n, a (n+1) = (if (a n).gcd (m+n) = 1 then a n+(m+n)+R else a n/(a n).gcd (m+n)))
    (hz : ∃ n, d n = 0) (hp : ∃ n, 0 < d n) :
    R+2 ≤ T := by
  have dper (n k : Nat) : d (n+k*T) = d n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n+(k+1)*T = (n+k*T)+T by ring, period, ih]
  have lift (n k : Nat) : a (n+k*T) = a n+k*d n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n+(k+1)*T = (n+k*T)+T by ring, affine, ih, dper]
      ring
  obtain ⟨z,hz⟩ := hz
  obtain ⟨p,hp⟩ := hp
  have later : ∃ i, 0 < d (z+i+1) := by
    have hlarge : z < p+(z+1)*T := by
      have := Nat.mul_le_mul_left (z+1) hT
      omega
    refine ⟨p+(z+1)*T-z-1, ?_⟩
    rw [show z+(p+(z+1)*T-z-1)+1 = p+(z+1)*T by omega, dper]
    exact hp
  let i := Nat.find later
  let s := z+i
  have ds1 : 0 < d (s+1) := Nat.find_spec later
  have ds : d s = 0 := by
    by_cases hi : i = 0
    · simpa [s, hi] using hz
    · have hi' : i-1 < i := by omega
      have h := Nat.find_min later hi'
      have id : z+(i-1)+1 = s := by dsimp [s]; omega
      rw [id] at h
      omega
  have zlater : ∃ j, d (s+j+1) = 0 := by
    refine ⟨T-1,?_⟩
    rw [show s+(T-1)+1 = s+T by omega, period, ds]
  let L := Nat.find zlater
  have hL : 0 < L := by
    by_contra! h
    have hh := Nat.find_spec zlater
    change d (s+L+1) = 0 at hh
    rw [show s+L+1 = s+1 by omega] at hh
    omega
  have hLT : L ≤ T-1 := by
    apply Nat.find_min'
    rw [show s+(T-1)+1 = s+T by omega,period,ds]
  have hdz : d (s+(L+1)) = 0 := by
    simpa [Nat.add_assoc] using Nat.find_spec zlater
  have hdp (j : Nat) (hp : 0 < j) (hj : j ≤ L) : 0 < d (s+j) := by
    have hj' : j-1 < L := by omega
    have h := Nat.find_min zlater hj'
    rw [show s+(j-1)+1=s+j by omega] at h
    omega
  have hUpdates (j k : Nat) (_ : j ≤ L) :
      (if (a (s+j)+k*d (s+j)).gcd ((m+s)+j+k*T) = 1
        then (a (s+j)+k*d (s+j))+((m+s)+j+k*T)+R
        else (a (s+j)+k*d (s+j))/(a (s+j)+k*d (s+j)).gcd ((m+s)+j+k*T)) =
        a (s+(j+1))+k*d (s+(j+1)) := by
    rw [← lift (s+j) k, ← lift (s+(j+1)) k]
    have eq1 : (m+s)+j+k*T = m+(s+j+k*T) := by omega
    have eq2 : s+(j+1)+k*T = (s+j+k*T)+1 := by omega
    rw [eq1,eq2,step]
  have gap := reset_separation hT (fun j => a (s+j)) (fun j => d (s+j))
    (ha _) (ha _) ds hdp hL hdz hUpdates
  omega

theorem sequence_pos {R u : ℕ} (hu : 0 < u) (n : ℕ) :
    0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

/-- Near-minimal periods, in which two growing excursions cannot fit. -/
def H1 : Prop :=
  ∀ R u T N : ℕ, 4 ≤ R → 0 < u → R+2 ≤ T → T < 2*(R+2) →
    ∀ d : ℕ → Fin (6*T+1),
      (∀ n, d (n+T) = d n) →
      (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
      (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) →
      (∃ r < T, T ≤ (d r).val) → (∃ n, (d n).val = 0) → False

/-- Remaining longer periods. -/
def H2 : Prop :=
  ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 2*(R+2) ≤ T →
    ∀ d : ℕ → Fin (6*T+1),
      (∀ n, d (n+T) = d n) →
      (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
      (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) →
      (∃ r < T, T ≤ (d r).val) → (∃ n, (d n).val = 0) → False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1.H2 := by
  intro near long R u T N hR hu hT d hyp hz
  obtain ⟨period,affine,hslope,r,hr,hdr⟩ := hyp
  have bound : R+2 ≤ T := by
    apply period_lower_bound (m := N+2) (R := R) hT
      (fun n => sequence R u (N+n)) (fun n => (d n).val)
    · intro n
      exact sequence_pos hu _
    · intro n
      rw [period]
    · intro n
      simpa [Nat.add_assoc] using affine n
    · intro n
      rw [show N+(n+1) = (N+n)+1 by omega, OMA.S_oeis_a262922.sequence]
      have hm : N+2+n = N+n+2 := by omega
      rw [hm]
    · exact hz
    · exact ⟨r, by omega⟩
  by_cases hshort : T < 2*(R+2)
  · exact near R u T N hR hu bound hshort d period affine hslope ⟨r,hr,hdr⟩ hz
  · exact long R u T N hR hu (by omega) d period affine hslope ⟨r,hr,hdr⟩ hz

end OMA.R_oeis_a262922_R1_H2_R2
