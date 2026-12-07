/-
Copyright (c) 2026 green87945. Released under the Apache License 2.0.
-/
import OMAStatements.S_oeis_a083514

/-! Conditional reduction of A083514 via the residue itinerary of the successive
ceilings. A positive orbit avoiding 0 mod 3 must visit 7 or 26 mod 36 above
every cutoff. The two hypotheses only concern eventual coverage of those
classes. The rational-to-integer bridge below is adapted from loopstudioapp's
R2 (#91176), licensed under Apache 2.0.

The signed exception set is the one in Conjecture 2 of J. C. Lagarias and
N. J. A. Sloane, Approximate Squaring (Experimental Mathematics 13, 2004),
specialized to r = 4/3. The equivalence below does not assume their conjecture. -/
namespace OMA.R_oeis_a083514_R3

open OMA.S_oeis_a083514

def H1 : Prop :=
  ∃ B : ℕ, ∀ x : ℕ, B < x → x % 36 = 7 → ∃ k : ℕ, 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[k] x

def H2 : Prop :=
  ∃ B : ℕ, ∀ x : ℕ, B < x → x % 36 = 26 → ∃ k : ℕ, 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[k] x

theorem ceil_step (y : ℕ) :
    ⌈((4 * y : ℕ) : ℚ) / 3⌉ = (((fun y : ℕ => (4 * y + 2) / 3) y : ℕ) : ℤ) := by
  rw [show ((4 * y : ℕ) : ℚ) / 3 = ((4 * y : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
    Rat.ceil_natCast_div_natCast]
  beta_reduce
  omega


theorem iterate_f (N j : ℕ) :
    f^[j + 1] (N : ℚ) = ((4 * (fun y : ℕ => (4 * y + 2) / 3)^[j] N : ℕ) : ℚ) / 3 := by
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, f,
      Int.ceil_natCast]
    push_cast; ring
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [f]
    rw [ceil_step, Int.cast_natCast]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring


lemma g_iter_ge (j : ℕ) : ∀ y : ℕ, y ≤ (fun y : ℕ => (4 * y + 2) / 3)^[j] y := by
  induction j with
  | zero => intro y; simp
  | succ j ih =>
    intro y
    rw [Function.iterate_succ_apply]
    exact (show y ≤ (4 * y + 2) / 3 by omega).trans (ih _)


lemma reach (N j : ℕ) (h : 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[j] N) (hN : 1 ≤ N) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, f^[k] (N : ℚ) = (m : ℚ) ∧ (N : ℤ) < m := by
  obtain ⟨c, hc⟩ := h
  have hge := g_iter_ge j N
  refine ⟨j + 1, by omega, ((4 * c : ℕ) : ℤ), ?_, ?_⟩
  · rw [iterate_f, hc, Int.cast_natCast]
    push_cast; ring
  · rw [hc] at hge
    exact_mod_cast (show N < 4 * c by omega)


/-- A common prefix of length t determines the starting value modulo 3^t. -/
theorem prefix_dvd (t : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ i, a (i + 1) = (4 * a i + 2) / 3)
    (hb : ∀ i, b (i + 1) = (4 * b i + 2) / 3)
    (hab : a 0 ≤ b 0) (h : ∀ i < t, a i % 3 = b i % 3) :
    3^t ∣ b 0 - a 0 := by
  induction t generalizing a b with
  | zero => simp
  | succ t ih =>
    have h0 := h 0 (Nat.zero_lt_succ t)
    let q := (b 0 - a 0) / 3
    have e0 : b 0 - a 0 = 3 * q := by dsimp [q]; omega
    have h1 : a 1 ≤ b 1 := by rw [ha 0, hb 0]; omega
    have e1 : b 1 - a 1 = 4 * q := by rw [ha 0, hb 0]; omega
    have hd := ih (fun i => a (i + 1)) (fun i => b (i + 1))
      (fun i => ha (i + 1)) (fun i => hb (i + 1)) h1
      (fun i hi => h (i + 1) (by omega))
    change 3^t ∣ b 1 - a 1 at hd
    rw [e1] at hd
    have hc := ((show Nat.Coprime 3 4 by decide).pow_left t).dvd_of_dvd_mul_left hd
    obtain ⟨c, he⟩ := hc
    refine ⟨c, ?_⟩
    rw [e0, he, pow_succ]
    ring

/-- Tails from different states cannot have identical residue words, at any lag. -/
theorem orbit_residues_separate (a : ℕ → ℕ)
    (ha : ∀ i, a (i + 1) = (4 * a i + 2) / 3)
    {u v : ℕ} (huv : a u < a v) :
    ∃ j, a (u + j) % 3 ≠ a (v + j) % 3 := by
  by_contra h
  have hd := prefix_dvd (a v - a u) (fun i => a (u + i)) (fun i => a (v + i))
    (fun i => by simpa only [Nat.add_assoc] using ha (u + i))
    (fun i => by simpa only [Nat.add_assoc] using ha (v + i)) huv.le
    (fun i _ => by by_contra ne; exact h ⟨i, ne⟩)
  change 3^(a v - a u) ∣ a v - a u at hd
  exact (Nat.lt_irrefl _) (Nat.lt_of_pow_dvd_right (by omega) (by decide : 2 ≤ 3) hd)

/-- A repeated nonzero digit after a switch determines the middle state mod 36. -/
private theorem repeated_after_switch (x y z : ℕ)
    (hy : y = (4 * x + 2) / 3) (hz : z = (4 * y + 2) / 3)
    (hx0 : x % 3 ≠ 0) (hy0 : y % 3 ≠ 0) (hxy : x % 3 ≠ y % 3) (hyz : y % 3 = z % 3) :
    y % 36 = 7 ∨ y % 36 = 26 := by
  let q := x / 27
  let r := x % 27
  let s := (4 * r + 2) / 3
  let t := (4 * s + 2) / 3
  have ex : x = 27 * q + r := by dsimp [q, r]; omega
  have ey : y = 36 * q + s := by dsimp [s]; omega
  have ez : z = 48 * q + t := by dsimp [t]; omega
  have X : x % 3 = r % 3 := by omega
  have Y : y % 3 = s % 3 := by omega
  have Z : z % 3 = t % 3 := by omega
  have Y' : y % 36 = s % 36 := by omega
  have table : ∀ i : Fin 27,
      let j := (4 * i.val + 2) / 3
      let k := (4 * j + 2) / 3
      i.val % 3 ≠ 0 → j % 3 ≠ 0 → i.val % 3 ≠ j % 3 → j % 3 = k % 3 →
      j % 36 = 7 ∨ j % 36 = 26 := by decide
  rw [X] at hx0 hxy
  rw [Y] at hy0 hxy hyz
  rw [Z] at hyz
  rw [Y']
  exact table ⟨r, Nat.mod_lt x (by decide)⟩ hx0 hy0 hxy hyz

/-- Every tail of a strictly increasing orbit avoiding zero mod 3 visits one
of the two indicated classes. -/
theorem recurring_classes (a : ℕ → ℕ)
    (ha : ∀ i, a (i + 1) = (4 * a i + 2) / 3) (hinc : StrictMono a)
    (havoid : ∀ i, a i % 3 ≠ 0) (n : ℕ) :
    ∃ j, n ≤ j ∧ (a j % 36 = 7 ∨ a j % 36 = 26) := by
  by_contra h
  have stepSwitch (j : ℕ) (hj : n ≤ j) (hs : a j % 3 ≠ a (j + 1) % 3) :
      a (j + 1) % 3 ≠ a (j + 2) % 3 := by
    intro he
    exact h ⟨j + 1, by omega, repeated_after_switch _ _ _ (ha j) (ha (j + 1))
      (havoid j) (havoid (j + 1)) hs he⟩
  obtain ⟨i, hi⟩ := orbit_residues_separate a ha (u := n) (v := n + 1) (hinc (by omega))
  have e : n + 1 + i = n + i + 1 := by omega
  rw [e] at hi
  have alternating (k : ℕ) : a (n + i + k) % 3 ≠ a (n + i + k + 1) % 3 := by
    induction k with
    | zero => exact hi
    | succ k ih => exact stepSwitch (n + i + k) (by omega) ih
  obtain ⟨k, hk⟩ := orbit_residues_separate a ha (u := n + i) (v := n + i + 2) (hinc (by omega))
  have ek : n + i + 2 + k = n + i + k + 2 := by omega
  rw [ek] at hk
  have h01 := alternating k
  have h12 := alternating (k + 1)
  change a (n + i + k + 1) % 3 ≠ a (n + i + k + 2) % 3 at h12
  have h0 := havoid (n + i + k)
  have h1 := havoid (n + i + k + 1)
  have h2 := havoid (n + i + k + 2)
  omega
private theorem dynamics (x : ℕ) (hx : 0 < x) :
    StrictMono (fun i : ℕ => (fun y : ℕ => (4 * y + 2) / 3)^[i] x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have lb := g_iter_ge i x
  rw [Function.iterate_succ_apply']
  omega

private theorem nat_hit_of_tasks (h1 : H1) (h2 : H2) (x : ℕ) (hx : 0 < x) :
    ∃ k : ℕ, 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[k] x := by
  let g := (fun y : ℕ => (4 * y + 2) / 3)
  let a := fun i : ℕ => g^[i] x
  have ha (i : ℕ) : a (i + 1) = (4 * a i + 2) / 3 := Function.iterate_succ_apply' g i x
  have hi : StrictMono a := dynamics x hx
  by_contra hn
  have avoid (i : ℕ) : a i % 3 ≠ 0 := fun e => hn ⟨i, Nat.dvd_of_mod_eq_zero e⟩
  obtain ⟨b, hb⟩ := h1
  obtain ⟨c, hc⟩ := h2
  obtain ⟨j, hj, hclass⟩ := recurring_classes a ha hi avoid (b + c + 1)
  have large : j ≤ a j := hi.id_le j
  have found : ∃ k : ℕ, 3 ∣ g^[k] (a j) := by
    rcases hclass with h | h
    · exact hb (a j) (by omega) h
    · exact hc (a j) (by omega) h
  obtain ⟨k, hk⟩ := found
  apply hn
  refine ⟨k + j, ?_⟩
  change 3 ∣ g^[k + j] x
  simpa only [Function.iterate_add_apply] using hk

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083514.main := by
  intro h1 h2 n
  obtain ⟨j, hj⟩ := nat_hit_of_tasks h1 h2 (3 * n + 1) (by omega)
  exact reach _ j hj (by omega)
private theorem rational_at_iff (x j : ℕ) :
    (∃ m : ℤ, f^[j + 1] (x : ℚ) = (m : ℚ)) ↔ 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[j] x := by
  rw [iterate_f]
  let y := (fun y : ℕ => (4 * y + 2) / 3)^[j] x
  constructor
  · rintro ⟨m, hm⟩
    have he : ((4 * y : ℕ) : ℚ) = (m : ℚ) * 3 := (div_eq_iff (by norm_num)).mp hm
    have hi : 4 * (y : ℤ) = m * 3 := by exact_mod_cast he
    exact Nat.dvd_of_mod_eq_zero (show y % 3 = 0 by omega)
  · rintro ⟨c, hc⟩
    refine ⟨(4 * c : ℕ), ?_⟩
    rw [hc]
    push_cast
    ring
private theorem nat_hit_of_rational {x : ℕ}
    (h : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, f^[k] (x : ℚ) = (m : ℚ)) :
    ∃ j : ℕ, 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[j] x := by
  obtain ⟨k, hk, m, hm⟩ := h
  cases k with
  | zero => omega
  | succ j => exact ⟨j, (rational_at_iff x j).mp ⟨m, hm⟩⟩

/-- Starting the original conjecture only at 1 mod 3 loses no positive orbits. -/
theorem positive_hits_of_original
    (h : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
      f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m)
    (x : ℕ) (hx : 0 < x) : ∃ k : ℕ, 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[k] x := by
  let g := (fun y : ℕ => (4 * y + 2) / 3)
  let a := fun i : ℕ => g^[i] x
  have ha (i : ℕ) : a (i + 1) = (4 * a i + 2) / 3 := Function.iterate_succ_apply' g i x
  have hi : StrictMono a := dynamics x hx
  by_contra hn
  have avoid (i : ℕ) : a i % 3 ≠ 0 := fun e => hn ⟨i, Nat.dvd_of_mod_eq_zero e⟩
  have avoid1 (i : ℕ) : a i % 3 ≠ 1 := by
    intro he
    let n := a i / 3
    have eqn : 3 * n + 1 = a i := by dsimp [n]; omega
    obtain ⟨k, hk, m, hm, _⟩ := h n
    rw [eqn] at hm
    obtain ⟨j, hj⟩ := nat_hit_of_rational ⟨k, hk, m, hm⟩
    apply hn
    refine ⟨j + i, ?_⟩
    change 3 ∣ g^[j + i] x
    simpa only [Function.iterate_add_apply] using hj
  obtain ⟨j, hj⟩ := orbit_residues_separate a ha (u := 0) (v := 1) (hi (by decide))
  have := avoid (0 + j)
  have := avoid1 (0 + j)
  have := avoid (1 + j)
  have := avoid1 (1 + j)
  omega
/-- The original conjecture also implies both eventual congruence conditions. -/
theorem tasks_of_original (h : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
    f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m) : H1 ∧ H2 := by
  constructor <;> exact ⟨0, fun x hx _ => positive_hits_of_original h x hx⟩
/-- A whole run in residue 1 can be traversed in a single formula. -/
private theorem run_ones (k x q : ℕ) (h : x + 2 = 3^k * q) :
    (fun y : ℕ => (4 * y + 2) / 3)^[k] x + 2 = 4^k * q := by
  induction k generalizing x q with
  | zero => simpa using h
  | succ k ih =>
    have hd : x + 2 = 3 * (3^k * q) := by rw [h, pow_succ]; ring
    have hs : (4 * x + 2) / 3 + 2 = 3^k * (4 * q) := by
      rw [show 3^k * (4 * q) = 4 * (3^k * q) by ring]; omega
    rw [Function.iterate_succ_apply, ih _ _ hs, pow_succ]
    ring

/-- For x+2=3^h*q with q=2 mod 3, the first positive rational integer hit
occurs at exactly h+1. Taking x=2*3^h-2 gives every delay h+1 for h>0. -/
theorem exact_first_hit {x h q : ℕ} (hx : x + 2 = 3^h * q) (hq : q % 3 = 2) :
    (∃ m : ℤ, f^[h + 1] (x : ℚ) = (m : ℚ)) ∧
    ∀ j < h, ¬ ∃ m : ℤ, f^[j + 1] (x : ℚ) = (m : ℚ) := by
  constructor
  · apply (rational_at_iff x h).mpr
    have e := run_ones h x q hx
    have eqmod : (4^h * q) % 3 = 2 := by
      rw [Nat.mul_mod, Nat.pow_mod, hq]
      norm_num
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · intro j hj hit
    have hd := (rational_at_iff x j).mp hit
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ h by omega)
    have e : x + 2 = 3^j * (3 * (3^r * q)) := by rw [hx, hr, pow_add, pow_succ]; ring
    have ee := run_ones j x _ e
    have h3 : 3 ∣ 4^j * (3 * (3^r * q)) := ⟨4^j * (3^r * q), by ring⟩
    omega
/-- The full hit-time family in the OEIS index: if n+1 = 3^a(3b+2),
the waiting time is exactly a+2. For a=0 this is the OEIS formula. -/
theorem first_hit_by_index {n a b : ℕ} (hn : n + 1 = 3^a * (3 * b + 2)) :
    (∃ m : ℤ, f^[a + 2] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ)) ∧
    ∀ j < a + 1, ¬ ∃ m : ℤ, f^[j + 1] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) := by
  apply exact_first_hit (q := 3 * b + 2) (h := a + 1)
  · rw [pow_succ]
    nlinarith only [hn]
  · omega
/-- Integer ceilings for the signed Lagarias-Sloane map at r = 4/3. -/
private theorem ceiling_step_signed (z : ℤ) : ⌈(4 / 3 : ℚ) * (z : ℚ)⌉ = (fun z : ℤ => (4 * z + 2) / 3) z := by
  have h : 4 * z ≤ 3 * ((fun z : ℤ => (4 * z + 2) / 3) z) := by dsimp; omega
  have h' : 3 * ((fun z : ℤ => (4 * z + 2) / 3) z) < 4 * z + 3 := by dsimp; omega
  have hq : (4 : ℚ) * z ≤ 3 * ((fun z : ℤ => (4 * z + 2) / 3) z : ℚ) := by exact_mod_cast h
  have hq' : (3 : ℚ) * ((fun z : ℤ => (4 * z + 2) / 3) z : ℚ) < 4 * z + 3 := by exact_mod_cast h'
  apply Int.ceil_eq_iff.mpr
  constructor <;> linarith

private theorem ceiling_orbit_signed (z : ℤ) (j : ℕ) :
    ⌈f^[j] (z : ℚ)⌉ = (fun z : ℤ => (4 * z + 2) / 3)^[j] z := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    change ⌈(4 / 3 : ℚ) * (⌈f^[j] (z : ℚ)⌉ : ℚ)⌉ = (fun z : ℤ => (4 * z + 2) / 3) ((fun z : ℤ => (4 * z + 2) / 3)^[j] z)
    rw [ih]
    exact ceiling_step_signed _

private theorem rat_integral_iff (z : ℤ) :
    (∃ m : ℤ, (4 / 3 : ℚ) * z = (m : ℚ)) ↔ z % 3 = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    have hq : (4 : ℚ) * z = 3 * m := by linarith
    have hi : 4 * z = 3 * m := by exact_mod_cast hq
    omega
  · intro hz
    refine ⟨4 * (z / 3), ?_⟩
    have hi : z = 3 * (z / 3) := by omega
    have hq : (z : ℚ) = 3 * ((z / 3 : ℤ) : ℚ) := by exact_mod_cast hi
    push_cast
    linarith

private theorem signed_avoid_iff (z : ℤ) :
    z ∈ ({z : ℤ | ∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)} : Set ℤ) ↔ ∀ j : ℕ, ((fun z : ℤ => (4 * z + 2) / 3)^[j] z) % 3 ≠ 0 := by
  change (∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)) ↔ _
  constructor
  · intro h j hj
    obtain ⟨m, hm⟩ := (rat_integral_iff _).mpr hj
    apply h j m
    rwa [Function.iterate_succ_apply', f, ceiling_orbit_signed]
  · intro h j m hm
    rw [Function.iterate_succ_apply', f, ceiling_orbit_signed] at hm
    exact h j ((rat_integral_iff _).mp ⟨m, hm⟩)

private theorem cast_orbit (s j : ℕ) :
    (fun z : ℤ => (4 * z + 2) / 3)^[j] (s : ℤ) = (((fun y : ℕ => (4 * y + 2) / 3)^[j] s : ℕ) : ℤ) := by
  have cast_step (a : ℕ) : (fun z : ℤ => (4 * z + 2) / 3) (a : ℤ) = ((fun y : ℕ => (4 * y + 2) / 3) a : ℤ) := by
    simp [Int.natCast_ediv]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact cast_step _

private theorem reflect_exception (z : ℤ) (hz : z ∈ ({z : ℤ | ∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)} : Set ℤ)) : -3 - z ∈ ({z : ℤ | ∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)} : Set ℤ) := by
  have H := (signed_avoid_iff z).mp hz
  have step (a : ℤ) (ha : a % 3 ≠ 0) : (fun z : ℤ => (4 * z + 2) / 3) (-3 - a) = -3 - (fun z : ℤ => (4 * z + 2) / 3) a := by
    let q := a / 3
    have eqn : a = 3 * q + 1 ∨ a = 3 * q + 2 := by dsimp [q]; omega
    rcases eqn with e | e <;> rw [e] <;> dsimp <;> omega
  have mirror (j : ℕ) : (fun z : ℤ => (4 * z + 2) / 3)^[j] (-3 - z) = -3 - (fun z : ℤ => (4 * z + 2) / 3)^[j] z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact step _ (H j)
  apply (signed_avoid_iff _).mpr
  intro j
  rw [mirror]
  have hj := H j
  omega

private theorem fixed_exception (z : ℤ) (hstep : (fun z : ℤ => (4 * z + 2) / 3) z = z) (hmod : z % 3 ≠ 0) :
    z ∈ ({z : ℤ | ∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)} : Set ℤ) := by
  apply (signed_avoid_iff _).mpr
  intro j
  have h : (fun z : ℤ => (4 * z + 2) / 3)^[j] z = z := by
    induction j with
    | zero => rfl
    | succ j ih => rwa [Function.iterate_succ_apply', ih]
  rwa [h]

/-- Reflection across -3/2 accounts for all negative seeds. -/
theorem exceptions_eq_of_positive_hits
    (hits : ∀ s : ℕ, 0 < s → ∃ j : ℕ, 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[j] s) :
    ({z : ℤ | ∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)} : Set ℤ) = ({-1,-2} : Set ℤ) := by
  have noPos (z : ℤ) (hz : 0 < z) (he : z ∈ ({z : ℤ | ∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)} : Set ℤ)) : False := by
    obtain ⟨j, hj⟩ := hits z.toNat (by omega)
    have n := (signed_avoid_iff _).mp he j
    have heq : (z.toNat : ℤ) = z := by omega
    have C := cast_orbit z.toNat j
    rw [heq] at C
    rw [C] at n
    omega
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro he
    by_contra h
    have m := (signed_avoid_iff _).mp he 0
    simp only [Function.iterate_zero_apply] at m
    by_cases hp : 0 < z
    · exact noPos z hp he
    · exact noPos (-3 - z) (by omega) (reflect_exception z he)
  · rintro (rfl | rfl) <;> apply fixed_exception <;> decide

private theorem positive_hits_of_finite (hf : ({z : ℤ | ∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)} : Set ℤ).Finite) :
    ∀ s : ℕ, 0 < s → ∃ j : ℕ, 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[j] s := by
  obtain ⟨B, hB⟩ := hf.bddAbove
  intro s hs
  by_contra hn
  have exc (j : ℕ) : (fun z : ℤ => (4 * z + 2) / 3)^[j] (s : ℤ) ∈ ({z : ℤ | ∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)} : Set ℤ) := by
    apply (signed_avoid_iff _).mpr
    intro i
    rw [← Function.iterate_add_apply, cast_orbit]
    have hh (k : ℕ) : ((fun y : ℕ => (4 * y + 2) / 3)^[k] s) % 3 ≠ 0 := fun e => hn ⟨k, Nat.dvd_of_mod_eq_zero e⟩
    have H := hh (i + j)
    omega
  have grows (j : ℕ) : s + j ≤ (fun y : ℕ => (4 * y + 2) / 3)^[j] s := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      omega
  have upper := hB (exc B.toNat)
  rw [cast_orbit] at upper
  have lower := grows B.toNat
  omega
/-- Lagarias and Sloane, Approximate Squaring (2004), Conjecture 2 at r=4/3. -/
theorem original_iff_finite_exceptions :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
    f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m) ↔ ({z : ℤ | ∀ j : ℕ, ∀ m : ℤ, f^[j + 1] (z : ℚ) ≠ (m : ℚ)} : Set ℤ).Finite := by
  constructor
  · intro h
    rw [exceptions_eq_of_positive_hits (positive_hits_of_original h)]
    exact (Set.finite_singleton (-2 : ℤ)).insert (-1)
  · intro hf n
    obtain ⟨j, hj⟩ := positive_hits_of_finite hf (3 * n + 1) (by omega)
    exact reach _ _ hj (by omega)

end OMA.R_oeis_a083514_R3
