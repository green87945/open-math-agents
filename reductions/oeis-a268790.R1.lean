import OMAStatements.S_oeis_a268790
import Mathlib

-- OEIS A268790 (R. Israel). The four symmetric pairs already occur
-- in Israel's search on A073350. We prove two modular restrictions
-- and the converse construction with no loss of admissible centres.
-- Credit: @green87945
namespace OMA.R_oeis_a268790_R1
open OMA.S_oeis_a268790

def H1 : Prop := ∀ p : ℕ, p.Prime → 877 < p → p % 6 = 1 →
  ∃ a b : ℤ, a % 6 = 0 ∧ b % 6 = 0 ∧
    (a % 30 = 0 ∨ b % 30 = 0) ∧
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧
    a ≠ 2*b ∧ a ≠ -(2*b) ∧ b ≠ 2*a ∧ b ≠ -(2*a)) ∧
    ((p : ℤ) + a).toNat.Prime ∧ ((p : ℤ) - a).toNat.Prime ∧
    ((p : ℤ) + b).toNat.Prime ∧ ((p : ℤ) - b).toNat.Prime ∧
    ((p : ℤ) + a + b).toNat.Prime ∧ ((p : ℤ) - a - b).toNat.Prime ∧
    ((p : ℤ) + a - b).toNat.Prime ∧ ((p : ℤ) - a + b).toNat.Prime

def H2 : Prop := ∀ p : ℕ, p.Prime → 877 < p → p % 6 = 5 →
  ∃ a b : ℤ, a % 6 = 0 ∧ b % 6 = 0 ∧
    (a % 42 = 0 ∨ b % 42 = 0 ∨ (a + b) % 42 = 0 ∨ (a - b) % 42 = 0) ∧
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧
    a ≠ 2*b ∧ a ≠ -(2*b) ∧ b ≠ 2*a ∧ b ≠ -(2*a)) ∧
    ((p : ℤ) + a).toNat.Prime ∧ ((p : ℤ) - a).toNat.Prime ∧
    ((p : ℤ) + b).toNat.Prime ∧ ((p : ℤ) - b).toNat.Prime ∧
    ((p : ℤ) + a + b).toNat.Prime ∧ ((p : ℤ) - a - b).toNat.Prime ∧
    ((p : ℤ) + a - b).toNat.Prime ∧ ((p : ℤ) - a + b).toNat.Prime

-- A multiple of q which is prime must equal q.
lemma avoid (z : ℤ) (hz : z.toNat.Prime) (q : ℕ) (hq : 1 < q) :
    z % q ≠ 0 ∨ z = q := by
  have pos := hz.pos
  have eq : (z.toNat : ℤ) = z := by omega
  by_cases h : z % q = 0
  · have di : (q : ℤ) ∣ (z.toNat : ℤ) := by
      rw [eq]
      exact Int.dvd_of_emod_eq_zero h
    have d : q ∣ z.toNat := by exact_mod_cast di
    have := (Nat.dvd_prime hz).mp d
    omega
  · exact .inl h

lemma class6 (p : ℕ) (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have e := avoid (p : ℤ) (by simpa using hp) 2 (by decide)
  have f := avoid (p : ℤ) (by simpa using hp) 3 (by decide)
  omega

lemma mod_zero (q : ℕ) (z : ℤ) :
    (z : ZMod q) = 0 ↔ z % q = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

lemma grid3 (x y z : ZMod 3) (h : x ≠ 0) (h' : y ≠ 0) :
    (x+y = 0 ∨ x-y = 0) ∧
    (x+z = 0 ∨ x-z = 0 ∨ x+y+z = 0 ∨ x-y-z = 0) := by
  revert x y z
  decide +kernel

lemma extract (p : ℕ) (M : Fin 3 → Fin 3 → ℕ) (h : IsPrimeMagic M (3*p)) :
    let a : ℤ := (M 0 0 : ℤ) - p
    let b : ℤ := (M 0 2 : ℤ) - p
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧
    a ≠ 2*b ∧ a ≠ -(2*b) ∧ b ≠ 2*a ∧ b ≠ -(2*a)) ∧ ((p : ℤ) + a).toNat.Prime ∧ ((p : ℤ) - a).toNat.Prime ∧
    ((p : ℤ) + b).toNat.Prime ∧ ((p : ℤ) - b).toNat.Prime ∧
    ((p : ℤ) + a + b).toNat.Prime ∧ ((p : ℤ) - a - b).toNat.Prime ∧
    ((p : ℤ) + a - b).toNat.Prime ∧ ((p : ℤ) - a + b).toNat.Prime := by
  intro a b
  obtain ⟨inj, pr, row, col, diag, anti⟩ := h
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  have c0 := col 0
  have c1 := col 1
  have c2 := col 2
  simp [Fin.sum_univ_three, Fin.rev] at r0 r1 r2 c0 c1 c2 diag anti
  have different (i j k l : Fin 3) (hij : (i, j) ≠ (k, l)) : M i j ≠ M k l :=
    fun he => hij (inj he)
  have ea : a = (M 0 0 : ℤ) - p := rfl
  have eb : b = (M 0 2 : ℤ) - p := rfl
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := different 0 0 1 1 (by decide)
      omega
    · have := different 0 2 1 1 (by decide)
      omega
    · have := different 0 0 0 2 (by decide)
      omega
    · have := different 0 0 2 0 (by decide)
      omega
    · have := different 0 2 1 2 (by decide)
      omega
    · have := different 0 2 0 1 (by decide)
      omega
    · have := different 0 0 1 0 (by decide)
      omega
    · have := different 0 0 0 1 (by decide)
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have eqn : ((p : ℤ) + a).toNat = M 0 0 := by omega
      rw [eqn]
      exact pr _ _
    · have eqn : ((p : ℤ) - a).toNat = M 2 2 := by omega
      rw [eqn]
      exact pr _ _
    · have eqn : ((p : ℤ) + b).toNat = M 0 2 := by omega
      rw [eqn]
      exact pr _ _
    · have eqn : ((p : ℤ) - b).toNat = M 2 0 := by omega
      rw [eqn]
      exact pr _ _
    · have eqn : ((p : ℤ) + a + b).toNat = M 2 1 := by omega
      rw [eqn]
      exact pr _ _
    · have eqn : ((p : ℤ) - a - b).toNat = M 0 1 := by omega
      rw [eqn]
      exact pr _ _
    · have eqn : ((p : ℤ) + a - b).toNat = M 1 2 := by omega
      rw [eqn]
      exact pr _ _
    · have eqn : ((p : ℤ) - a + b).toNat = M 1 0 := by omega
      rw [eqn]
      exact pr _ _

-- Any two signed offsets satisfying the eight primality and
-- noncollision conditions give the required square.
set_option maxHeartbeats 3000000 in
lemma assemble (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hd : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧
    a ≠ 2*b ∧ a ≠ -(2*b) ∧ b ≠ 2*a ∧ b ≠ -(2*a))
    (hs : ((p : ℤ) + a).toNat.Prime ∧ ((p : ℤ) - a).toNat.Prime ∧
    ((p : ℤ) + b).toNat.Prime ∧ ((p : ℤ) - b).toNat.Prime ∧
    ((p : ℤ) + a + b).toNat.Prime ∧ ((p : ℤ) - a - b).toNat.Prime ∧
    ((p : ℤ) + a - b).toNat.Prime ∧ ((p : ℤ) - a + b).toNat.Prime) :
    ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3 * p) := by
  let u : ℤ := p
  let M : Fin 3 → Fin 3 → ℕ :=
    !![(u+a).toNat, (u-a-b).toNat, (u+b).toNat;
       (u-a+b).toNat, p, (u+a-b).toNat;
       (u-b).toNat, (u+a+b).toNat, (u-a).toNat]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have pr : ∀ i j, (M i j).Prime := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M, u] <;> assumption
  have l0 := h4.pos
  have l1 := h5.pos
  have l2 := h6.pos
  have l3 := h7.pos
  have bnd0 : 0 < (p : ℤ) + a + b := by omega
  have bnd1 : 0 < (p : ℤ) - a - b := by omega
  have bnd2 : 0 < (p : ℤ) + a - b := by omega
  have bnd3 : 0 < (p : ℤ) - a + b := by omega
  clear l0 l1 l2 l3 h0 h1 h2 h3 h4 h5 h6 h7 hp
  refine ⟨M, ?_, pr, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a0, b0, ab, anb, a2, an2, b2, bn2⟩ := hd
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [M, u] at h ⊢ <;> omega
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three, M, u] <;> omega
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_three, M, u] <;> omega
  · simp [Fin.sum_univ_three, M, u]
    omega
  · simp [Fin.sum_univ_three, M, u, Fin.rev]
    omega

set_option maxHeartbeats 1200000 in
lemma both_six (p : ℕ) (hc : p % 6 = 1 ∨ p % 6 = 5) (a b : ℤ)
    (hd : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧
    a ≠ 2*b ∧ a ≠ -(2*b) ∧ b ≠ 2*a ∧ b ≠ -(2*a))
    (hs : ((p : ℤ) + a).toNat.Prime ∧ ((p : ℤ) - a).toNat.Prime ∧
    ((p : ℤ) + b).toNat.Prime ∧ ((p : ℤ) - b).toNat.Prime ∧
    ((p : ℤ) + a + b).toNat.Prime ∧ ((p : ℤ) - a - b).toNat.Prime ∧
    ((p : ℤ) + a - b).toNat.Prime ∧ ((p : ℤ) - a + b).toNat.Prime) : a % 6 = 0 ∧ b % 6 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hs
  obtain ⟨a0, b0, ab, anb, a2, an2, b2, bn2⟩ := hd
  have aeven : a % 2 = 0 := by
    have e := avoid _ h0 2 (by decide)
    have f := avoid _ h1 2 (by decide)
    omega
  have beven : b % 2 = 0 := by
    have e := avoid _ h2 2 (by decide)
    have f := avoid _ h3 2 (by decide)
    omega
  have v0 := avoid _ h0 3 (by decide)
  have v1 := avoid _ h1 3 (by decide)
  have v2 := avoid _ h2 3 (by decide)
  have v3 := avoid _ h3 3 (by decide)
  have v4 := avoid _ h4 3 (by decide)
  have v5 := avoid _ h5 3 (by decide)
  have pc : (p : ℤ) % 3 ≠ 0 := by omega
  have hit (y z : ℤ) (hy : y % 3 ≠ 0) :
      (((p : ℤ)+y) % 3 = 0 ∨ ((p : ℤ)-y) % 3 = 0) ∧
      (((p : ℤ)+z) % 3 = 0 ∨ ((p : ℤ)-z) % 3 = 0 ∨
       ((p : ℤ)+y+z) % 3 = 0 ∨ ((p : ℤ)-y-z) % 3 = 0) := by
    have h := grid3 ((p : ℤ) : ZMod 3) (y : ZMod 3) (z : ZMod 3)
    simp only [← Int.cast_add, ← Int.cast_sub, ne_eq, mod_zero] at h
    exact h pc hy
  have a3 : a % 3 = 0 := by
    by_contra ha
    obtain ⟨f, g⟩ := hit a b ha
    rcases f with f | f <;> rcases g with g | g | g | g <;> omega
  have b3 : b % 3 = 0 := by
    by_contra hb
    obtain ⟨f, g⟩ := hit b a hb
    rw [show (p : ℤ)+b+a = p+a+b by ring, show (p : ℤ)-b-a = p-a-b by ring] at g
    rcases f with f | f <;> rcases g with g | g | g | g <;> omega
  omega

-- A grid missing zero modulo 5 has a vanishing step.
lemma grid5 (x a b : ZMod 5) (hx : x ≠ 0)
    (h : x + a ≠ 0 ∧ x - a ≠ 0 ∧ x + b ≠ 0 ∧ x - b ≠ 0 ∧ 
      x + a + b ≠ 0 ∧ x - a - b ≠ 0 ∧ x + a - b ≠ 0 ∧ x - a + b ≠ 0) :
    a = 0 ∨ b = 0 := by
  revert x a b
  decide +kernel

lemma filter5 (p : ℕ) (hp : p.Prime) (hc : p % 6 = 1)
    (a b : ℤ) (ha : a % 6 = 0) (hb : b % 6 = 0)
    (hs : ((p : ℤ) + a).toNat.Prime ∧ ((p : ℤ) - a).toNat.Prime ∧
    ((p : ℤ) + b).toNat.Prime ∧ ((p : ℤ) - b).toNat.Prime ∧
    ((p : ℤ) + a + b).toNat.Prime ∧ ((p : ℤ) - a - b).toNat.Prime ∧
    ((p : ℤ) + a - b).toNat.Prime ∧ ((p : ℤ) - a + b).toNat.Prime) :
    a % 30 = 0 ∨ b % 30 = 0 := by
  have avoidQ (z : ℤ) (hz : z.toNat.Prime) (he : z % 6 = 1) : z % 5 ≠ 0 := by
    have h := avoid _ hz 5 (by decide)
    omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have h := grid5 ((p : ℤ) : ZMod 5) (a : ZMod 5) (b : ZMod 5)
  simp only [← Int.cast_add, ← Int.cast_sub, ne_eq, mod_zero] at h
  have f := h (avoidQ p (by simpa using hp) (by omega))
    ⟨avoidQ _ h0 (by omega),
     avoidQ _ h1 (by omega),
     avoidQ _ h2 (by omega),
     avoidQ _ h3 (by omega),
     avoidQ _ h4 (by omega),
     avoidQ _ h5 (by omega),
     avoidQ _ h6 (by omega),
     avoidQ _ h7 (by omega)⟩
  omega

-- A grid missing zero modulo 7 has a vanishing step or diagonal difference.
lemma grid7 (x a b : ZMod 7) (hx : x ≠ 0)
    (h : x + a ≠ 0 ∧ x - a ≠ 0 ∧ x + b ≠ 0 ∧ x - b ≠ 0 ∧ 
      x + a + b ≠ 0 ∧ x - a - b ≠ 0 ∧ x + a - b ≠ 0 ∧ x - a + b ≠ 0) :
    a = 0 ∨ b = 0 ∨ a + b = 0 ∨ a - b = 0 := by
  revert x a b
  decide +kernel

lemma filter7 (p : ℕ) (hp : p.Prime) (hc : p % 6 = 5)
    (a b : ℤ) (ha : a % 6 = 0) (hb : b % 6 = 0)
    (hs : ((p : ℤ) + a).toNat.Prime ∧ ((p : ℤ) - a).toNat.Prime ∧
    ((p : ℤ) + b).toNat.Prime ∧ ((p : ℤ) - b).toNat.Prime ∧
    ((p : ℤ) + a + b).toNat.Prime ∧ ((p : ℤ) - a - b).toNat.Prime ∧
    ((p : ℤ) + a - b).toNat.Prime ∧ ((p : ℤ) - a + b).toNat.Prime) :
    a % 42 = 0 ∨ b % 42 = 0 ∨ (a + b) % 42 = 0 ∨ (a - b) % 42 = 0 := by
  have avoidQ (z : ℤ) (hz : z.toNat.Prime) (he : z % 6 = 5) : z % 7 ≠ 0 := by
    have h := avoid _ hz 7 (by decide)
    omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have h := grid7 ((p : ℤ) : ZMod 7) (a : ZMod 7) (b : ZMod 7)
  simp only [← Int.cast_add, ← Int.cast_sub, ne_eq, mod_zero] at h
  have f := h (avoidQ p (by simpa using hp) (by omega))
    ⟨avoidQ _ h0 (by omega),
     avoidQ _ h1 (by omega),
     avoidQ _ h2 (by omega),
     avoidQ _ h3 (by omega),
     avoidQ _ h4 (by omega),
     avoidQ _ h5 (by omega),
     avoidQ _ h6 (by omega),
     avoidQ _ h7 (by omega)⟩
  omega

-- Necessity as well as sufficiency: the search loses no centres.
lemma necessary (p : ℕ) (hp : p.Prime) (hgt : 3 < p)
    (M : Fin 3 → Fin 3 → ℕ) (h : IsPrimeMagic M (3*p)) :
    ∃ a b : ℤ, a % 6 = 0 ∧ b % 6 = 0 ∧
    ((p % 6 = 1 → a % 30 = 0 ∨ b % 30 = 0) ∧
     (p % 6 = 5 → a % 42 = 0 ∨ b % 42 = 0 ∨ (a + b) % 42 = 0 ∨ (a - b) % 42 = 0)) ∧
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧
    a ≠ 2*b ∧ a ≠ -(2*b) ∧ b ≠ 2*a ∧ b ≠ -(2*a)) ∧
    ((p : ℤ) + a).toNat.Prime ∧ ((p : ℤ) - a).toNat.Prime ∧
    ((p : ℤ) + b).toNat.Prime ∧ ((p : ℤ) - b).toNat.Prime ∧
    ((p : ℤ) + a + b).toNat.Prime ∧ ((p : ℤ) - a - b).toNat.Prime ∧
    ((p : ℤ) + a - b).toNat.Prime ∧ ((p : ℤ) - a + b).toNat.Prime := by
  let a : ℤ := (M 0 0 : ℤ) - p
  let b : ℤ := (M 0 2 : ℤ) - p
  obtain ⟨hd, hs⟩ := extract p M h
  obtain ⟨ha, hb⟩ := both_six p (class6 p hp hgt) a b hd hs
  exact ⟨a, b, ha, hb, ⟨fun hc => filter5 p hp hc a b ha hb hs,
    fun hc => filter7 p hp hc a b ha hb hs⟩, hd, hs⟩

-- The strict cutoff is necessary. A small sieve gives a superset
-- of the possible signed offsets, then we exclude all grid pairs.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma boundary : ¬ ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3 * 859) := by
  let ds : List ℤ := [48, 108, 132, 150, 228, 258, 312, 372, 420, 438,
      462, 522, 588, 630, 708, 720, 750, 762, 798, 840,
      -48, -108, -132, -150, -228, -258, -312, -372, -420, -438,
      -462, -522, -588, -630, -708, -720, -750, -762, -798, -840]
  let qs : List ℕ := [5,7,11,13,17,19,23,29,31,37,41]
  have sieve : ∀ i : Fin 287, let d : ℤ := 6*((i.val : ℤ)-143)
      d ≠ 0 → 1 < 859+d → 1 < 859-d →
      (∀ q ∈ qs, 1 < q → ((859+d) % q ≠ 0 ∨ 859+d = q) ∧
        ((859-d) % q ≠ 0 ∨ 859-d = q)) → d ∈ ds := by
    unfold ds qs
    decide +kernel
  have reject : ∀ a ∈ ds, ∀ b ∈ ds, a+b ∈ ds → a-b ∈ ds →
      a = 2*b ∨ a = -(2*b) ∨ b = 2*a ∨ b = -(2*a) := by
    unfold ds
    decide +kernel
  have mem (d : ℤ) (hd : d % 6 = 0) (hn : d ≠ 0)
      (h : (859+d).toNat.Prime) (g : (859-d).toNat.Prime) : d ∈ ds := by
    have l := h.one_lt
    have r := g.one_lt
    let i : Fin 287 := ⟨(d/6+143).toNat, by omega⟩
    have hi : 6*((i.val : ℤ)-143) = d := by dsimp [i]; omega
    have s := sieve i
    rw [hi] at s
    exact s hn (by omega) (by omega) (fun q _ hq => ⟨avoid _ h q hq, avoid _ g q hq⟩)
  rintro ⟨M, hm⟩
  obtain ⟨a, b, ha, hb, _, hd, hs⟩ := necessary 859 (by norm_num) (by decide) M hm
  obtain ⟨a0, b0, ab, anb, a2, an2, b2, bn2⟩ := hd
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have s := mem (a+b) (by omega) (by omega) (by simpa [add_assoc] using h4)
    (by simpa [sub_sub] using h5)
  have t := mem (a-b) (by omega) (by omega) (by simpa [add_sub_assoc] using h6)
    (by rw [show (859 : ℤ)-(a-b) = 859-a+b by ring]; exact h7)
  have := reject a (mem a ha a0 h0 h1) b (mem b hb b0 h2 h3) s t
  omega

-- The first two centres above the obstruction, one in each class.
lemma centre863 : ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3 * 863) := by
  apply assemble 863 (by norm_num) 66 570 (by decide)
  norm_num

lemma centre877 : ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3 * 877) := by
  apply assemble 877 (by norm_num) 90 504 (by decide)
  norm_num

lemma first_centres (p : ℕ) (hp : p.Prime) (hlo : 859 < p) (hhi : p ≤ 877) :
    ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3 * p) := by
  have cases_p : p = 863 ∨ p = 877 := by
    interval_cases p <;> norm_num at *
  rcases cases_p with rfl | rfl
  · exact centre863
  · exact centre877

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268790.main := by
  intro h1 h2 p hp hgt
  by_cases hi : 877 < p
  swap
  · exact first_centres p hp hgt (by omega)
  rcases class6 p hp (by omega) with hc | hc
  · obtain ⟨a, b, _, _, _, hd, hs⟩ := h1 p hp hi hc
    exact assemble p hp a b hd hs
  · obtain ⟨a, b, _, _, _, hd, hs⟩ := h2 p hp hi hc
    exact assemble p hp a b hd hs

end OMA.R_oeis_a268790_R1
