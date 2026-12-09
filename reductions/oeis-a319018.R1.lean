import OMAStatements.S_oeis_a319018
import Mathlib.Tactic

/-!
The outer right edge is an exact Rule 90 cellular automaton. In two
identical dyadic jumps the middle contribution is included twice and
cancels under exclusive-or, leaving the two endpoints. Rotation and
reflection give all eight predicted points. Every birth follows a
newly born knight neighbor, hence its parity is the parity of elapsed
time. Only the two parity classes strictly inside the square remain.
-/

namespace OMA.R_oeis_a319018_R1
open OMA.S_oeis_a319018

theorem bounds (t : ℕ) (p : Cell) (hp : p ∈ onCells (t+1)) :
    -(2*(t:ℤ)) ≤ p.1 ∧ p.1 ≤ 2*(t:ℤ) ∧
    -(2*(t:ℤ)) ≤ p.2 ∧ p.2 ≤ 2*(t:ℤ) := by
  induction t generalizing p with
  | zero =>
    have q : p = (0,0) := by simpa [onCells] using hp
    subst p
    norm_num
  | succ t ih =>
    rw [onCells] at hp
    rcases hp with hp | hp
    · have b := ih p hp
      push_cast; omega
    · obtain ⟨q,⟨hq,hn⟩,_⟩ := hp
      have b := ih q hq
      rcases hn with ⟨hn1,hn2⟩|⟨hn1,hn2⟩
      all_goals simp only [Int.natAbs_eq_iff] at hn1 hn2
      all_goals push_cast; omega

theorem right_candidates {t : ℕ} {y : ℤ} {p : Cell} (hp : p ∈ onCells (t+1))
    (h : knightNeighbors (2*((t:ℤ)+1), y) p) :
    p = (2*(t:ℤ),y-1) ∨ p = (2*(t:ℤ),y+1) := by
  have b := bounds t p hp
  rcases p with ⟨x,z⟩
  simp only [knightNeighbors, Int.natAbs_eq_iff, Prod.mk.injEq] at *
  omega

theorem basic_step (t : ℕ) (y : ℤ) :
    ((2*((t+1:ℕ):ℤ),y) ∈ onCells (t+1+1)) ↔
      Xor ((2*(t:ℤ),y-1) ∈ onCells (t+1))
           ((2*(t:ℤ),y+1) ∈ onCells (t+1)) := by
  let l : Cell := (2*(t:ℤ),y-1)
  let r : Cell := (2*(t:ℤ),y+1)
  let a : Cell := (2*((t:ℤ)+1),y)
  have hL : knightNeighbors a l := by
    unfold knightNeighbors a l
    have e : 2*((t:ℤ)+1)-2*t=2 := by ring
    simp [e,show y-(y-1)=1 by omega]
  have hR : knightNeighbors a r := by
    unfold knightNeighbors a r
    have e : 2*((t:ℤ)+1)-2*t=2 := by ring
    simp [e,show y-(y+1) = -1 by omega]
  have neq : l ≠ r := by simp [l,r]; omega
  have prev : ¬ a ∈ onCells (t+1) := by
    intro h; have := (bounds t a h).2.1
    dsimp [a] at this; omega
  have candidates {p : Cell} (hp : p ∈ onCells (t+1))
      (hn : knightNeighbors a p) : p = l ∨ p = r := right_candidates hp hn
  push_cast
  change a ∈ onCells (t+1+1) ↔ Xor (l ∈ onCells (t+1)) (r ∈ onCells (t+1))
  rw [onCells,Set.mem_union,or_iff_right prev,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p,⟨hp,hn⟩,uniq⟩
    rcases candidates hp hn with rfl|rfl
    · have hnot : r ∉ onCells (t+1) := fun hr => neq (uniq r ⟨hr,hR⟩).symm
      exact Or.inl ⟨hp,hnot⟩
    · have hnot : l ∉ onCells (t+1) := fun hl => neq (uniq l ⟨hl,hL⟩)
      exact Or.inr ⟨hp,hnot⟩
  · rintro (⟨hl,hr⟩|⟨hr,hl⟩)
    · refine ⟨l,⟨hl,hL⟩,?_⟩
      rintro p ⟨hp,hn⟩
      rcases candidates hp hn with eq|eq
      · exact eq
      · exact False.elim (hr (eq ▸ hp))
    · refine ⟨r,⟨hr,hR⟩,?_⟩
      rintro p ⟨hp,hn⟩
      rcases candidates hp hn with eq|eq
      · exact False.elim (hl (eq ▸ hp))
      · exact eq

theorem dyadic_shift (k t : ℕ) (y : ℤ) :
    ((2*((t+2^k:ℕ):ℤ),y) ∈ onCells (t+2^k+1)) ↔ Xor (((2*(t:ℤ),y-2^k) ∈ onCells (t+1))) (((2*(t:ℤ),y+2^k) ∈ onCells (t+1))) := by
  induction k generalizing t y with
  | zero =>
    simpa only [pow_zero, Nat.cast_one] using basic_step t y
  | succ k ih =>
    have nt : t + 2^(k+1) = (t+2^k)+2^k := by rw [pow_succ]; omega
    rw [nt,ih,ih t,ih t]
    have e1 : y-(2:ℤ)^k+(2:ℤ)^k=y := by ring
    have e2 : y+(2:ℤ)^k-(2:ℤ)^k=y := by ring
    have e3 : y-(2:ℤ)^k-(2:ℤ)^k=y-(2:ℤ)^(k+1) := by ring
    have e4 : y+(2:ℤ)^k+(2:ℤ)^k=y+(2:ℤ)^(k+1) := by ring
    rw [e1,e2,e3,e4]
    simp only [xor_def]
    tauto

theorem strip_pow (k : ℕ) (y : ℤ) :
    ((2*((2^k:ℕ):ℤ),y) ∈ onCells (2^k+1)) ↔ (y = (2:ℤ)^k ∨ y = -(2:ℤ)^k) := by
  have h := dyadic_shift k 0 y
  simp only [Nat.zero_add, Nat.cast_zero, mul_zero] at h
  rw [h]
  have z (u : ℤ) : (0,u) ∈ onCells 1 ↔ u=0 := by simp [onCells]
  rw [z,z]
  have hp : (0:ℤ) < 2^k := by positivity
  unfold Xor
  omega


theorem invariant (e : Cell ≃ Cell) (h0 : e (0,0) = (0,0))
    (hn : ∀ x y, knightNeighbors (e x) (e y) ↔ knightNeighbors x y) :
    ∀ n (p : Cell), e p ∈ onCells n ↔ p ∈ onCells n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [onCells]
  | one =>
    intro p
    simp only [onCells, Set.mem_singleton_iff]
    exact ⟨fun h => e.injective (h.trans h0.symm),fun h => h ▸ h0⟩
  | more n _ ih =>
    intro p
    rw [onCells,Set.mem_union,Set.mem_union,ih p]
    apply or_congr_right
    exact (e.existsUnique_congr (fun q => by
      simp only [ih q,hn p q])).symm

theorem flipX_mem (n : ℕ) (x y : ℤ) :
    (-x,y) ∈ onCells n ↔ (x,y) ∈ onCells n := by
  let e : Cell ≃ Cell := {
    toFun := fun p => (-p.1,p.2)
    invFun := fun p => (-p.1,p.2)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }
  refine invariant e (by simp [e]) ?_ n (x,y)
  intro p q
  have dx : -p.1-(-q.1) = -(p.1-q.1) := by ring
  change knightNeighbors (-p.1,p.2) (-q.1,q.2) ↔ knightNeighbors p q
  simp only [knightNeighbors,dx,Int.natAbs_neg]

theorem swap_mem (n : ℕ) (x y : ℤ) :
    (y,x) ∈ onCells n ↔ (x,y) ∈ onCells n := by
  let e : Cell ≃ Cell := Equiv.prodComm ℤ ℤ
  refine invariant e rfl ?_ n (x,y)
  intro p q
  simp [e,knightNeighbors, and_comm, or_comm]

theorem monotone (t : ℕ) : onCells t ⊆ onCells (t+1) := by
  cases t with
  | zero => simp [onCells]
  | succ t =>
    rw [onCells]
    exact Set.subset_union_left

theorem newly_has_new_parent {t : ℕ} {p : Cell} (hp : p ∈ onCells (t+1+1) \ onCells (t+1)) :
    ∃ q : Cell, q ∈ onCells (t+1) \ onCells t ∧ knightNeighbors p q := by
  have hnew := hp.1
  rw [onCells,Set.mem_union,or_iff_right hp.2] at hnew
  obtain ⟨q,⟨hq,hn⟩,unique⟩ := hnew
  refine ⟨q,⟨hq,?_⟩,hn⟩
  intro before
  have uniq : ∃! r, r ∈ onCells t ∧ knightNeighbors p r := by
    refine ⟨q,⟨before,hn⟩,?_⟩
    rintro r ⟨hr,hnr⟩
    exact unique r ⟨monotone t hr,hnr⟩
  cases t with
  | zero => simp [onCells] at before
  | succ t =>
    apply hp.2
    rw [onCells]
    exact Or.inr uniq

theorem birth_mod_two (t : ℕ) (p : Cell) (hp : p ∈ onCells (t+1) \ onCells t) :
    (p.1+p.2) % 2 = (t:ℤ) % 2 := by
  induction t generalizing p with
  | zero =>
    have h : p = (0,0) := by simpa [onCells] using hp.1
    subst p
    norm_num
  | succ t ih =>
    obtain ⟨q,hq,hn⟩ := newly_has_new_parent hp
    have he := ih q hq
    rcases hn with ⟨hx,hy⟩|⟨hx,hy⟩ <;> simp only [Int.natAbs_eq_iff] at hx hy
    all_goals push_cast; omega


theorem expected_iff (k : ℕ) (x y : ℤ) :
    ((y=2*x ∨ y= -2*x ∨ x=2*y ∨ x= -2*y) ∧ x^2+y^2=5*4^k) ↔
    (((x=2*(2:ℤ)^k ∨ x= -(2*(2:ℤ)^k)) ∧ (y=2^k ∨ y= -(2:ℤ)^k)) ∨
    ((y=2*(2:ℤ)^k ∨ y= -(2*(2:ℤ)^k)) ∧ (x=2^k ∨ x= -(2:ℤ)^k))) := by
  have h4 : (4:ℤ)^k = ((2:ℤ)^k)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [h4]
  constructor
  · rintro ⟨l,h⟩
    rcases l with l|l|l|l
    · have sq : x^2=((2:ℤ)^k)^2 := by rw [l] at h; nlinarith
      have sign := sq_eq_sq_iff_eq_or_eq_neg.mp sq
      omega
    · have sq : x^2=((2:ℤ)^k)^2 := by rw [l] at h; nlinarith
      have sign := sq_eq_sq_iff_eq_or_eq_neg.mp sq
      omega
    · have sq : y^2=((2:ℤ)^k)^2 := by rw [l] at h; nlinarith
      have sign := sq_eq_sq_iff_eq_or_eq_neg.mp sq
      omega
    · have sq : y^2=((2:ℤ)^k)^2 := by rw [l] at h; nlinarith
      have sign := sq_eq_sq_iff_eq_or_eq_neg.mp sq
      omega
  · intro h
    refine ⟨by omega,?_⟩
    rcases h with ⟨hx,hy⟩|⟨hy,hx⟩ <;> rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] <;> ring

theorem right_boundary (k : ℕ) (y : ℤ) :
    (2*(2:ℤ)^k,y) ∈ onCells (2^k+1) ↔ (y=(2:ℤ)^k ∨ y= -(2:ℤ)^k) := by
  simpa using strip_pow k y

theorem all_boundary (k : ℕ) (x y : ℤ) :
    (x=2*(2:ℤ)^k ∨ x= -(2*(2:ℤ)^k) ∨
      y=2*(2:ℤ)^k ∨ y= -(2*(2:ℤ)^k)) →
    ((x,y) ∈ onCells (2^k+1) ↔
      ((y=2*x ∨ y= -2*x ∨ x=2*y ∨ x= -2*y) ∧ x^2+y^2=5*4^k)) := by
  have pos : (0:ℤ) < 2^k := by positivity
  intro h
  rw [expected_iff]
  rcases h with h|h|h|h
  · rw [h,right_boundary]
    omega
  · rw [h,flipX_mem,right_boundary]
    omega
  · rw [h,← swap_mem (2^k+1) x (2*(2:ℤ)^k),right_boundary]
    omega
  · rw [h,← swap_mem (2^k+1) x (-(2*(2:ℤ)^k)),flipX_mem,right_boundary]
    omega

theorem boundary_not_earlier (k : ℕ) (x y : ℤ)
    (h : x=2*(2:ℤ)^k ∨ x= -(2*(2:ℤ)^k) ∨
      y=2*(2:ℤ)^k ∨ y= -(2*(2:ℤ)^k)) :
    (x,y) ∉ onCells (2^k) := by
  intro member
  obtain ⟨t,ht⟩ : ∃ t : ℕ, 2^k=t+1 := ⟨2^k-1,by
    have hh : 0 < (2:ℕ)^k := by positivity
    omega⟩
  rw [ht] at member
  have b := bounds t (x,y) member
  have hc : (2:ℤ)^k = (t:ℤ)+1 := by exact_mod_cast ht
  dsimp at b
  omega

theorem first_new (x y : ℤ) (h : (x,y) ∈ onCells 2 \ onCells 1) :
    (y=2*x ∨ y= -2*x ∨ x=2*y ∨ x= -2*y) ∧ x^2+y^2=5 := by
  have h' := h.1
  rw [onCells,Set.mem_union,or_iff_right h.2] at h'
  obtain ⟨p,⟨hp,hn⟩,_⟩ := h'
  have he : p=(0,0) := by simpa [onCells] using hp
  subst p
  rcases hn with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [Int.natAbs_eq_iff] at h1 h2
  all_goals
    refine ⟨by omega,?_⟩
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2] <;> norm_num

def H1 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ x y : ℤ,
    -(2*(2:ℤ)^k) < x → x < 2*(2:ℤ)^k →
    -(2*(2:ℤ)^k) < y → y < 2*(2:ℤ)^k →
    x % 2 = 0 → y % 2 = 0 →
    (x,y) ∉ onCells (2^k+1) \ onCells (2^k)

def H2 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ x y : ℤ,
    -(2*(2:ℤ)^k) < x → x < 2*(2:ℤ)^k →
    -(2*(2:ℤ)^k) < y → y < 2*(2:ℤ)^k →
    x % 2 = 1 → y % 2 = 1 →
    (x,y) ∉ onCells (2^k+1) \ onCells (2^k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319018.main := by
  intro evenInterior oddInterior k
  ext p
  obtain ⟨x,y⟩ := p
  change (x,y) ∈ onCells (2^k+1) \ onCells (2^k) ↔
    ((y=2*x ∨ y= -2*x ∨ x=2*y ∨ x= -2*y) ∧ x^2+y^2=5*4^k)
  constructor
  · intro hn
    by_cases b : x=2*(2:ℤ)^k ∨ x= -(2*(2:ℤ)^k) ∨
          y=2*(2:ℤ)^k ∨ y= -(2*(2:ℤ)^k)
    · exact (all_boundary k x y b).mp hn.1
    · cases k with
      | zero => simpa using first_new x y (by simpa using hn)
      | succ k =>
        have hm := bounds (2^(k+1)) (x,y) hn.1
        push_cast at hm
        have hmod := birth_mod_two (2^(k+1)) (x,y) hn
        push_cast at hmod
        have h0 : (2:ℤ)^(k+1)%2=0 := by simp [pow_succ]
        have loX : -(2*(2:ℤ)^(k+1)) < x := by omega
        have hiX : x < 2*(2:ℤ)^(k+1) := by omega
        have loY : -(2*(2:ℤ)^(k+1)) < y := by omega
        have hiY : y < 2*(2:ℤ)^(k+1) := by omega
        by_cases hex : x%2=0
        · exact False.elim (evenInterior (k+1) (by omega) x y loX hiX loY hiY hex (by omega) hn)
        · exact False.elim (oddInterior (k+1) (by omega) x y loX hiX loY hiY (by omega) (by omega) hn)
  · intro hex
    have hh := (expected_iff k x y).mp hex
    have b : x=2*(2:ℤ)^k ∨ x= -(2*(2:ℤ)^k) ∨
          y=2*(2:ℤ)^k ∨ y= -(2*(2:ℤ)^k) := by tauto
    exact ⟨(all_boundary k x y b).mpr hex,boundary_not_earlier k x y b⟩

end OMA.R_oeis_a319018_R1
