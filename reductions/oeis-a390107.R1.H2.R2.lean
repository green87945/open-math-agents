import OMAReductions.R_oeis_a390107_R1

/-! A prime-power window for A390107.

Write q = m(n-1)+1 and d=m-1. If q=p^e, 2 ≤ m ≤ n and d²<p,
then m*n=q+d and m*n²=q*n+n*d. For prefixes ending at or below
the q-place, multiplying the top remainder by m gives d² modulo
the prefix modulus, so that remainder cannot be smaller than d.
For higher prefixes the top has a nonzero q-place contribution;
the two low remainders compare in the same direction. Kummer then
implies coprimality. In particular, 2n−1 an odd prime power suffices.

The remaining even and odd inputs are separate sieve problems:
when n is odd, all candidate moduli are odd; when n is even,
odd m gives even candidate moduli and is impossible, since n always
divides the binomial coefficient. The same divisibility excludes m=1.
-/

namespace A390107PrimePower

private theorem noFactorOfChoose {p top bot : ℕ} (hp : p.Prime) (hb : bot ≤ top)
    (h : ∀ i : ℕ, 0 < i → bot % p^i ≤ top % p^i) : ¬ p ∣ top.choose bot := by
  let z := Nat.log p top + 1
  have hz : Nat.log p top < z := by dsimp [z]; omega
  intro bad
  have hv := hp.factorization_pos_of_dvd (Nat.choose_pos hb).ne' bad
  rw [Nat.factorization_choose hp hb hz, Finset.card_pos] at hv
  obtain ⟨i, hi⟩ := hv
  obtain ⟨hir, hc⟩ := Finset.mem_filter.mp hi
  have hip := (Finset.mem_Ico.mp hir).1
  let r := p^i
  have hr : 0 < r := pow_pos hp.pos _
  have hbot := Nat.mod_lt bot hr
  have htail := Nat.mod_lt (top-bot) hr
  have he := Nat.add_mod bot (top-bot) r
  rw [show bot+(top-bot)=top by omega] at he
  change r ≤ bot % r + (top-bot) % r at hc
  rw [Nat.mod_eq_sub_mod hc,
    Nat.mod_eq_of_lt (show bot%r+(top-bot)%r-r < r by omega)] at he
  have hs := h i hip
  change bot % r ≤ top % r at hs
  omega

theorem primePowerWitness {n m p e : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hp : p.Prime) (he : 0 < e) (hsize : (m - 1)^2 < p)
    (hpow : m*(n-1)+1 = p^e) :
    Nat.Coprime (m*(n-1)+1) ((m*n^2).choose (m*n)) := by
  let d := m-1
  let q := p^e
  have hd : m = d+1 := by dsimp [d]; omega
  have hdpos : 0 < d := by omega
  have hdp : d < p := by
    have hmul := Nat.mul_le_mul_left d (show 1 ≤ d by omega)
    change d^2 < p at hsize
    nlinarith only [hmul,hsize]
  have hq : 0 < q := pow_pos hp.pos _
  have hpq : p ≤ q := by
    change p ≤ p^e
    simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega))
  have hdq : d < q := hdp.trans_le hpq
  have hbot : m*n = d+q := by
    change m*(n-1)+1=q at hpow
    have en := congrArg (m*·) (show n=n-1+1 by omega)
    nlinarith only [en,hpow,hd]
  have htop : m*n^2 = n*d+q*n := by linear_combination n*hbot
  have htlow : n*d < q := by
    have hdn : d < n := by omega
    nlinarith only [hdn,congrArg (n*·) hd,hbot]
  have hle : m*n ≤ m*n^2 := by
    rw [hbot,htop]
    have h1 := Nat.mul_le_mul_left d (show 1 ≤ n by omega)
    have h2 := Nat.mul_le_mul_left q (show 1 ≤ n by omega)
    nlinarith only [h1,h2]
  have np : ¬ p ∣ n := by
    intro hpn
    have hb : p ∣ m*n := dvd_mul_of_dvd_right hpn m
    have hqp : p ∣ q := by
      obtain ⟨k,rfl⟩ : ∃ k, e=k+1 := ⟨e-1,by omega⟩
      exact (dvd_pow_self p (by simp))
    have hbd := Nat.dvd_sub hb hqp
    rw [hbot, Nat.add_sub_cancel] at hbd
    exact (not_le_of_gt hdp) (Nat.le_of_dvd hdpos hbd)
  have hgood : ¬ p ∣ (m*n^2).choose (m*n) := by
    apply noFactorOfChoose hp hle
    intro i hi
    let r := p^i
    have hr : 0 < r := pow_pos hp.pos _
    have hpr : p ≤ r := by
      change p ≤ p^i
      simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ i by omega))
    have hdr : d < r := hdp.trans_le hpr
    by_cases hie : i ≤ e
    · have hdiv : r ∣ q := pow_dvd_pow p hie
      obtain ⟨t,ht⟩ := hdiv
      rw [hbot,htop,ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hdr]
      rw [mul_assoc,Nat.add_mul_mod_self_left]
      by_contra! hc
      have hval : (m * ((n*d)%r)) % r = d^2 := by
        calc
          _ = (m*(n*d)) % r := by
            rw [Nat.mul_mod m ((n*d)%r), Nat.mod_mod]
            exact (Nat.mul_mod m (n*d) r).symm
          _ = ((d+r*t)*d)%r := by rw [←mul_assoc,hbot,ht]
          _ = d^2 := by
            rw [add_mul,mul_assoc,Nat.add_mul_mod_self_left,← pow_two d,
              Nat.mod_eq_of_lt (hsize.trans_le hpr)]
      have hsc := Nat.mul_le_mul_left m (show (n*d)%r ≤ d-1 by omega)
      have hdsub : d = (d-1)+1 := by omega
      have hu : m*((n*d)%r) < d^2 := by
        nlinarith only [hsc,hd,congrArg (m*·) hdsub]
      rw [Nat.mod_eq_of_lt (hu.trans (hsize.trans_le hpr))] at hval
      omega
    · let s := p^(i-e)
      have hs2 : 2 ≤ s := by
        have hps : p ≤ s := by
          change p ≤ p^(i-e)
          simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ i-e by omega))
        exact hp.two_le.trans hps
      have hrqs : r = q*s := by
        dsimp [r,q,s]
        rw [←pow_add,show e+(i-e)=i by omega]
      have hnd : d ≤ n*d := by
        simpa using Nat.mul_le_mul_right d (show 1 ≤ n by omega)
      have hns : 0 < n%s := by
        by_contra! hbad
        have hdiv := Nat.dvd_of_mod_eq_zero (show n%s=0 by omega)
        have hps : p ∣ s := by
          have j : 0 < i-e := by omega
          exact dvd_pow_self p j.ne'
        exact np (hps.trans hdiv)
      have hbotr : d+q < r := by
        have h2 := Nat.mul_le_mul_left q hs2
        rw [hrqs]
        nlinarith only [h2,hdq]
      have htrem : n*d+q*(n%s) < r := by
        have h0 := Nat.mod_lt n (show 0 < s by omega)
        have h1 := Nat.mul_le_mul_left q (show n%s+1 ≤ s by omega)
        rw [hrqs]
        nlinarith only [h1,htlow]
      rw [hbot,htop,Nat.mod_eq_of_lt hbotr]
      have hdec : n*d+q*n = (n*d+q*(n%s))+r*(n/s) := by
        rw [hrqs,mul_assoc,add_assoc,←mul_add]
        congr 2
        exact (Nat.mod_add_div n s).symm
      rw [hdec,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt htrem]
      have := Nat.mul_le_mul_left q (show 1 ≤ n%s by omega)
      omega
  rw [hpow, Nat.coprime_pow_left_iff he p _]
  exact hp.coprime_iff_not_dvd.mpr hgood

/-- Marking one of the selected objects gives a factor n. -/
theorem selfDvdChoose {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    n ∣ (m*n^2).choose (m*n) := by
  rw [show m*n^2 = n*(m*n) by ring, Nat.choose_mul_right (Nat.mul_ne_zero hm.ne' hn.ne')]
  exact dvd_mul_right _ _

/-- The first candidate cannot work for n > 1. -/
theorem notOneWitness {n : ℕ} (hn : 1 < n) : ¬ n.Coprime ((n^2).choose n) := by
  have hd := selfDvdChoose (m:=1) (by decide) (show 0 < n by omega)
  simp only [one_mul] at hd
  intro hc
  have hg := Nat.dvd_gcd (dvd_refl n) hd
  rw [hc.gcd_eq_one] at hg
  have h := Nat.dvd_one.mp hg
  omega

/-- In this infinite family, 2 is the smallest admissible positive m. -/
theorem twoWitness {n p e : ℕ} (hn : 1 < n) (hp : p.Prime) (hpodd : 2 < p)
    (he : 0 < e) (h : 2*(n-1)+1 = p^e) :
    (2*(n-1)+1).Coprime ((2*n^2).choose (2*n)) ∧ ¬ n.Coprime ((n^2).choose n) := by
  refine ⟨primePowerWitness (by decide) (by omega) hp he ?_ h, notOneWitness hn⟩
  norm_num
  omega

theorem notOddWitnessForEven {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (neven : n % 2 = 0) (modd : m % 2 = 1) :
    ¬ Nat.Coprime (m*(n-1)+1) ((m*n^2).choose (m*n)) := by
  intro hc
  have hd1 : 2 ∣ m*(n-1)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hn' : (n-1)%2=1 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hn', modd]
  have hd2 : 2 ∣ (m*n^2).choose (m*n) :=
    (Nat.dvd_of_mod_eq_zero neven).trans (selfDvdChoose hm hn)
  have hd := Nat.dvd_gcd hd1 hd2
  rw [hc.gcd_eq_one] at hd
  norm_num at hd

end A390107PrimePower

namespace OMA.R_oeis_a390107_R1_H2_R2

/-- Remaining even inputs. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → n % 2 = 0 → ¬ (∃ m p e : ℕ, 2 ≤ m ∧ m ≤ n ∧ m^2 ≤ 3*n+4 ∧ p.Prime ∧
      0 < e ∧ (m-1)^2 < p ∧ m*(n-1)+1 = p^e) →
  ∃ m : ℕ, 2 ≤ m ∧ m % 2 = 0 ∧ m^2 ≤ 3*n+4 ∧ Nat.Coprime (m*(n-1)+1) ((m*n^2).choose (m*n))

/-- Remaining odd inputs. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → n % 2 = 1 → ¬ (∃ m p e : ℕ, 2 ≤ m ∧ m ≤ n ∧ m^2 ≤ 3*n+4 ∧ p.Prime ∧
      0 < e ∧ (m-1)^2 < p ∧ m*(n-1)+1 = p^e) →
  ∃ m : ℕ, 2 ≤ m ∧ m^2 ≤ 3*n+4 ∧ Nat.Coprime (m*(n-1)+1) ((m*n^2).choose (m*n))

theorem main : H1 → H2 → OMA.R_oeis_a390107_R1.H2 := by
  intro evenCase oddCase n hn
  by_cases w : (∃ m p e : ℕ, 2 ≤ m ∧ m ≤ n ∧ m^2 ≤ 3*n+4 ∧ p.Prime ∧
      0 < e ∧ (m-1)^2 < p ∧ m*(n-1)+1 = p^e)
  · obtain ⟨m,p,e,hm,hmn,sz,hp,he,small,pow⟩ := w
    exact ⟨m,by omega,sz,A390107PrimePower.primePowerWitness hm hmn hp he small pow⟩
  · by_cases parity : n % 2 = 0
    · obtain ⟨m,hm,_,sz,hc⟩ := evenCase n hn parity w
      exact ⟨m,by omega,sz,hc⟩
    · obtain ⟨m,hm,sz,hc⟩ := oddCase n hn (by omega) w
      exact ⟨m,by omega,sz,hc⟩

end OMA.R_oeis_a390107_R1_H2_R2
