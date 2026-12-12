import OMAReductions.R_oeis_a384537_R1_H3_R1

/-!
The three-digit equation forces b near P² or larger for P = p^((a-1)/2).
The two-digit equation then puts the scaled discriminant between adjacent
squares. For p = 2 and a ≥ 7 we use squares of multiples of four.
-/
namespace DavisThree

private theorem between {X Y k : ℤ} (hk : 0 < k) (hx : k ∣ X) (hy : k ∣ Y)
    (lo : Y^2 < X^2) (hi : X^2 < (Y+k)^2) : False := by
  have yp : 0 ≤ Y := by
    obtain ⟨y, rfl⟩ := hy
    by_contra! h
    have : y ≤ -1 := by
      by_contra! hh
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg k)]
  have lt : Y < |X| := by
    by_contra! h
    nlinarith [sq_abs X, abs_nonneg X]
  obtain ⟨u, hu⟩ := dvd_sub (show k ∣ |X| by simpa using hx) hy
  have hu1 : 1 ≤ u := by
    by_contra! h
    nlinarith
  have : Y+k ≤ |X| := by nlinarith
  nlinarith [sq_abs X]

set_option maxHeartbeats 800000 in
private theorem gap {p P a c q t k : ℤ} (hp : 2 ≤ p) (hP : 2 ≤ P) (ht : P = p*t)
    (ha : 3 ≤ a) (hc : a < c) (hPc : P^2 ≤ c) (hk : 1 ≤ k)
    (hk4 : k ∣ 4) (hkt : k ∣ t)
    (bound : 16*p^2 + a^3*P^2 + 2*p*c ≤ 2*k*p^2*P*c)
    (eq : p*P^2*q^2 = p*c^4+a*c^3+q*c+2) : False := by
  let C := a^2*t
  have hc0 : 0 < c := by omega
  have ht0 : 0 < t := by nlinarith
  have hC : 0 < C := by unfold C; positivity
  have hCC : C ≤ a*P*c := calc
    _ = a*t*a := by unfold C; ring
    _ ≤ a*P*c := by gcongr; nlinarith
  let X := 4*(2*p*P^2*q-c)
  let Y := 8*p*P*c^2+4*a*P*c-C
  have ident : X^2 - Y^2 = 16*c^2+128*p*P^2+8*a*P*c*C-C^2 := by
    dsimp [X,Y,C]
    linear_combination 64*p*P^2*eq - 16*a^2*P*c^2*ht
  have hx : k ∣ X := dvd_mul_of_dvd_left hk4 _
  have hy : k ∣ Y := by
    rw [show Y = 4*(2*p*P*c^2+a*P*c)-a^2*t by unfold Y C; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hk4 _) (dvd_mul_of_dvd_right hkt _)
  apply between (by omega : 0 < k) hx hy
  · have := mul_le_mul_of_nonneg_right hCC hC.le
    nlinarith only [this, ident, sq_pos_of_pos hC, sq_nonneg c, show 0 ≤ p*P^2 by positivity]
  have aux : 16*p + a*P*C + 2*c ≤ 2*k*p*P*c := by
    apply le_of_mul_le_mul_left _ (show 0 < p by omega)
    have e : p*(a*P*C) = a^3*P^2 := by unfold C; rw [ht]; ring
    linarith only [e,bound]
  have hi : X^2-Y^2 ≤ 16*k*p*P*c^2 := by
    linarith only [ident, mul_le_mul_of_nonneg_right aux hc0.le,
      mul_le_mul_of_nonneg_left hPc (show 0 ≤ p by omega), sq_nonneg C]
  have := mul_le_mul_of_nonneg_left hCC (show 0 ≤ k by omega)
  unfold Y at *
  nlinarith only [hi, this, sq_pos_of_pos (show 0 < k by omega), show 0 ≤ k*C by positivity]

set_option maxHeartbeats 600000 in
private theorem sizes {p P a b c q : ℕ} (hp : 2 ≤ p) (hP : 3 ≤ P)
    (ha : a ≤ P) (hb : a < b) (hb2 : 2 < b) (hbc : b < c)
    (hqb : b^2 ≤ q) (hbq : q < b^3) (hcq : q < c^2)
    (eb : p*P^2*q^2 = ((p*b+a)*b^3+q)*b+2)
    (ec : p*P^2*q^2 = ((p*c+a)*c^2+q)*c+2) :
    P^2 ≤ c ∧ (8 ≤ P → 2*P^2 ≤ c) := by
  have bl : p*P^2 ≤ p*b+a := by
    by_contra! h
    have h1 : (p*b+a+1)*(b^2)^2 ≤ p*P^2*q^2 := by gcongr; omega
    have h2 := Nat.mul_le_mul_right b (show q+1 ≤ b^3 by omega)
    linarith only [eb,h1,h2,hb2]
  have hpb : 2*P^2 ≤ 2*b+P := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left p h]
  have hmain : p*P^2*(b^2)^2 < (p+1)*c^4 := calc
    _ ≤ p*P^2*q^2 := by gcongr
    _ < _ := by
      rw [ec]
      linarith only [Nat.mul_le_mul_right (c^3) (show a+1 ≤ c by omega),
        Nat.mul_le_mul_right c (show q+1 ≤ c^2 by omega),show 2 < c by omega]
  have scaled : 2*P^2*b^4 < 3*c^4 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p by omega)
    linarith only [hmain,Nat.mul_le_mul_right (c^4) hp]
  have step (k : ℕ) (hk : 2*k^2 ≤ P) : k*P^2 ≤ c := by
    by_contra! h
    have h1 : 4*P^2 ≤ 5*b := by nlinarith
    have h2 := Nat.pow_le_pow_left h1 4
    have h3 := Nat.pow_le_pow_left h.le 4
    have h4 := Nat.pow_le_pow_left hk 2
    have h5 : 3*k^4*P^8 ≤ 2*P^2*b^4 := by
      linarith only [Nat.mul_le_mul_right (P^8) h4, Nat.mul_le_mul_left (P^2) h2,
        Nat.zero_le (P^10)]
    linarith only [h3,h5,scaled]
  exact ⟨by simpa using step 1 (by omega), step 2⟩

private theorem growth (i : ℕ) :
    (3+2*i)^3 + 24 ≤ 18*3^(i+1) ∧ (7+2*i)^3 ≤ 48*2^(i+3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨u,v⟩ := ih
    constructor
    · rw [pow_succ 3 (i+1)]
      linarith [show (3+2*(i+1))^3+24 ≤ 3*((3+2*i)^3+24) by ring_nf; omega]
    · rw [show i+1+3=i+3+1 by omega, pow_succ 2 (i+3)]
      cases i with
      | zero => decide
      | succ j => linarith [show (7+2*(j+1+1))^3 ≤ 2*(7+2*(j+1))^3 by ring_nf; omega]

private theorem largePrime {p a P c : ℕ} (hp : 3 ≤ p) (hP : 3 ≤ P)
    (hc : P^2 ≤ c) (hg : a^3+24 ≤ 18*P) :
    16*p^2 + a^3*P^2 + 2*p*c ≤ 2*1*p^2*P*c := by
  have coeff : a^3 + 2*p + 2*p^2 ≤ 2*p^2*P := by
    linarith only [Nat.mul_le_mul_right (a^3) (show 9 ≤ p^2 by nlinarith),
      Nat.mul_le_mul_left (p^2) hg, show 3*p ≤ p^2 by nlinarith]
  linarith only [Nat.mul_le_mul_right c coeff, Nat.mul_le_mul_left (a^3) hc,
    Nat.mul_le_mul_left (p^2) (show 8 ≤ c by nlinarith)]

private def rhs (a c : ℕ) := 2*c^4+a*c^3+2

/-- A trial lower endpoint. Its accuracy is checked on the finite range below. -/
private def lower (a c : ℕ) :=
  let P := 2^((a-1)/2)
  let r := (4*P*c^2+a*P*c+c)/(2*2^a)
  if 2^a*r^2 < rhs a c+r*c then r else r-1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem small :
    ∀ c : Fin 128, ∀ a : Fin 6, (a.val = 3 ∨ a.val = 5) → a.val+2 ≤ c.val →
      let d := lower a.val c.val
      2^a.val*d^2 < rhs a.val c.val+d*c.val ∧
      rhs a.val c.val+(d+1)*c.val < 2^a.val*(d+1)^2 := by
  decide +kernel

private theorem smallTwo {a c q : ℕ} (ha : a = 3 ∨ a = 5) (hc : c < 128)
    (hac : a+2 ≤ c) (hq : c ≤ q) (e : 2^a*q^2 = rhs a c+q*c) : False := by
  let d := lower a c
  have H : 2^a*d^2 < rhs a c+d*c ∧ rhs a c+(d+1)*c < 2^a*(d+1)^2 :=
    small ⟨c,hc⟩ ⟨a,by omega⟩ ha hac
  have h : c ≤ 2^a*q := hq.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rcases le_or_gt q d with le | lt
  · have u : c ≤ 2^a*(d+q) := h.trans (by gcongr; omega)
    have m := mul_le_mul_of_nonneg_right
      (show (c:ℤ) ≤ (2:ℤ)^a*(d+q) by exact_mod_cast u)
      (show 0 ≤ (d:ℤ)-q by omega)
    zify at e H
    linarith only [H.1,e,m]
  · have u : c ≤ 2^a*(d+1+q) := h.trans (by gcongr; omega)
    have m := mul_le_mul_of_nonneg_right
      (show (c:ℤ) ≤ (2:ℤ)^a*(d+1+q) by exact_mod_cast u)
      (show 0 ≤ (q:ℤ)-(d+1) by omega)
    zify at e H
    linarith only [H.2,e,m]

set_option maxHeartbeats 1000000 in
theorem solve : OMA.R_oeis_a384537_R1_H3_R1.H2 := by
  intro p q a b c hp _ _ ha ho _ _ _ hab hbq hqb hbc hcq hqc eb ec
  have hp2 := hp.two_le
  let i := (a-3)/2
  let t := p^i
  let P := p*t
  have hi : a = 3+2*i := by unfold i; omega
  have hP : P = p^(i+1) := by unfold P t; rw [pow_succ']
  have hpP : p ≤ P := Nat.le_mul_of_pos_right _ (by unfold t; positivity)
  have he : p^a = p*P^2 := by
    conv => lhs; rw [hi]
    rw [hP, ← pow_mul, ← pow_succ']
    congr 1
    omega
  rw [he] at eb ec
  have E : p*P^2*q^2 = p*c^4+a*c^3+q*c+2 := by rw [ec]; ring
  have applyGap (k : ℕ) (hk : 1 ≤ k) (hk4 : k ∣ 4) (hkt : k ∣ t) (hPc : P^2 ≤ c)
      (bound : 16*p^2 + a^3*P^2 + 2*p*c ≤ 2*k*p^2*P*c) : False := by
    exact gap (p := p) (P := P) (a := a) (c := c) (q := q) (t := t) (k := k)
      (by omega) (by omega) (by simp [P]) (by omega) (by omega) (by exact_mod_cast hPc)
      (by omega) (by exact_mod_cast hk4) (by exact_mod_cast hkt) (by exact_mod_cast bound)
      (by exact_mod_cast E)
  by_cases h3 : 3 ≤ p
  · have hg : a^3+24 ≤ 18*P := by
      rw [hi,hP]
      exact (growth i).1.trans (by gcongr)
    have haP : a ≤ P := by
      have : 18*a ≤ a^3+27 := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ha
        rw [hj]
        ring_nf
        omega
      omega
    have hc := (sizes hp2 (by omega) haP hab (by omega) hbc hbq hqb hqc eb ec).1
    exact applyGap 1 le_rfl (one_dvd _) (one_dvd _) hc (largePrime h3 (by omega) hc hg)
  have pp : p = 2 := by omega
  by_cases ha7 : 7 ≤ a
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    have hg : a^3 ≤ 48*P := by
      rw [hP,pp,show i+1=j+3 by omega,show a=7+2*j by omega]
      exact (growth j).2
    have h8 : 8 ≤ P := by
      rw [hP,pp]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ i+1 by omega)
    have haP : a ≤ P := by
      have u : 48*a ≤ a^3 := by
        have := Nat.mul_le_mul_right a (show 48 ≤ a^2 by nlinarith)
        linarith
      omega
    obtain ⟨hc, hc'⟩ := sizes hp2 (by omega) haP hab (by omega) hbc hbq hqb hqc eb ec
    have ht : 4 ∣ t := by
      unfold t
      rw [pp]
      exact pow_dvd_pow 2 (show 2 ≤ i by omega)
    apply applyGap 4 (by decide) (dvd_refl _) ht hc
    rw [pp]
    linarith only [Nat.mul_le_mul_right (P^2) hg, Nat.mul_le_mul_left P (hc' h8),
      Nat.mul_le_mul_right c h8,show 8 ≤ c by nlinarith]
  have hs : a = 3 ∨ a = 5 := by omega
  by_cases h : c < 128
  · apply smallTwo hs h (by omega) hcq
    rw [← he] at ec
    rw [pp] at ec
    unfold rhs
    rw [ec]
    ring
  have hP' : P = 2 ∨ P = 4 := by
    rw [hP,pp]
    rcases (show i = 0 ∨ i = 1 by omega) with hh|hh <;> rw [hh] <;> decide
  apply applyGap 1 le_rfl (one_dvd _) (one_dvd _) (by rcases hP' with hu|hu <;> rw [hu] <;> omega)
  rw [pp]
  rcases hs with hh|hh <;> rcases hP' with h|h <;> rw [hh,h] <;> omega
end DavisThree

theorem OMA.solution : OMA.R_oeis_a384537_R1_H3_R1.H2 := DavisThree.solve
