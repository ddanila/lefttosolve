import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
Digit lifting for the two-edge quartics of OEIS A230030.
The Newton polygon argument in README.md supplies the initial residues.
-/
namespace A230030

def Good (x : ℤ) := ∀ n : ℕ, x / 5^n % 5 ≤ 1

structure SquareDigits (b c d e t : ℤ) : Prop where
  s1 : Good (2*b)
  s2 : Good (b*b + 2*c)
  s3 : Good (2*b*c + 2*t*d)
  s4 : Good (c*c + 2*t*b*d + 2*t*t*e)
  s5 : Good (2*c*d + 2*t*b*e)
  s6 : Good (d*d + 2*c*e)
  s7 : Good (2*d*e)
  s8 : Good (e*e)

private lemma digit {x p : ℤ} (h : Good x) {n : ℕ} (hp : p = 5^n)
    (r u v : ℤ) (hx : x = r + p*(u + 5*v)) : (r / p + u) % 5 ≤ 1 := by
  have hn := h n
  have pos : 0 < p := hp.symm ▸ pow_pos (by decide : (0:ℤ) < 5) n
  rw [← hp, hx, Int.add_mul_ediv_left _ _ (ne_of_gt pos)] at hn
  omega

private lemma residues (b : ℤ) : ∃ x y : ℤ, 0 ≤ x ∧ x < 5 ∧ b = x + 5*y :=
  ⟨b%5,b/5,by omega,by omega,(Int.emod_add_mul_ediv _ _).symm⟩

private lemma gap (b c d e t : ℤ)
    (h : SquareDigits (3+5*b) (-4+5*c) (3+5*d) (1+5*e) (25*t)) : False := by
  have h1 := digit h.s1 (n:=1) (p:=5) rfl 6 (2*b) 0 (by ring)
  have h2 := digit h.s2 (n:=1) (p:=5) rfl 1 (6*b+2*c) (b*b) (by ring)
  have h3 := digit h.s3 (n:=1) (p:=5) rfl (-24) (-8*b+6*c)
    (2*b*c+2*t*(3+5*d)) (by ring)
  have h4 := digit h.s4 (n:=1) (p:=5) rfl 16 (-8*c)
    (c*c+2*t*(3+5*b)*(3+5*d)+50*t*t*(1+5*e)) (by ring)
  obtain ⟨x,y,hx,hx5,rfl⟩ := residues b
  obtain ⟨z,w,hz,hz5,rfl⟩ := residues c
  interval_cases x <;> interval_cases z <;> omega

private lemma small (n : ℕ) (p : ℤ) (hp : p = 5^(n+1)) :
    1 / p = 0 ∧ ((6 / p = 1 ∧ 156 / p = 31) ∨
    (6 / p = 0 ∧ (156 / p = 6 ∨ 156 / p = 1 ∨ 156 / p = 0))) := by
  subst p
  match n with
  | 0 | 1 | 2 => decide
  | k+3 =>
    have h' : (625:ℤ) ≤ 5^(k+3+1) :=
      pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 5) (show 4 ≤ k+3+1 by omega)
    exact ⟨Int.ediv_eq_zero_of_lt (by decide) (by omega), Or.inr
      ⟨Int.ediv_eq_zero_of_lt (by decide) (by omega), Or.inr (Or.inr
      (Int.ediv_eq_zero_of_lt (by decide) (by omega)))⟩⟩

set_option maxHeartbeats 1500000 in
private lemma step (b c d e p : ℤ) (n : ℕ) (hp : p = 5^(n+1))
    (h : SquareDigits (3+p*b) (-4+p*c) (3+p*d) (1+p*e) 5) :
    5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d ∧ 5 ∣ e := by
  obtain ⟨q,hq⟩ : 5 ∣ p := ⟨5^n, by rw [hp, pow_succ]; ring⟩
  have h1 := digit h.s1 hp 6 (2*b) 0 (by ring)
  have h2 := digit h.s2 hp 1 (6*b+2*c) (q*b*b) (by rw [hq]; ring)
  have h3 := digit h.s3 hp 6 (-8*b+6*c) (2*q*b*c+2*d) (by rw [hq]; ring)
  have h4 := digit h.s4 hp 156 (-8*c)
    (q*c*c+2*(3*b+3*d+p*b*d)+10*e) (by rw [hq]; ring)
  have h5 := digit h.s5 hp 6 (-8*d+6*c)
    (2*q*c*d+2*(b+3*e+p*b*e)) (by rw [hq]; ring)
  have h6 := digit h.s6 hp 1 (6*d+2*c-8*e) (q*(d*d+2*c*e)) (by rw [hq]; ring)
  have h7 := digit h.s7 hp 6 (2*d+6*e) (2*q*d*e) (by rw [hq]; ring)
  have h8 := digit h.s8 hp 1 (2*e) (q*e*e) (by rw [hq]; ring)
  obtain ⟨hu,hs⟩ := small n p hp
  have hl : 5 ∣ b ∧ 5 ∣ c := by
    clear h5 h6 h7 h8
    obtain ⟨x,y,hx,hx5,rfl⟩ := residues b
    obtain ⟨z,w,hz,hz5,rfl⟩ := residues c
    interval_cases x <;> interval_cases z <;> omega
  refine ⟨hl.1,hl.2,?_⟩
  clear h1 h2 h3 h4
  obtain ⟨w,rfl⟩ := hl.2
  obtain ⟨x,y,hx,hx5,rfl⟩ := residues d
  obtain ⟨z,v,hz,hz5,rfl⟩ := residues e
  interval_cases x <;> interval_cases z <;> omega

private lemma vanish (z : ℤ) (h : ∀ n : ℕ, (5:ℤ)^(n+1) ∣ z) : z = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h z.natAbs)
  rw [Int.natAbs_pow]
  exact lt_trans Nat.lt_two_pow_self (by
    have := Nat.pow_le_pow_left (by decide : 2 ≤ (5:ℤ).natAbs) z.natAbs
    rw [pow_succ]
    have hpos : 0 < (5:ℤ).natAbs ^ z.natAbs := pow_pos (by decide) _
    change (2:ℕ)^z.natAbs < (5:ℤ).natAbs ^ z.natAbs * 5
    omega)

/-- The normalized two-edge quartic has exactly the coefficients of Radcliffe's
family. No height bound on the integer coefficients is needed. -/
theorem rigidity (b c d e : ℤ) (k : ℕ)
    (h : SquareDigits b c d e (5^(k+1)))
    (hb : 5 ∣ b-3) (hc : 5 ∣ c+4) (hd : 5 ∣ d-3) (he : 5 ∣ e-1) :
    k = 0 ∧ b = 3 ∧ c = -4 ∧ d = 3 ∧ e = 1 := by
  cases k with
  | succ k =>
    obtain ⟨B,hB⟩ := hb
    obtain ⟨C,hC⟩ := hc
    obtain ⟨D,hD⟩ := hd
    obtain ⟨E,hE⟩ := he
    exfalso
    apply gap B C D E (5^k)
    rwa [show 3+5*B = b by omega, show -4+5*C = c by omega,
      show 3+5*D = d by omega, show 1+5*E = e by omega,
      show 25*5^k = (5:ℤ)^(k+1+1) by rw [pow_succ,pow_succ]; ring]
  | zero =>
    have lifts (n : ℕ) : (5:ℤ)^(n+1) ∣ b-3 ∧ (5:ℤ)^(n+1) ∣ c+4 ∧
        (5:ℤ)^(n+1) ∣ d-3 ∧ (5:ℤ)^(n+1) ∣ e-1 := by
      induction n with
      | zero => exact ⟨hb,hc,hd,he⟩
      | succ n ih =>
        obtain ⟨⟨B,hB⟩,⟨C,hC⟩,⟨D,hD⟩,⟨E,hE⟩⟩ := ih
        let p : ℤ := 5^(n+1)
        have hs : SquareDigits (3+p*B) (-4+p*C) (3+p*D) (1+p*E) 5 := by
          unfold p
          rw [show 3+5^(n+1)*B = b by omega, show -4+5^(n+1)*C = c by omega,
            show 3+5^(n+1)*D = d by omega, show 1+5^(n+1)*E = e by omega]
          exact h
        obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩ := step B C D E p n rfl hs
        rw [hB,hC,hD,hE,hx,hy,hz,hw,pow_succ _ (n+1)]
        exact ⟨⟨x,(mul_assoc _ _ _).symm⟩,⟨y,(mul_assoc _ _ _).symm⟩,
          ⟨z,(mul_assoc _ _ _).symm⟩,⟨w,(mul_assoc _ _ _).symm⟩⟩
    have h1 := vanish (b-3) fun n => (lifts n).1
    have h2 := vanish (c+4) fun n => (lifts n).2.1
    have h3 := vanish (d-3) fun n => (lifts n).2.2.1
    have h4 := vanish (e-1) fun n => (lifts n).2.2.2
    omega

/- Finite residue calculations for the lower Newton polygon. -/
private def ok (x : ℕ) : Prop := x % 5 ≤ 1

set_option maxHeartbeats 1500000 in
theorem edge : ∀ b c d e : Fin 5, e.val ≠ 0 →
    ok (2*b.val) → ok (b.val^2+2*c.val) → ok (2*b.val*c.val+2*d.val) →
    ok (c.val^2+2*b.val*d.val+2*e.val) → ok (2*c.val*d.val+2*b.val*e.val) →
    ok (d.val^2+2*c.val*e.val) → ok (2*d.val*e.val) → ok (e.val^2) →
    b.val = 0 ∧ c.val = 3 ∧ d.val = 0 ∧ e.val = 1 := by
  unfold ok
  decide +kernel

theorem shortEdge : ∀ b c : Fin 5, c.val ≠ 0 →
    ok (2*b.val) → ok (b.val^2+2*c.val) → ok (2*b.val*c.val) → ok (c.val^2) →
    b.val = 3 ∧ c.val = 1 := by
  unfold ok
  decide +kernel

theorem oddTerms : ∀ b d : Fin 5, ok (2*b.val) → ok (2*d.val) →
    ok (6*b.val+2*d.val) → ok (6*d.val+2*b.val) → b.val = 0 ∧ d.val = 0 := by
  unfold ok
  decide +kernel

theorem flat : ∀ r s : Fin 5, ok (1+2*r.val) → ok (2*s.val) →
    ok (1+2*r.val+6*s.val) → ok (2+6*r.val+2*s.val) → False := by
  unfold ok
  decide +kernel

#print axioms rigidity
#print axioms edge
#print axioms shortEdge
#print axioms oddTerms
#print axioms flat

end A230030
