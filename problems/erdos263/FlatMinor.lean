import HankelTarget

/-! Arithmetic constraints on adjacent minors of exact seed windows. -/
namespace FlatMinor263
open HankelOrbit263 HankelRank263 Triples263

def H (Y : ℕ → ℕ) (i : ℕ) : ℤ :=
  (Y i:ℤ)*Y (i+2)-(Y (i+1):ℤ)^2

lemma cast (Y : ℕ → ℕ) (i : ℕ) : (H Y i:ℝ) = minor (lift Y) i := by
  simp [H,minor,lift]

lemma regular {x y z b c : ℕ} (p : pair b c x y z) (ne : y ≠ x)
    (lo : 7*x ≤ 8*y) (hi : 8*y ≤ 9*x) : x*z ≠ y^2 := by
  intro eq
  have pos := Nat.gcd_pos_of_pos_left y p.1
  let d := Nat.gcd x y
  let u := x/d
  let v := y/d
  have a : d*u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have f : d*v = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  obtain ⟨w,r⟩ := SignedSeed263.row p
  have cp : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd pos
  have dv : u ∣ v^2 := by
    refine ⟨w,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pos pos)
    change d*d*v^2 = d*d*(u*w)
    calc
      _ = (d*v)^2 := by ring
      _ = (d*u)*(d*w) := by rw [a,f,← r,eq]
      _ = _ := by ring
  have h := (cp.pow_right 2).eq_one_of_dvd dv
  rw [h,mul_one] at a
  change 0 < d at pos
  have vv : v = 1 := by
    by_contra no
    rcases show v = 0 ∨ 2 ≤ v by have := Nat.zero_le v; omega with h|h
    · rw [h,mul_zero] at f; omega
    · have := Nat.mul_le_mul_left d h; omega
  rw [vv,mul_one] at f
  omega

theorem geometric {h : ℕ → ℤ} {L : ℕ}
    (pos : ∀ i ≤ L+1, h i ≠ 0)
    (flat : ∀ i < L, h i*h (i+2) = h (i+1)^2)
    (s : (h 0).natAbs < 2^L) (t : (h (L+1)).natAbs < 2^L) :
    ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ ∀ i ≤ L, h (i+1) = r*h i := by
  have prop (i : ℕ) (l : i ≤ L) : h 0*h (i+1) = h 1*h i := by
    induction i with
    | zero => ring
    | succ i ih =>
      apply mul_left_cancel₀ (pos i (by omega))
      linear_combination h 0 * flat i l + h (i+1)*ih (by omega)
  let a := (h 0).natAbs
  let b := (h 1).natAbs
  have ap : 0 < a := Int.natAbs_pos.mpr (pos 0 (by omega))
  have bp : 0 < b := Int.natAbs_pos.mpr (pos 1 (by omega))
  let d := a.gcd b
  let u := a/d
  let v := b/d
  have f : d*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have g : d*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have dp : 0 < d := Nat.gcd_pos_of_pos_left b ap
  have cp : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd dp
  have e (i : ℕ) (l : i ≤ L+1) : u^i*(h i).natAbs = v^i*a := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have q := congrArg Int.natAbs (prop i (by omega))
      rw [Int.natAbs_mul,Int.natAbs_mul] at q
      change a*_ = b*_ at q
      rw [← f,← g,mul_assoc,mul_assoc] at q
      have z := Nat.eq_of_mul_eq_mul_left dp q
      rw [pow_succ,pow_succ,mul_assoc,z,mul_left_comm,ih (by omega)]
      ring
  have w := e (L+1) le_rfl
  have small (z M : ℕ) (p : 0 < M) (lt : M < 2^L) (dvd : z^(L+1) ∣ M) : z < 2 := by
    by_contra! h2
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ L)).trans
      ((Nat.pow_le_pow_left h2 _).trans (Nat.le_of_dvd p dvd)))
  have l := small u a ap s ((cp.pow _ _).dvd_of_dvd_mul_left (dvd_of_mul_right_eq _ w))
  have m := small v _ (Int.natAbs_pos.mpr (pos (L+1) le_rfl)) t
    ((cp.symm.pow _ _).dvd_of_dvd_mul_left (dvd_of_mul_right_eq _ w.symm))
  have eq : a = b := by
    have hu : u ≠ 0 := by intro h; rw [h,mul_zero] at f; omega
    have hv : v ≠ 0 := by intro h; rw [h,mul_zero] at g; omega
    rw [show u = 1 by have := Nat.zero_le u; omega,mul_one] at f
    rw [show v = 1 by have := Nat.zero_le v; omega,mul_one] at g
    omega
  unfold a b at eq
  rcases show h 1 = h 0 ∨ h 1 = -h 0 by omega with he|he
  · refine ⟨1,Or.inl rfl,fun i hi => ?_⟩
    rw [one_mul]; exact mul_left_cancel₀ (pos 0 (by omega)) (by rw [prop i hi,he])
  · refine ⟨-1,Or.inr rfl,fun i hi => ?_⟩
    apply mul_left_cancel₀ (pos 0 (by omega))
    rw [prop i hi,he]; ring

#print axioms regular
#print axioms geometric
end FlatMinor263
