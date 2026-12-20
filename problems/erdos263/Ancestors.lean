import Mathlib

/-! Integer ancestors of the terminal value -e force a constant tail
in the reverse direction, for every fixed upper bound on the rises. -/
namespace Ancestors263

theorem noPositive (y : ℕ → ℝ)
    (step : ∀ k ≥ 1, y k + (y (k+1))^2 ≤ y (k+1)) :
    ∀ k ≥ 1, y k ≤ 0 := by
  intro k hk
  by_contra! pos
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (y k)^2)
  have increase (m : ℕ) : y k + m*(y k)^2 ≤ y (k+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have s := step (k+m) (by omega)
      have lo : y k ≤ y (k+m+1) := by
        nlinarith [sq_nonneg (y (k+m+1)),mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
          (sq_nonneg (y k))]
      rw [← Nat.add_assoc,Nat.cast_succ]
      nlinarith [sq_le_sq' (by linarith : -y (k+m+1) ≤ y k) lo]
  have := (div_lt_iff₀ (by positivity : 0 < (y k)^2)).mp hn
  nlinarith [increase n,step (k+n) (by omega),sq_nonneg (y (k+n+1)-1/2)]

theorem constantTail (A d x : ℕ → ℤ) (J : ℕ) (start : A 0 = 0)
    (init : -(J:ℤ) ≤ x 0 ∧ x 0 < 0)
    (size : ∀ k, 1 ≤ d k ∧ d k ≤ J)
    (height : ∀ k, A (k+1) = A k + d k)
    (path : ∀ k, A (k+1)*x k = x (k+1)*(A k-x (k+1))) :
    ∀ k ≥ J*J, d (k+1) = d k := by
  have large (k : ℕ) : (k : ℤ) ≤ A k := by
    induction k with
    | zero => omega
    | succ k ih => have := size k; rw [height]; omega
  let y (k : ℕ) := (x k : ℝ) / A k
  have nonpos := noPositive y (by
    intro k hk
    have a : (0 : ℝ) < A k := by exact_mod_cast (show 0 < A k by have := large k; omega)
    have b : (A k : ℝ) ≤ A (k+1) := by
      exact_mod_cast (show A k ≤ A (k+1) by rw [height]; have := size k; omega)
    have c := a.trans_le b
    have eq : (A (k+1) : ℝ)*x k = x (k+1)*((A k : ℝ)-x (k+1)) := by
      exact_mod_cast path k
    unfold y
    field_simp
    nlinarith [congrArg (fun z : ℝ => z * A (k+1)) eq,
      mul_le_mul_of_nonneg_right b (sq_nonneg (x (k+1) : ℝ))])
  have bounds (k : ℕ) : -(J:ℤ) ≤ x k ∧ x k < 0 := by
    induction k with
    | zero => exact init
    | succ k ih =>
      have a := large (k+1)
      have pos : (0 : ℝ) < A (k+1) := by exact_mod_cast (show 0 < A (k+1) by omega)
      have le : x (k+1) ≤ 0 := by
        by_contra! h
        exact (nonpos (k+1) (by omega)).not_gt
          (div_pos (by exact_mod_cast h) pos)
      have eq := path k
      have h := height k
      have := size k
      constructor
      · by_contra! bad
        nlinarith [mul_pos (show 0 < A (k+1) by omega) (show 0 < x k-x (k+1) by omega),
          mul_pos (show 0 < -x (k+1) by omega) (show 0 < -x (k+1)-d k by omega),
          congrArg (fun z : ℤ => z*x (k+1)) h]
      · by_contra! bad
        rw [show x (k+1) = 0 by omega,zero_mul] at eq
        exact (mul_neg_of_pos_of_neg (show 0 < A (k+1) by omega) ih.2).ne eq
  have fixed (k : ℕ) (hk : J*J ≤ k) : x k = x (k+1) ∧ d k = -x (k+1) := by
    have a := large (k+1)
    have h := bounds (k+1)
    have s := size k
    have eq : A (k+1)*(x k-x (k+1)) = (-x (k+1))*(d k+x (k+1)) := by
      linear_combination path k - x (k+1)*height k
    have m := mul_le_mul (show -x (k+1) ≤ (J:ℤ) by omega)
      (show |d k+x (k+1)| ≤ (J:ℤ) by rw [abs_le]; omega) (abs_nonneg _) (by omega)
    have lt : (J:ℤ)*J < A (k+1) := by
      rw [← Nat.cast_mul]
      omega
    have same : x k = x (k+1) := by
      by_contra ne
      have t := mul_le_mul_of_nonneg_left (show 1 ≤ |x k-x (k+1)| by
        by_cases e : x k < x (k+1)
        · rw [abs_of_neg (by omega : x k-x (k+1) < 0)]; omega
        rw [abs_of_nonneg (by omega : 0 ≤ x k-x (k+1))]; omega) (show 0 ≤ A (k+1) by omega)
      have r := congrArg abs eq
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ A (k+1) by omega),
        abs_of_nonneg (show 0 ≤ -x (k+1) by omega)] at r
      omega
    rw [same,sub_self,mul_zero] at eq
    have := (mul_eq_zero.mp eq.symm).resolve_left (by omega)
    exact ⟨same,by omega⟩
  intro k hk
  have := fixed k hk
  have := fixed (k+1) (by omega)
  omega

#print axioms noPositive
#print axioms constantTail
end Ancestors263

namespace Ancestors263

/-- Clear denominators after substituting z = 4(x₃ - 1). -/
theorem factorization {S : Type*} [CommRing S] (z : S) :
    ((16-z^2)*(32+z^2))^2 - 1089*1296 =
      ((z-3)^2+17)*((z+3)^2+17)*(z^2+50)*(z^2-34) := by ring

#print axioms factorization

theorem modularRoot (p : ℕ) [Fact p.Prime] :
    ∃ z : ZMod p, ((16-z^2)*(32+z^2))^2 - 1089*1296 = 0 := by
  have someSquare : IsSquare ((-17 : ℤ) : ZMod p) ∨ IsSquare ((-50 : ℤ) : ZMod p) ∨
      IsSquare ((34 : ℤ) : ZMod p) := by
    by_contra! h
    have test : legendreSym p (-17 * -50 * 34) = -1 := by
      rw [legendreSym.mul,legendreSym.mul,(legendreSym.eq_neg_one_iff p).mpr h.1,
        (legendreSym.eq_neg_one_iff p).mpr h.2.1,(legendreSym.eq_neg_one_iff p).mpr h.2.2]
      norm_num
    exact ((legendreSym.eq_neg_one_iff p).mp test) ⟨170,by norm_num⟩
  push_cast at someSquare
  rcases someSquare with ⟨r,hr⟩ | ⟨r,hr⟩ | ⟨r,hr⟩
  · refine ⟨r+3,?_⟩
    rw [factorization,add_sub_cancel_right,sq,← hr,neg_add_cancel,zero_mul,zero_mul,zero_mul]
  · refine ⟨r,?_⟩
    rw [factorization,show r^2+50=0 by rw [sq,← hr,neg_add_cancel],mul_zero,zero_mul]
  · refine ⟨r,?_⟩
    rw [factorization,show r^2-34=0 by rw [sq,← hr,sub_self],mul_zero]

#print axioms modularRoot
end Ancestors263
