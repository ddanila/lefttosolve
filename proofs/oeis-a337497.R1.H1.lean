import OMAReductions.R_oeis_a337497_R1
import Mathlib

/-!
An elementary effective upper bound of Wigert type, motivated by
the divisor contribution identified on the A337497 desk. Split the
prime factors of m at exp T. Below the cutoff, bound exponents by
2 log m. Above the cutoff, each unit of exponent costs at least T
in log m and buys at most log 2 in log τ(m).
-/
namespace DivisorSplit
open Real Finset

private lemma logFactors (m : ℕ) (hm : m ≠ 0) :
    log (m : ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * log p := by
  have eq : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ)^m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm
  rw [eq,Real.log_prod]
  · simp [Real.log_pow]
  · intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.pos
    positivity

private lemma logDivisors (m : ℕ) (hm : m ≠ 0) :
    log (m.divisors.card : ℝ) = ∑ p ∈ m.primeFactors, log ((m.factorization p : ℝ)+1) := by
  rw [Nat.card_divisors hm,Nat.cast_prod,Real.log_prod]
  · simp
  · intro p _
    positivity

theorem estimate (m : ℕ) (hm : m ≠ 0) (T : ℝ) (ht : 0 < T) :
    T * log (m.divisors.card : ℝ) ≤
      log 2 * log m + exp T * (T * log (2 * log m + 1)) := by
  classical
  have lm : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  let A := T * log (2 * log m + 1)
  have ha : 0 ≤ A := mul_nonneg ht.le (log_nonneg (by linarith))
  let P (p : ℕ) := (p : ℝ) ≤ exp T
  have size : ((m.primeFactors.filter P).card : ℝ) ≤ exp T := by
    have sub : m.primeFactors.filter P ⊆ Icc 1 ⌊exp T⌋₊ := by
      intro p hp
      obtain ⟨mem,le⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp mem).1.pos,Nat.le_floor le⟩
    have h := card_le_card sub
    rw [Nat.card_Icc] at h
    simp at h
    exact le_trans (Nat.cast_le.mpr h) (Nat.floor_le (exp_pos T).le)
  have pos (p : ℕ) (hp : p ∈ m.primeFactors) : log 2 ≤ log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le)
  have nonneg (p : ℕ) (hp : p ∈ m.primeFactors) :
      0 ≤ (m.factorization p : ℝ) * log p :=
    mul_nonneg (by positivity) (le_trans (log_nonneg (by norm_num)) (pos p hp))
  have per (p : ℕ) (hp : p ∈ m.primeFactors) :
      T * log ((m.factorization p : ℝ)+1) ≤
      log 2 * ((m.factorization p : ℝ) * log p) + (if P p then A else 0) := by
    split
    · have h := single_le_sum nonneg hp
      rw [← logFactors m hm] at h
      have q : (m.factorization p : ℝ) ≤ 2 * log m := by
        have l : 0.5 ≤ log p := by linarith [pos p hp,Real.log_two_gt_d9]
        nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (m.factorization p))]
      exact le_add_of_nonneg_of_le (mul_nonneg (log_nonneg (by norm_num)) (nonneg p hp))
        (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) ht.le)
    · next no =>
      have lt : T < log p := by
        rw [← Real.log_exp T]
        exact log_lt_log (exp_pos _) (lt_of_not_ge no)
      have e : (m.factorization p : ℝ)+1 ≤ (2:ℝ)^m.factorization p := by
        exact_mod_cast (show m.factorization p + 1 ≤ 2^m.factorization p from Nat.lt_two_pow_self)
      have le := log_le_log (by positivity) e
      rw [log_pow] at le
      have q := mul_le_mul_of_nonneg_left lt.le
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m.factorization p))
          (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
      linarith [mul_le_mul_of_nonneg_left le ht.le]
  have sumBound := sum_le_sum per
  rw [← mul_sum,← logDivisors m hm,sum_add_distrib,← mul_sum,← logFactors m hm,
    ← sum_filter,sum_const,nsmul_eq_mul] at sumBound
  exact sumBound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right size ha))

private lemma cutoff (y : ℝ) (hy : 2000 ≤ y) :
    3*y * exp (0.99*y) ≤ 0.003 * exp y := by
  have base : (2700000:ℝ) ≤ exp 15 := by
    have a : (2.7:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    have b := pow_le_pow_left₀ (by norm_num) a 15
    rw [← Real.exp_nat_mul] at b
    norm_num at b
    linarith
  have big : 1000*y ≤ exp (0.01*y) := by
    have h := mul_le_mul base (Real.add_one_le_exp (0.01*y-15)) (by linarith) (exp_pos _).le
    rw [← Real.exp_add,show 15+(0.01*y-15) = 0.01*y by ring] at h
    linarith
  have a := mul_le_mul_of_nonneg_right big (exp_pos (0.99*y)).le
  rw [← Real.exp_add,show 0.01*y+0.99*y = y by ring] at a
  linarith

private lemma effective (m : ℕ) (hm : m ≠ 0) (X Y : ℝ)
    (hy : 2000 ≤ Y) (ex : exp Y = X)
    (h : log m ≤ 1.415 * X * Y) :
    (m.divisors.card : ℝ) ≤ exp (0.995 * X) := by
  have hx : Y+1 ≤ X := ex ▸ Real.add_one_le_exp Y
  have px : 0 < X := by linarith
  have py : 0 < Y := by linarith
  have lm : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  have he : log (2 * log m + 1) ≤ 3 * Y := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    rw [show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num,Real.exp_nat_mul,ex]
    have a : 2 * log m + 1 ≤ 3 * X^2 := by nlinarith
    exact a.trans (by nlinarith [mul_nonneg (show 0 ≤ X-3 by linarith) (sq_nonneg X)])
  have term : exp (0.99*Y) * log (2 * log m + 1) ≤ 0.003 * X := by
    have e := cutoff Y hy
    rw [ex,mul_comm (3*Y)] at e
    exact (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans e
  have first : log 2 * log m ≤ 0.694 * (1.415 * X * Y) :=
    mul_le_mul (by linarith [Real.log_two_lt_d9]) h lm (by positivity)
  have e := estimate m hm (0.99 * Y) (by positivity)
  have b := mul_le_mul_of_nonneg_left term py.le
  have d : 0 < (m.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hm⟩⟩
  apply (Real.log_le_iff_le_exp d).mp
  apply le_of_mul_le_mul_left _ py
  linarith [mul_pos px py]

private theorem result : OMA.R_oeis_a337497_R1.H1 := by
  intro n k hn hy hk
  let X := log (n : ℝ)
  let Y := log X
  have px : 0 < X := Real.log_pos (by exact_mod_cast hn)
  have ex : exp Y = X := Real.exp_log px
  change 2000 ≤ Y at hy
  have py : 0 < Y := by linarith
  have hx : Y+1 ≤ X := ex ▸ Real.add_one_le_exp Y
  apply effective (k+1) (by omega) X Y hy ex
  have rt : sqrt 2 ≤ 1.4143 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he : (k : ℝ) ≤ exp (Y * (sqrt 2 * X)) := by
    change (k : ℝ) ≤ X ^ (sqrt 2 * X) at hk
    rwa [Real.rpow_def_of_pos px] at hk
  have large : 1 ≤ exp (Y * (sqrt 2 * X)) := Real.one_le_exp (by positivity)
  have h := Real.log_le_log (by positivity : 0 < ((k+1 : ℕ) : ℝ))
    (show ((k+1 : ℕ) : ℝ) ≤ 2 * exp (Y * (sqrt 2 * X)) by push_cast;linarith)
  rw [log_mul (by norm_num) (exp_pos _).ne',Real.log_exp] at h
  have a : 1000 ≤ X * Y := by nlinarith
  linarith [Real.log_two_lt_d9,mul_le_mul_of_nonneg_right rt (mul_pos px py).le]

end DivisorSplit

theorem OMA.solution : OMA.R_oeis_a337497_R1.H1 := DivisorSplit.result
