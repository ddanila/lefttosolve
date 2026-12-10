import OMAStatements.S_mo_489870
import Mathlib.NumberTheory.Padics.MahlerBasis

namespace DworkFiniteDifferences

variable {R : Type*} [CommRing R]

def diff (f : ℕ → R) (j : ℕ) : R := f (j + 1) - f j

def differences : ℕ → (ℕ → R) → ℕ → R
  | 0, f => f
  | n + 1, f => differences n (diff f)

theorem differences_eq_iterate (n : ℕ) (f : ℕ → R) :
    differences n f = (fwdDiff 1)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [differences, Function.iterate_succ_apply, ih]
    rfl

theorem differences_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (f : ℕ → R) :
    differences n (fun j => φ (f j)) = fun j => φ (differences n f j) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have step : diff (fun j => φ (f j)) = fun j => φ (diff f j) := by
      funext j
      simp only [diff, map_sub]
    simp only [differences, step, ih]

theorem differences_eq_sum (n : ℕ) (f : ℕ → R) :
    differences n f 0 =
      ∑ j ∈ Finset.range (n + 1), (-1 : R) ^ (n - j) * (n.choose j : R) * f j := by
  rw [differences_eq_iterate, fwdDiff_iter_eq_sum_shift]
  simp

theorem newton (l : ℕ) (f : ℕ → R) :
    f l = ∑ n ∈ Finset.range (l + 1), (l.choose n : R) * differences n f 0 := by
  simpa [differences_eq_iterate, nsmul_eq_mul] using
    (shift_eq_sum_fwdDiff_iter 1 f l 0)

theorem newton_divided_difference {K : Type*} [Field K] [CharZero K]
    (l : ℕ) (f : ℕ → K) :
    (f (l + 1) - f 0) / ((l + 1 : ℕ) : K) =
      ∑ n ∈ Finset.range (l + 1), (l.choose n : K) *
        (differences (n + 1) f 0 / ((n + 1 : ℕ) : K)) := by
  rw [newton (l + 1) f, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, differences, one_mul, add_sub_cancel_right,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have choose := congrArg (fun x : ℕ => (x : K)) (Nat.add_one_mul_choose_eq l n)
  push_cast at choose
  have hl : ((l : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have hn' : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp
  linear_combination -(differences n (diff f) 0) * choose

theorem differences_add (n : ℕ) (f g : ℕ → R) :
    differences n (fun j => f j + g j) =
      fun j => differences n f j + differences n g j := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h : diff (fun j => f j + g j) = fun j => diff f j + diff g j := by
      funext j
      unfold diff
      ring
    simp only [differences, h, ih]

theorem differences_sub (n : ℕ) (f g : ℕ → R) :
    differences n (fun j => f j - g j) =
      fun j => differences n f j - differences n g j := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h : diff (fun j => f j - g j) = fun j => diff f j - diff g j := by
      funext j
      unfold diff
      ring
    simp only [differences, h, ih]

theorem differences_shift (n : ℕ) (f : ℕ → R) :
    differences n (fun j => f (j + 1)) = fun j => differences n f (j + 1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h : diff (fun j => f (j + 1)) = fun j => diff f (j + 1) := rfl
    simp only [differences, h, ih]

/-- Every mixed derivative contributing to the product has the stated divisor. -/
theorem dvd_differences_mul (q : R) (e n : ℕ) (f g : ℕ → R)
    (h : ∀ a b, a + b = n → ∀ x y, q ^ e ∣ differences a f x * differences b g y) :
    ∀ j, q ^ e ∣ differences n (fun x => f x * g x) j := by
  induction n generalizing f g with
  | zero =>
    intro j
    exact h 0 0 rfl j j
  | succ n ih =>
    intro j
    have productRule : diff (fun x => f x * g x) =
        fun x => diff f x * g x + f (x + 1) * diff g x := by
      funext x
      unfold diff
      ring
    simp only [differences, productRule, differences_add]
    apply dvd_add
    · apply ih
      intro a b hab x y
      exact h (a + 1) b (by omega) x y
    · apply ih
      intro a b hab x y
      rw [differences_shift]
      exact h a (b + 1) (by omega) (x + 1) y

theorem differences_succ (n : ℕ) (f : ℕ → R) :
    differences (n + 1) f = diff (differences n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change differences (n + 1) (diff f) = diff (differences n (diff f))
    exact ih (diff f)

theorem differences_const_succ (n : ℕ) (c : R) :
    differences (n + 1) (fun _ => c) = fun _ => 0 := by
  induction n with
  | zero =>
    funext j
    simp [differences, diff]
  | succ n ih =>
    rw [differences_succ, ih]
    funext j
    simp [diff]

/-- In the product rule for an affine factor, only two terms survive. -/
theorem differences_affine_mul (n : ℕ) (a q : R) (f : ℕ → R) (j : ℕ) :
    differences (n + 1) (fun x => (a + q * (x : R)) * f x) j =
      (a + q * ((j + (n + 1) : ℕ) : R)) * differences (n + 1) f j +
        ((n + 1 : ℕ) : R) * q * differences n f j := by
  induction n generalizing j with
  | zero =>
    simp only [differences, diff, Nat.cast_add, Nat.cast_one, Nat.zero_add]
    ring
  | succ n ih =>
    rw [differences_succ]
    unfold diff
    rw [ih (j + 1), ih j]
    have h₁ : differences (n + 1) f (j + 1) - differences (n + 1) f j =
        differences (n + 1 + 1) f j := by exact congrFun (differences_succ (n + 1) f).symm j
    have h₂ : differences n f (j + 1) - differences n f j =
        differences (n + 1) f j := by exact congrFun (differences_succ n f).symm j
    rw [← h₁]
    conv_lhs =>
      rw [show differences n f (j + 1) =
          (differences n f (j + 1) - differences n f j) + differences n f j by ring, h₂]
    push_cast
    ring

/-- An inverse of an affine sequence has order-`n` differences divisible by
the `n`-th power of its slope. -/
theorem dvd_differences_of_affine_inverse (a q : R) (f : ℕ → R)
    (inverse : ∀ j : ℕ, (a + q * (j : R)) * f j = 1) :
    ∀ n j, q ^ n ∣ differences n f j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro j
    have product : (fun x : ℕ => (a + q * (x : R)) * f x) = fun _ => 1 :=
      funext inverse
    have zero : differences (n + 1) (fun _ : ℕ => (1 : R)) j = 0 := by
      rw [differences_const_succ]
    rw [← product, differences_affine_mul] at zero
    obtain ⟨c, hc⟩ := ih j
    refine ⟨-((n + 1 : ℕ) : R) * c * f (j + (n + 1)), ?_⟩
    have cancel := congrArg (fun x => f (j + (n + 1)) * x) zero
    simp only [mul_add, mul_zero] at cancel
    rw [← mul_assoc, mul_comm (f (j + (n + 1))),
      inverse, one_mul, hc] at cancel
    rw [pow_succ]
    linear_combination cancel

/-- Pointwise congruences are preserved by every finite difference. -/
theorem dvd_differences_sub (d : R) (n : ℕ) (f g : ℕ → R)
    (h : ∀ j, d ∣ f j - g j) :
    ∀ j, d ∣ differences n f j - differences n g j := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih =>
    simp only [differences]
    apply ih
    intro j
    have equality : diff f j - diff g j = (f (j + 1) - g (j + 1)) - (f j - g j) := by
      unfold diff
      ring
    rw [equality]
    exact dvd_sub (h (j + 1)) (h j)

/-- Sequences whose (n)-th differences are divisible by (q^n) are
closed under pointwise multiplication. -/
theorem dvd_differences_mul_pow (q : R) (f g : ℕ → R)
    (hf : ∀ n j, q ^ n ∣ differences n f j)
    (hg : ∀ n j, q ^ n ∣ differences n g j) :
    ∀ n j, q ^ n ∣ differences n (fun x => f x * g x) j := by
  intro n
  apply dvd_differences_mul
  intro a b hab x y
  rw [← hab, pow_add]
  exact mul_dvd_mul (hf a x) (hg b y)

theorem dvd_differences_prod_pow {ι : Type*} (q : R) (indices : Finset ι)
    (f : ι → ℕ → R) (hf : ∀ i ∈ indices, ∀ n j, q ^ n ∣ differences n (f i) j) :
    ∀ n j, q ^ n ∣ differences n (fun x => ∏ i ∈ indices, f i x) j := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    intro n j
    cases n with
    | zero => simp
    | succ n => simp only [Finset.prod_empty, differences_const_succ, dvd_zero]
  | insert i indices hi ih =>
    simp only [Finset.prod_insert hi]
    apply dvd_differences_mul_pow
    · exact hf i (Finset.mem_insert_self i indices)
    · apply ih
      intro k hk
      exact hf k (Finset.mem_insert_of_mem hk)

/-- If the multiplier in a first-order recurrence has enough divisibility
in all its differences, the solution gains a power at least every two steps. -/
theorem dvd_differences_of_recurrence (q : R) (f h : ℕ → R)
    (step : diff f = fun j => h j * f j)
    (multiplier : ∀ n j, q ^ max 1 n ∣ differences n h j) :
    ∀ n j, q ^ ((n + 1) / 2) ∣ differences n f j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      intro j
      rw [differences, step]
      apply dvd_differences_mul
      intro a b hab x y
      have ha := multiplier a x
      have hb := ih b (by omega) y
      have hsum : (n + 1 + 1) / 2 ≤ max 1 a + (b + 1) / 2 := by omega
      exact (pow_dvd_pow q hsum).trans (by
        rw [pow_add]
        exact mul_dvd_mul ha hb)

end DworkFiniteDifferences

namespace DworkFiniteDifferences

open Finset

variable (p : ℕ) [Fact p.Prime]

noncomputable def factor (r j : ℕ) : ℤ_[p] := (r : ℤ_[p]) + (p : ℤ_[p]) * (j : ℤ_[p])

theorem factor_norm {r : ℕ} (hr : r ∈ Ico 1 p) (j : ℕ) :
    ‖factor p r j‖ = 1 := by
  apply PadicInt.isUnit_iff.mp
  by_contra hn
  have hk : factor p r j ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod]
    exact hn
  have hcast : (r : ZMod p) = 0 := by
    simpa [RingHom.mem_ker, factor] using hk
  have heq := congrArg ZMod.val hcast
  rw [ZMod.val_cast_of_lt (mem_Ico.mp hr).2, ZMod.val_zero] at heq
  have := (mem_Ico.mp hr).1
  omega

noncomputable def blockInverse (j : ℕ) : ℤ_[p] :=
  ∏ r ∈ Ico 1 p, (factor p r j).inv

theorem dvd_differences_blockInverse :
    ∀ n j, (p : ℤ_[p]) ^ n ∣ differences n (blockInverse p) j := by
  apply dvd_differences_prod_pow
  intro r hr
  apply dvd_differences_of_affine_inverse
  intro j
  exact PadicInt.mul_inv (factor_norm p hr j)

theorem blockInverse_mod (j : ℕ) :
    PadicInt.toZMod (blockInverse p j) = (-1 : ZMod p) := by
  have h : (∏ r ∈ Ico 1 p, factor p r j) * blockInverse p j = 1 := by
    unfold blockInverse
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro r hr
    exact PadicInt.mul_inv (factor_norm p hr j)
  have mapped := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) h
  have reduce : PadicInt.toZMod (∏ r ∈ Ico 1 p, factor p r j) = (-1 : ZMod p) := by
    simp [factor]
  rw [map_mul, reduce, map_one, neg_one_mul] at mapped
  simpa using congrArg Neg.neg mapped

theorem multiplier_zero (j : ℕ) : (p : ℤ_[p]) ∣ -1 - blockInverse p j := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker]
  simp [blockInverse_mod]

theorem dvd_multiplier (n j : ℕ) :
    (p : ℤ_[p]) ^ max 1 n ∣ differences n (fun x => -1 - blockInverse p x) j := by
  cases n with
  | zero =>
    simpa [differences] using multiplier_zero p j
  | succ n =>
    rw [differences_sub, differences_const_succ]
    simpa [Nat.max_eq_right (Nat.succ_pos n)] using dvd_differences_blockInverse p (n + 1) j

noncomputable def signedBlock : ℕ → ℤ_[p]
  | 0 => -1
  | j + 1 => -(blockInverse p j * signedBlock j)

theorem dvd_differences_signedBlock :
    ∀ n j, (p : ℤ_[p]) ^ ((n + 1) / 2) ∣ differences n (signedBlock p) j := by
  apply dvd_differences_of_recurrence (h := fun j => -1 - blockInverse p j)
  · funext j
    simp only [diff, signedBlock]
    ring
  · exact dvd_multiplier p

private theorem factorial_interval (a t : ℕ) :
    (a + t).factorial = a.factorial * ∏ r ∈ Ico 1 (t + 1), (a + r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, ih, prod_Ico_succ_top (a := 1) (b := t + 1) (by omega)]
    ac_rfl

theorem factorial_blocks (l : ℕ) :
    (p * l).factorial =
      p ^ l * l.factorial * ∏ j ∈ range l, ∏ r ∈ Ico 1 p, (p * j + r) := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    have split : (p * (l + 1)).factorial =
        (p * l).factorial * (∏ r ∈ Ico 1 p, (p * l + r)) * (p * (l + 1)) := by
      conv_lhs => rw [Nat.mul_succ, factorial_interval, ht, prod_Ico_succ_top (by omega)]
      rw [Nat.mul_succ, ht]
      simp only [Nat.succ_eq_add_one]
      ac_rfl
    rw [split, ih, pow_succ, Nat.factorial_succ, prod_range_succ]
    ac_rfl

theorem signedBlock_mul_blocks (l : ℕ) :
    signedBlock p l * (∏ j ∈ range l, ∏ r ∈ Ico 1 p, factor p r j) =
      (-1 : ℤ_[p]) ^ (l + 1) := by
  induction l with
  | zero => simp [signedBlock]
  | succ l ih =>
    have cancel : blockInverse p l * (∏ r ∈ Ico 1 p, factor p r l) = 1 := by
      unfold blockInverse
      rw [← prod_mul_distrib]
      exact prod_eq_one fun r hr => PadicInt.inv_mul (factor_norm p hr l)
    rw [signedBlock, prod_range_succ, pow_succ, ← ih]
    calc
      -(blockInverse p l * signedBlock p l) *
          ((∏ j ∈ range l, ∏ r ∈ Ico 1 p, factor p r j) *
            ∏ r ∈ Ico 1 p, factor p r l) =
          signedBlock p l * (∏ j ∈ range l, ∏ r ∈ Ico 1 p, factor p r j) *
            (blockInverse p l * ∏ r ∈ Ico 1 p, factor p r l) * (-1) := by ring
      _ = _ := by rw [cancel, mul_one]

theorem signedBlock_eq_factorial (l : ℕ) :
    (signedBlock p l : ℚ_[p]) =
      (-1 : ℚ_[p]) ^ (l + 1) * ((p : ℚ_[p]) ^ l * (l.factorial : ℚ_[p]) /
        ((p * l).factorial : ℚ_[p])) := by
  have blocks := congrArg (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (signedBlock_mul_blocks p l)
  simp only [map_mul, map_prod, map_pow, map_neg, map_one, factor, map_add, map_natCast] at blocks
  have factorial := congrArg (fun x : ℕ => (x : ℚ_[p])) (factorial_blocks p l)
  push_cast at factorial
  rw [← mul_div_assoc]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
  rw [factorial]
  have commute : (∏ j ∈ range l, ∏ r ∈ Ico 1 p, ((p : ℚ_[p]) * (j : ℚ_[p]) + (r : ℚ_[p]))) =
      ∏ j ∈ range l, ∏ r ∈ Ico 1 p, ((r : ℚ_[p]) + (p : ℚ_[p]) * (j : ℚ_[p])) := by
    simp only [add_comm]
  rw [commute]
  change (signedBlock p l : ℚ_[p]) * _ = _
  change (signedBlock p l : ℚ_[p]) * _ = _ at blocks
  linear_combination ((p : ℚ_[p]) ^ l * (l.factorial : ℚ_[p])) * blocks

theorem signedBlock_difference_sum (n : ℕ) :
    ((differences n (signedBlock p) 0 : ℤ_[p]) : ℚ_[p]) =
      (-1 : ℚ_[p]) ^ (n + 1) *
        ∑ j ∈ range (n + 1), (n.choose j : ℚ_[p]) *
          ((p : ℚ_[p]) ^ j * (j.factorial : ℚ_[p]) / ((p * j).factorial : ℚ_[p])) := by
  change PadicInt.Coe.ringHom (differences n (signedBlock p) 0) = _
  rw [← congrFun (differences_map PadicInt.Coe.ringHom n (signedBlock p)) 0]
  rw [differences_eq_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  change (-1 : ℚ_[p]) ^ (n - j) * (n.choose j : ℚ_[p]) *
    (signedBlock p j : ℚ_[p]) = _
  rw [signedBlock_eq_factorial]
  have h : n - j + (j + 1) = n + 1 := by
    have := mem_range.mp hj
    omega
  rw [← h, pow_add]
  ring

open Filter Topology PadicInt

noncomputable def dividedCoefficient (n : ℕ) : ℚ_[p] :=
  ((differences (n + 1) (signedBlock p) 0 : ℤ_[p]) : ℚ_[p]) / ((n + 1 : ℕ) : ℚ_[p])

theorem norm_inv_natCast_le (n : ℕ) (hn : n ≠ 0) :
    ‖(n : ℚ_[p])⁻¹‖ ≤ (n : ℝ) := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_padicValNat_dvd (p := p) (n := n))

theorem norm_dividedCoefficient_le (n : ℕ) :
    ‖dividedCoefficient p n‖ ≤ (2 * (((n + 2) / 2 : ℕ) : ℝ)) *
      ((p : ℝ)⁻¹) ^ ((n + 2) / 2) := by
  obtain ⟨c, hc⟩ := dvd_differences_signedBlock p (n + 1) 0
  rw [dividedCoefficient, hc, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
    div_eq_mul_inv, norm_mul, norm_mul, norm_pow, Padic.norm_p]
  have hc' : ‖(c : ℚ_[p])‖ ≤ 1 := c.property
  have hn : ‖((n + 1 : ℕ) : ℚ_[p])⁻¹‖ ≤ 2 * (((n + 2) / 2 : ℕ) : ℝ) := by
    refine (norm_inv_natCast_le p (n + 1) (by omega)).trans ?_
    exact_mod_cast (show n + 1 ≤ 2 * ((n + 2) / 2) by omega)
  calc
    _ ≤ ((p : ℝ)⁻¹) ^ ((n + 2) / 2) * 1 * (2 * (((n + 2) / 2 : ℕ) : ℝ)) := by gcongr
    _ = _ := by ring

theorem summable_norm_dividedCoefficient :
    Summable (fun n => ‖dividedCoefficient p n‖) := by
  let r := Real.sqrt ((p : ℝ)⁻¹)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : r < 1 := by
    dsimp [r]
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have square : r ^ 2 = (p : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr₀]
  have summableBound : Summable (fun n : ℕ => ((n : ℝ) + 2) * r ^ n) := by
    simpa [add_mul] using
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).add
        ((summable_geometric_of_norm_lt_one hnorm).mul_left (2 : ℝ)))
  refine summableBound.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  refine (norm_dividedCoefficient_le p n).trans ?_
  rw [← square, ← pow_mul]
  apply mul_le_mul
  · exact_mod_cast (show 2 * ((n + 2) / 2) ≤ n + 2 by omega)
  · exact pow_le_pow_of_le_one hr₀ hr₁.le (by omega)
  · positivity
  · positivity

theorem summable_dividedCoefficient : Summable (dividedCoefficient p) :=
  (summable_norm_dividedCoefficient p).of_norm

theorem signedBlock_quotient_limit :
    Tendsto (fun k : ℕ =>
      ((signedBlock p (p ^ k) : ℚ_[p]) - (signedBlock p 0 : ℚ_[p])) / (p : ℚ_[p]) ^ k)
      atTop (𝓝 (∑' n, (-1 : ℚ_[p]) ^ n * dividedCoefficient p n)) := by
  let : IsBoundedSMul ℤ_[p] ℚ_[p] := .of_norm_smul_le fun r x => by
    change ‖(r : ℚ_[p]) * x‖ ≤ ‖(r : ℚ_[p])‖ * ‖x‖
    exact (norm_mul _ _).le
  let G : C(ℤ_[p], ℚ_[p]) := mahlerSeries (dividedCoefficient p)
  have hc := (summable_dividedCoefficient p).tendsto_atTop_zero
  have hzero : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hinput : Tendsto (fun k : ℕ => ((p ^ k - 1 : ℕ) : ℤ_[p])) atTop (𝓝 (-1)) := by
    convert hzero.sub tendsto_const_nhds (b := (1 : ℤ_[p])) using 1
    · funext k
      rw [Nat.cast_sub (Nat.one_le_pow k p (Fact.out : p.Prime).pos), Nat.cast_pow, Nat.cast_one]
    · simp
  have hvalue : G (-1) = ∑' n, (-1 : ℚ_[p]) ^ n * dividedCoefficient p n := by
    change mahlerSeries (dividedCoefficient p) (-1) = _
    rw [mahlerSeries_apply hc]
    congr 1
    funext n
    rw [mahler_apply, Ring.choose_neg', Ring.multichoose_one]
    rw [← Int.cast_negOnePow_natCast, ← zsmul_eq_mul]
    simp [Units.smul_def, Algebra.smul_def]
  rw [← hvalue]
  refine (G.continuous.tendsto (-1) |>.comp hinput).congr' (Eventually.of_forall fun k => ?_)
  change G ((p ^ k - 1 : ℕ) : ℤ_[p]) = _
  have hk : p ^ k - 1 + 1 = p ^ k :=
    Nat.sub_add_cancel (Nat.one_le_pow k p (Fact.out : p.Prime).pos)
  change mahlerSeries (dividedCoefficient p) ((p ^ k - 1 : ℕ) : ℤ_[p]) = _
  rw [mahlerSeries_apply_nat hc le_rfl]
  have invert := newton_divided_difference (p ^ k - 1) (fun j => (signedBlock p j : ℚ_[p]))
  rw [hk, Nat.cast_pow] at invert
  dsimp only
  rw [invert, hk]
  apply sum_congr rfl
  intro n hn
  simp only [nsmul_eq_mul, dividedCoefficient]
  have hmap := congrFun (differences_map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
    (n + 1) (signedBlock p)) 0
  exact congrArg (fun z : ℚ_[p] => ((p ^ k - 1).choose n : ℚ_[p]) *
    (z / ((n + 1 : ℕ) : ℚ_[p]))) hmap.symm

end DworkFiniteDifferences

namespace DworkFiniteDifferences

open Filter Finset Topology OMA.S_mo_489870

variable (p : ℕ) [Fact p.Prime]

theorem signedBlock_gamma (l : ℕ)
    (hs : (-1 : ℚ_[p]) ^ (1 + p * l) = (-1 : ℚ_[p]) ^ (l + 1)) :
    (signedBlock p l : ℚ_[p]) = (gammaAtBlock p l)⁻¹ := by
  have blocks := congrArg (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
    (signedBlock_mul_blocks p l)
  simp only [map_mul, map_prod, map_pow, map_neg, map_one, factor, map_add, map_natCast] at blocks
  change (signedBlock p l : ℚ_[p]) * _ = _ at blocks
  have h : (signedBlock p l : ℚ_[p]) * gammaAtBlock p l = 1 := by
    unfold gammaAtBlock
    push_cast
    rw [hs, mul_left_comm, show (∏ j ∈ range l, ∏ r ∈ Ico 1 p,
      ((p : ℚ_[p]) * (j : ℚ_[p]) + (r : ℚ_[p]))) =
      ∏ j ∈ range l, ∏ r ∈ Ico 1 p, ((r : ℚ_[p]) + (p : ℚ_[p]) * (j : ℚ_[p])) by
        simp only [add_comm], blocks, ← pow_add]
    exact (Even.add_self (l + 1)).neg_one_pow (α := ℚ_[p])
  exact eq_inv_of_mul_eq_one_left h

theorem signedBlock_gamma_pow (k : ℕ) (hk : 1 ≤ k) :
    (signedBlock p (p ^ k) : ℚ_[p]) = (gammaAtBlock p (p ^ k))⁻¹ := by
  apply signedBlock_gamma
  by_cases hp : p = 2
  · have hpEven : Even p := hp.symm ▸ even_two
    have hEven : Even (p ^ k) := by
      subst p
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ]
      exact even_two.mul_left _
    rw [pow_add, pow_one, pow_mul, hpEven.neg_one_pow, one_pow, mul_one,
      pow_add, hEven.neg_one_pow, pow_one, one_mul]
  · have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
    rw [pow_add, pow_mul, hodd.neg_one_pow, pow_one, pow_add, pow_one, mul_comm]

theorem dwork_eq_coefficient (n : ℕ) :
    (-1 : ℚ_[p]) ^ n * dividedCoefficient p n = -dworkTerm p n := by
  rw [dividedCoefficient, signedBlock_difference_sum, dworkTerm, neg_div, neg_neg, ← mul_div_assoc]
  congr 1
  rw [← mul_assoc, ← pow_add]
  have hEven : Even (n + (n + 1 + 1)) := ⟨n + 1, by omega⟩
  rw [hEven.neg_one_pow, one_mul]

end DworkFiniteDifferences

open Filter Topology OMA.S_mo_489870 DworkFiniteDifferences

theorem OMA.solution : type_of% @OMA.S_mo_489870.main := by
  intro p hp
  have hsum : Summable (fun n => (-1 : ℚ_[p]) ^ n * dividedCoefficient p n) := by
    apply Summable.of_norm
    simpa [norm_mul, norm_pow] using summable_norm_dividedCoefficient p
  simp only [dwork_eq_coefficient] at hsum
  refine ⟨hsum.neg.congr (fun n => neg_neg _), ?_⟩
  have hlimit := (signedBlock_quotient_limit p).div_const (p : ℚ_[p])
  simp only [dwork_eq_coefficient, tsum_neg] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  rw [div_div, ← pow_succ, signedBlock_gamma_pow p k hk, signedBlock_gamma p 0 (by simp)]

