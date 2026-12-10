import Mathlib

namespace Erdos1052.PrimeSupportBound

/-- The factor in the unitary-divisor sum after division by the prime power. -/
def ratio (x : ℕ) : ℚ := 1 + 1 / (x : ℚ)

theorem ratio_le_of_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    ratio y ≤ ratio x := by
  unfold ratio
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  exact add_le_add_right (one_div_le_one_div_of_le hx' hxy') 1

/-- A lower bound on each remaining prime power gives an upper bound on their product of ratios. -/
theorem product_le_pow {minimum : ℕ} (hmin : 0 < minimum) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, minimum ≤ x) :
    (xs.map ratio).prod ≤ ratio minimum ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hfirst := ratio_le_of_le hmin (hxs x (by simp))
      have htail := ih (fun y hy => hxs y (by simp [hy]))
      have hnonneg : 0 ≤ ratio x := by unfold ratio; positivity
      have hpow : 0 ≤ ratio minimum ^ xs.length := by unfold ratio; positivity
      simpa [pow_succ'] using (mul_le_mul_of_nonneg_left htail hnonneg).trans
        (mul_le_mul_of_nonneg_right hfirst hpow)

/-- Solve the final two rational factors by a divisor of the indicated product. -/
theorem pair_identity {x y numerator denominator : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : denominator ≠ 0)
    (h : (1 + 1 / x) * (1 + 1 / y) = numerator / denominator) :
    ((numerator - denominator) * x - denominator) *
      ((numerator - denominator) * y - denominator) = numerator * denominator := by
  field_simp at h
  linear_combination (denominator - numerator) * h

/-- An explicit finite upper bound for the monotone search cutoff. -/
theorem one_add_pow_le {z : ℚ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (k : ℕ) :
    (1 + z)^k ≤ 1 + (2^k - 1) * z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ (2 : ℚ)]
      have hk : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have hz2 : z*z ≤ z := by simpa using mul_le_mul_of_nonneg_left hz1 hz
      have h := mul_le_mul_of_nonneg_left hz2 (sub_nonneg.mpr hk)
      apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
      nlinarith only [h]

/-- Any valid suffix certifies the monotone cutoff test at its first power. -/
theorem cutoff_test {prefixRatio : ℚ} (hpartial : 0 ≤ prefixRatio)
    {x : ℕ} (hx : 0 < x) {xs : List ℕ}
    (hxs : ∀ y ∈ xs, x ≤ y) {slots : ℕ} (hslots : xs.length ≤ slots)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2) :
    2 ≤ prefixRatio * ratio x ^ slots := by
  have hratio : 1 ≤ ratio x := by unfold ratio; linarith [show 0 ≤ 1 / (x : ℚ) by positivity]
  rw [← hbalance]
  exact mul_le_mul_of_nonneg_left
    ((product_le_pow hx xs hxs).trans (pow_le_pow_right₀ hratio hslots)) hpartial

/-- The ceiling used to make the candidate interval finite. -/
def cutoffCeiling (prefixRatio : ℚ) (slots : ℕ) : ℕ :=
  Nat.ceil (prefixRatio * (2^slots - 1) / (2 - prefixRatio))

theorem cutoff_le_ceiling {prefixRatio : ℚ} (hpartial : 0 ≤ prefixRatio) (hlt : prefixRatio < 2)
    {x slots : ℕ} (hx : 0 < x) (hcut : 2 ≤ prefixRatio * ratio x ^ slots) :
    x ≤ cutoffCeiling prefixRatio slots := by
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hxone : (1 : ℚ) ≤ x := by exact_mod_cast hx
  have hz1 : 1 / (x : ℚ) ≤ 1 := (div_le_iff₀ hxq).2 (by simpa using hxone)
  have he := one_add_pow_le (z := 1 / (x : ℚ)) (by positivity) hz1 slots
  have hle : (2 : ℚ) ≤ prefixRatio * (1 + (2^slots - 1) * (1 / (x : ℚ))) :=
    hcut.trans (mul_le_mul_of_nonneg_left he hpartial)
  have hmul := mul_le_mul_of_nonneg_right hle hxq.le
  have heq : (1 + (2^slots - 1) * (1 / (x : ℚ))) * x = x + (2^slots - 1) := by
    field_simp
  have hc : (x : ℚ) ≤ prefixRatio * (2^slots - 1) / (2 - prefixRatio) := by
    apply (le_div_iff₀ (sub_pos.mpr hlt)).2
    rw [mul_assoc, heq] at hmul
    nlinarith only [hmul]
  have hcast : (x : ℚ) ≤ (cutoffCeiling prefixRatio slots : ℚ) :=
    hc.trans (Nat.le_ceil _)
  exact Nat.cast_le.mp hcast

/-- The final slot has at most one possible value. -/
theorem final_power_eq {prefixRatio : ℚ} (hlt : prefixRatio < 2)
    {x : ℕ} (hx : 0 < x) (h : prefixRatio * ratio x = 2) :
    (x : ℚ) = prefixRatio / (2 - prefixRatio) := by
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).2
  unfold ratio at h
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp at h
  linarith

/-- All candidates allowed by the monotone ratio test and a minimum power. -/
def nextPowers (prefixRatio : ℚ) (minimum slots : ℕ) : Finset ℕ :=
  (Finset.Icc minimum (cutoffCeiling prefixRatio slots)).filter
    (fun x => 2 ≤ prefixRatio * ratio x ^ slots)

theorem mem_nextPowers_of_balance {prefixRatio : ℚ} (hprefix : 0 ≤ prefixRatio)
    (hlt : prefixRatio < 2) {minimum x slots : ℕ} (hminimum : 0 < minimum)
    (hx : minimum ≤ x) {xs : List ℕ}
    (hxs : ∀ y ∈ xs, x ≤ y) (hslots : xs.length ≤ slots)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2) :
    x ∈ nextPowers prefixRatio minimum slots := by
  have xpos := hminimum.trans_le hx
  have htest := cutoff_test hprefix xpos hxs hslots hbalance
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hx, cutoff_le_ceiling hprefix hlt xpos htest⟩, htest⟩

/-- Generate increasing prime-power suffixes, excluding already used prime bases. -/
def search : ℕ → ℚ → ℕ → List ℕ → List (List ℕ)
  | 0, prefixRatio, _, _ => if prefixRatio = 2 then [[]] else []
  | slots + 1, prefixRatio, minimum, used =>
      if prefixRatio = 2 then [[]]
      else if 2 < prefixRatio then []
      else
        (List.range (cutoffCeiling prefixRatio (slots + 1) + 1)).flatMap fun x =>
          if x ∈ nextPowers prefixRatio minimum (slots + 1) ∧
              x.minFac ^ x.factorization x.minFac = x ∧ x.minFac ∉ used then
            (search slots (prefixRatio * ratio x) (x + 1) (x.minFac :: used)).map (x :: ·)
          else []

theorem search_complete (slots : ℕ) {prefixRatio : ℚ} (hprefix : 0 < prefixRatio)
    {minimum : ℕ} (hminimum : 2 ≤ minimum) {used xs : List ℕ}
    (hlen : xs.length ≤ slots) (hmin : ∀ x ∈ xs, minimum ≤ x)
    (hincr : xs.Pairwise (· < ·)) (hpowers : ∀ x ∈ xs, IsPrimePow x)
    (hbases : xs.Pairwise fun x y => x.minFac ≠ y.minFac)
    (hused : ∀ x ∈ xs, x.minFac ∉ used)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2) :
    xs ∈ search slots prefixRatio minimum used := by
  induction slots generalizing prefixRatio minimum used xs with
  | zero =>
      have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      simpa [search] using hbalance
  | succ slots ih =>
      cases xs with
      | nil =>
          have he : prefixRatio = 2 := by simpa using hbalance
          simp [search, he]
      | cons x xs =>
          have hx := hmin x (by simp)
          have xpos : 0 < x := by omega
          have hr : 1 < ratio x := by unfold ratio; linarith [show 0 < 1 / (x : ℚ) by positivity]
          have htailRatio : 1 ≤ (xs.map ratio).prod := by
            apply List.one_le_prod
            simp only [List.mem_map]
            rintro _ ⟨y, _, rfl⟩
            unfold ratio
            linarith [show 0 ≤ 1 / (y : ℚ) by positivity]
          have hbalance' : prefixRatio * ratio x * (xs.map ratio).prod = 2 := by
            simpa [mul_assoc] using hbalance
          have hp : prefixRatio < 2 := by
            have hh := mul_le_mul_of_nonneg_left htailRatio (show 0 ≤ prefixRatio * ratio x by positivity)
            rw [mul_one, hbalance'] at hh
            exact (lt_mul_of_one_lt_right hprefix hr).trans_le hh
          have hlater := (List.pairwise_cons.mp hincr).1
          have hnext : x ∈ nextPowers prefixRatio minimum (slots + 1) :=
            mem_nextPowers_of_balance hprefix.le hp (by omega) hx
              (xs := x :: xs) (by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy
                · exact le_rfl
                · exact (hlater y hy).le) hlen hbalance
          have hcap : x ≤ cutoffCeiling prefixRatio (slots + 1) :=
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hnext).1).2
          have hchoice : x.minFac ^ x.factorization x.minFac = x :=
            (hpowers x (by simp)).minFac_pow_factorization_eq
          have hfresh := hused x (by simp)
          have hrec : xs ∈ search slots (prefixRatio * ratio x) (x + 1) (x.minFac :: used) :=
            ih (mul_pos hprefix (by linarith)) (by omega) (by simpa using hlen)
              (fun y hy => by have := hlater y hy; omega) (List.pairwise_cons.mp hincr).2
              (fun y hy => hpowers y (by simp [hy])) (List.pairwise_cons.mp hbases).2
              (fun y hy => by
                have hne := (List.pairwise_cons.mp hbases).1 y hy
                simpa [List.mem_cons, Ne.symm hne] using hused y (by simp [hy])) hbalance'
          simp only [search, if_neg hp.ne, if_neg (not_lt_of_ge hp.le), List.mem_flatMap]
          refine ⟨x, List.mem_range.mpr (by omega), ?_⟩
          simpa [hnext, hchoice, hfresh] using hrec

end Erdos1052.PrimeSupportBound
