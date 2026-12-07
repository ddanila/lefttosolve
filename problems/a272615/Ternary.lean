import Bounded
import SmallPass
import InitialBound

namespace A272615Reduction
open OMA.S_oeis_a272615

private theorem ternaryBlocks (ds : List ℕ) (bounded : ∀ d ∈ ds, d < 3)
    (sorted : ds.Pairwise (· ≤ ·)) :
    ∃ c j k : ℕ, ds = List.replicate c 0 ++ List.replicate j 1 ++ List.replicate k 2 := by
  induction ds with
  | nil => exact ⟨0, 0, 0, rfl⟩
  | cons digit rest ih =>
    obtain ⟨headSorted, tailSorted⟩ := List.pairwise_cons.mp sorted
    have digitBound := bounded digit (List.mem_cons_self ..)
    have tailBound (d : ℕ) (hd : d ∈ rest) := bounded d (List.mem_cons_of_mem _ hd)
    obtain ⟨c, j, k, hk⟩ := ih tailBound tailSorted
    have cases : digit = 0 ∨ digit = 1 ∨ digit = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact ⟨c + 1, j, k, by simp only [List.replicate_succ, List.cons_append, hk]⟩
    · have hc : c = 0 := by
        by_contra hn
        have hmem : 0 ∈ rest := by
          rw [hk]
          simp [List.mem_replicate, hn]
        have := headSorted 0 hmem
        omega
      exact ⟨0, j + 1, k, by simpa [hc, List.replicate_succ] using congrArg (List.cons 1) hk⟩
    · have htail : rest = List.replicate rest.length 2 :=
        List.eq_replicate_length.mpr (fun d hd => by have := tailBound d hd; have := headSorted d hd; omega)
      exact ⟨0, 0, rest.length + 1, by simpa [List.replicate_succ] using congrArg (List.cons 2) htail⟩

private theorem replicateValue (digit k : ℕ) :
    2 * Nat.ofDigits 3 (List.replicate k digit) + digit = digit * 3^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    nlinarith only [ih]

/-- Every positive descending ternary word has a two-block geometric-series representation. -/
theorem ternary_representation {n : ℕ} (hn : 0 < n) (sorted : DigitsDescending 3 n) :
    ∃ A B C : ℕ, C ≤ B ∧ B ≤ A ∧ C < A ∧ 2 * n + 3^B + 3^C = 2 * 3^A := by
  obtain ⟨c, j, k, digits⟩ := ternaryBlocks (Nat.digits 3 n)
    (fun d hd => Nat.digits_lt_base (by decide) hd) (List.pairwise_reverse.mp sorted)
  have value : n = 3^c * Nat.ofDigits 3 (List.replicate j 1) +
      3^(c+j) * Nat.ofDigits 3 (List.replicate k 2) := by
    have h := congrArg (Nat.ofDigits 3) digits
    simpa only [Nat.ofDigits_digits, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
      List.length_replicate, List.length_append, zero_add] using h
  have someDigit : 0 < j + k := by
    by_contra! h
    obtain rfl : j = 0 := by omega
    obtain rfl : k = 0 := by omega
    simp at value
    omega
  refine ⟨c+j+k, c+j, c, by omega, by omega, by omega, ?_⟩
  have ones := congrArg ((3^c : ℕ) * ·) (replicateValue 1 j)
  have twos := congrArg ((3^(c+j) : ℕ) * ·) (replicateValue 2 k)
  simp only [one_mul] at ones
  rw [← pow_add] at ones
  rw [pow_add (3 : ℕ) (c+j) k]
  nlinarith only [value, ones, twos]

/-- The normalized gap equation for a positive difference of binary powers. -/
theorem gap_equation {a b : ℕ} (hab : b < a)
    (sorted : DigitsDescending 3 ((2 : ℕ)^a - 2^b)) :
    ∃ A g h C : ℕ, g ≤ h ∧ 0 < h ∧ A = C + h ∧
      (2 : ℝ)^(a+1) * (1 - 1 / (2 : ℝ)^(a-b)) =
        (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h) := by
  have powLT : (2 : ℕ)^b < 2^a := Nat.pow_lt_pow_right (by decide) hab
  obtain ⟨A, B, C, hCB, hBA, hCA, digits⟩ :=
    ternary_representation (Nat.sub_pos_of_lt powLT) sorted
  refine ⟨A, A-B, A-C, C, by omega, by omega, by omega, ?_⟩
  have eqReal := congrArg (fun x : ℕ => (x : ℝ)) digits
  push_cast [Nat.cast_sub powLT.le] at eqReal
  have correctedPower (x : ℝ) (hx : x ≠ 0) {n k t : ℕ}
      (hk : k ≤ n) (ht : n - k = t) : x^n * (1 / x^k) = x^t := by
    rw [one_div, ← pow_sub₀ _ hx hk, ht]
  rw [mul_sub, mul_sub, mul_sub, mul_one,
    correctedPower _ (by norm_num) (by omega) (by omega : a + 1 - (a - b) = b + 1),
    correctedPower _ (by norm_num) (by omega) (by omega : A - (A - B) = B),
    correctedPower _ (by norm_num) (by omega) (by omega : A - (A - C) = C),
    pow_succ (2 : ℝ) a, pow_succ (2 : ℝ) b]
  linarith

/-- The exact catalogue theorem follows from a coarse bound on the gap equation. -/
theorem root_of_gap_equation_bound
    (coarse : ∀ a A d g h C : ℕ, 0 < d → d < a → g ≤ h → 0 < h → A = C + h →
      ((2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
        (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) → a < 700) :
    type_of% @OMA.S_oeis_a272615.main := by
  apply A272615Bounded.root_of_exponent_bound
  intro a b hab h3 _
  obtain ⟨A, g, h, C, hg, hh, hA, eq⟩ := gap_equation hab h3
  have hd : 0 < a - b := by omega
  have hda : a - b < a + 1 := by omega
  have ha := coarse (a+1) A (a-b) g h C hd hda hg hh hA eq
  have := small_pass_exponent_lt_92 (a+1) A (a-b) g h C ha hd hda hg hh hA eq
  omega

/-- The catalogue theorem follows from the initial gap-equation exponent bound. -/
theorem root_of_initial_bound
    (initial : ∀ a A d g h C : ℕ, 0 < d → d < a → g ≤ h → 0 < h → A = C + h →
      ((2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
        (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) → a < 10^55) :
    type_of% @OMA.S_oeis_a272615.main := by
  apply root_of_gap_equation_bound
  intro a A d g h C hd hda hg hh hA equation
  exact coarse_from_initial a A d g h C (initial a A d g h C hd hda hg hh hA equation)
    hd hda hg hh hA equation

/-- The catalogue theorem follows from the required rational Matveev estimate. -/
theorem root_of_rational_matveev (matveev : RationalMatveevEstimate) :
    type_of% @OMA.S_oeis_a272615.main :=
  root_of_initial_bound (initial_bound_of_matveev matveev)

#print axioms ternary_representation
#print axioms gap_equation
#print axioms root_of_gap_equation_bound
#print axioms root_of_initial_bound
#print axioms root_of_rational_matveev

end A272615Reduction
