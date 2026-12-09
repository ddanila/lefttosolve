import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

open scoped ArithmeticFunction.sigma

namespace Erdos470Audit

/-- A representation of the abundancy excess proves pseudoperfectness
by taking the complement among the proper divisors. -/
theorem pseudoperfect_of_excess {n excess : ℕ} (hn : 0 < n)
    (hsigma : σ 1 n = 2 * n + excess)
    (witness : Finset ℕ) (proper : witness ⊆ n.properDivisors)
    (hsum : ∑ d ∈ witness, d = excess) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ witness, Finset.sdiff_subset, ?_⟩
  rw [ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsigma
  have split := Finset.sum_sdiff (f := fun d : ℕ => d) proper
  omega

private def subsetSumBitsMasked (bound mask : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let bits := subsetSumBitsMasked bound mask ds
    if d ≤ bound then (bits ||| (bits <<< d)) &&& mask else bits

/-- Bit i records whether the processed divisors contain a subset of sum i.
The mask is computed once and discards bits above the requested bound. -/
def subsetSumBits (bound : ℕ) (ds : List ℕ) : ℕ :=
  subsetSumBitsMasked bound ((1 <<< (bound + 1)) - 1) ds

theorem subsetSumBits_sound {bound target : ℕ} (ds : List ℕ) (distinct : ds.Nodup)
    (accepted : (subsetSumBits bound ds).testBit target = true) :
    ∃ witness ⊆ ds.toFinset, ∑ d ∈ witness, d = target := by
  induction ds generalizing target with
  | nil =>
    have zero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp accepted
    exact ⟨∅, Finset.empty_subset _, by simp [zero]⟩
  | cons d ds ih =>
    obtain ⟨hfresh, htail⟩ := List.nodup_cons.mp distinct
    have old {k : ℕ} (ok : (subsetSumBits bound ds).testBit k = true) :
        ∃ witness ⊆ (d :: ds).toFinset, ∑ a ∈ witness, a = k := by
      obtain ⟨witness, contained, sum⟩ := ih htail ok
      refine ⟨witness, ?_, sum⟩
      intro a ha
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (contained ha)))
    by_cases kept : d ≤ bound
    · have mask_eq : (1 <<< (bound + 1)) - 1 = 2 ^ (bound + 1) - 1 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
      simp only [subsetSumBits, subsetSumBitsMasked, if_pos kept, mask_eq,
        Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at accepted
      rcases accepted.1 with earlier | ⟨fits, shifted⟩
      · exact old (by simpa only [subsetSumBits, mask_eq] using earlier)
      · obtain ⟨witness, contained, sum⟩ := ih htail
          (by simpa only [subsetSumBits, mask_eq] using shifted)
        have fresh : d ∉ witness := fun hd => hfresh (List.mem_toFinset.mp (contained hd))
        refine ⟨insert d witness, ?_, ?_⟩
        · intro a ha
          rw [Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · simp
          · exact List.mem_toFinset.mpr
              (List.mem_cons_of_mem _ (List.mem_toFinset.mp (contained ha)))
        · rw [Finset.sum_insert fresh, sum]
          omega
    · exact old (by simpa only [subsetSumBits, subsetSumBitsMasked, if_neg kept] using accepted)

/-- A set bit at the excess is enough to rule out weirdness. -/
theorem pseudoperfect_of_excess_bit {n excess : ℕ} (hn : 0 < n)
    (hsigma : σ 1 n = 2 * n + excess)
    (ds : List ℕ) (distinct : ds.Nodup) (proper : ds.toFinset ⊆ n.properDivisors)
    (accepted : (subsetSumBits excess ds).testBit excess = true) : n.Pseudoperfect := by
  obtain ⟨witness, contained, sum⟩ := subsetSumBits_sound ds distinct accepted
  exact pseudoperfect_of_excess hn hsigma witness (contained.trans proper) sum

/-- Greedily use divisors above the reserve, leaving the smaller divisors
for an exact subset-sum check. -/
def greedyRemainder (reserve target : ℕ) : List ℕ → ℕ
  | [] => target
  | d :: ds => greedyRemainder reserve
      (if reserve < d ∧ d ≤ target then target - d else target) ds

private theorem greedyRemainder_sound (ds : List ℕ) (distinct : ds.Nodup) (reserve target : ℕ) :
    ∃ large ⊆ ds.toFinset, (∀ d ∈ large, reserve < d) ∧
      (∑ d ∈ large, d) + greedyRemainder reserve target ds = target := by
  induction ds generalizing target with
  | nil => exact ⟨∅, Finset.empty_subset _, by simp [greedyRemainder]⟩
  | cons d ds ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    by_cases take : reserve < d ∧ d ≤ target
    · obtain ⟨large, contained, above, sum⟩ := ih tail (target - d)
      have hd : d ∉ large := fun h => fresh (List.mem_toFinset.mp (contained h))
      refine ⟨insert d large, ?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simp
        · exact List.mem_toFinset.mpr
            (List.mem_cons_of_mem _ (List.mem_toFinset.mp (contained ha)))
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact take.1
        · exact above a ha
      · rw [Finset.sum_insert hd, greedyRemainder, if_pos take]
        omega
    · obtain ⟨large, contained, above, sum⟩ := ih tail target
      refine ⟨large, ?_, above, by simpa only [greedyRemainder, if_neg take] using sum⟩
      intro a ha
      exact List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp (contained ha)))

/-- The checker never constructs a bitset larger than the chosen reserve. -/
def checkExcess (reserve target : ℕ) (ds : List ℕ) : Bool :=
  let remainder := greedyRemainder reserve target ds
  decide (remainder ≤ reserve) &&
    (subsetSumBits remainder (ds.filter fun d => d ≤ reserve)).testBit remainder

theorem checkExcess_sound {reserve target : ℕ} (ds : List ℕ) (distinct : ds.Nodup)
    (accepted : checkExcess reserve target ds = true) :
    ∃ witness ⊆ ds.toFinset, ∑ d ∈ witness, d = target := by
  obtain ⟨large, large_sub, large_above, total⟩ :=
    greedyRemainder_sound ds distinct reserve target
  simp only [checkExcess, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨small, small_sub, small_sum⟩ :=
    subsetSumBits_sound _ (distinct.filter _) accepted.2
  have small_mem {d : ℕ} (hd : d ∈ small) : d ∈ ds ∧ d ≤ reserve := by
    simpa only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] using small_sub hd
  have disjoint : Disjoint large small := Finset.disjoint_left.mpr
    (fun d hd hs => (not_le_of_gt (large_above d hd)) (small_mem hs).2)
  refine ⟨large ∪ small, ?_, ?_⟩
  · intro d hd
    exact (Finset.mem_union.mp hd).elim (fun hl => large_sub hl)
      (fun hs => List.mem_toFinset.mpr (small_mem hs).1)
  · rw [Finset.sum_union disjoint, small_sum]
    exact total

/-- A successful greedy-and-bitset check certifies a non-weird candidate. -/
theorem pseudoperfect_of_checkExcess {n excess reserve : ℕ} (hn : 0 < n)
    (hsigma : σ 1 n = 2 * n + excess)
    (ds : List ℕ) (distinct : ds.Nodup) (proper : ds.toFinset ⊆ n.properDivisors)
    (accepted : checkExcess reserve excess ds = true) : n.Pseudoperfect := by
  obtain ⟨witness, contained, sum⟩ := checkExcess_sound ds distinct accepted
  exact pseudoperfect_of_excess hn hsigma witness (contained.trans proper) sum

/-- Checking deficiency of maximal proper divisors suffices. -/
theorem proper_divisors_deficient_iff {n : ℕ} (hn : 0 < n) :
    (∀ d ∈ n.properDivisors, d.Deficient) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → (n / p).Deficient := by
  constructor
  · intro h p hp dvd
    exact h _ (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd dvd, Nat.div_lt_self hn hp.one_lt⟩)
  · intro h d hd
    obtain ⟨k, hk, hdk⟩ := (Nat.mem_properDivisors_iff_exists hn.ne').mp hd
    obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd (ne_of_gt hk)
    have dvd : p ∣ n := ⟨d * t, by nlinarith [hdk, ht]⟩
    have ddvd : d ∣ n / p := by
      exact (Nat.dvd_div_iff_mul_dvd dvd).mpr ⟨t, by nlinarith [hdk, ht]⟩
    have index : d.abundancyIndex ≤ (n / p).abundancyIndex :=
      Nat.abundancyIndex_le_of_dvd (h p hp dvd).pos.ne' ddvd
    have deficient_index {m : ℕ} (hm : 0 < m) :
        m.Deficient ↔ m.abundancyIndex < 2 := by
      rw [Nat.abundancyIndex, div_lt_iff₀ (by exact_mod_cast hm)]
      rw [← Nat.cast_ofNat (R := ℚ), ← Nat.cast_mul, Nat.cast_lt,
        Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient
      omega
    exact (deficient_index (Nat.pos_of_mem_properDivisors hd)).mpr
      (index.trans_lt ((deficient_index (h p hp dvd).pos).mp (h p hp dvd)))

/-- A computable divisor sum for one prime power. -/
def primePowerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => p * primePowerSum p e + 1

theorem primePowerSum_eq_sum (p e : ℕ) :
    primePowerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [primePowerSum]
  | succ e ih =>
    rw [primePowerSum, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', Finset.mul_sum]

private theorem head_coprime_factorProduct (x : ℕ × ℕ) (xs : List (ℕ × ℕ))
    (primes : ∀ y ∈ x :: xs, y.1.Prime)
    (ordered : (x :: xs).Pairwise (fun a b => a.1 < b.1)) :
    Nat.Coprime (x.1 ^ x.2) ((xs.map fun y => y.1 ^ y.2).prod) := by
  rw [Nat.coprime_list_prod_right_iff]
  intro n hn
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
  have hp := primes x (by simp)
  have hq := primes y (by simp [hy])
  have hne := ne_of_lt ((List.pairwise_cons.mp ordered).1 y hy)
  exact ((hp.coprime_iff_not_dvd.mpr fun dvd =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp dvd)).pow_left _).pow_right _

/-- Divisor sums can be computed from an ordered list of prime powers without
enumerating divisors of the product. -/
theorem sigma_of_prime_powers (xs : List (ℕ × ℕ))
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun x y => x.1 < y.1)) :
    σ 1 ((xs.map fun x => x.1 ^ x.2).prod) =
      (xs.map fun x => primePowerSum x.1 x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hp := primes x (by simp)
    have cop := head_coprime_factorProduct x xs primes ordered
    simp only [List.map_cons, List.prod_cons]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, ← primePowerSum_eq_sum,
      ih (fun y hy => primes y (by simp [hy])) (List.pairwise_cons.mp ordered).2]

/-- For every prime at least the trial cutoff, the cross-multiplied
abundancy is strictly below the cutoff's geometric upper bound. -/
theorem primePowerSum_bound {cutoff p : ℕ} (hc : 2 ≤ cutoff)
    (hp : cutoff ≤ p) (e : ℕ) :
    (cutoff - 1) * primePowerSum p e < cutoff * p ^ e := by
  induction e with
  | zero => simp [primePowerSum]; omega
  | succ e ih =>
    have step := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ih)
    rw [primePowerSum, pow_succ]
    have hcut : cutoff - 1 + 1 = cutoff := by omega
    nlinarith only [step, hcut, hp,
      show (cutoff - 1) * (p * primePowerSum p e + 1) + 1 =
        p * ((cutoff - 1) * primePowerSum p e) + cutoff by
          calc
            _ = p * ((cutoff - 1) * primePowerSum p e) + (cutoff - 1 + 1) := by ring
            _ = _ := by rw [hcut]]

/-- A single lower bound on the remaining primes bounds their combined
divisor sum, with denominators cleared. -/
theorem primePowerProduct_bound (xs : List (ℕ × ℕ)) {cutoff : ℕ} (hc : 2 ≤ cutoff)
    (lower : ∀ x ∈ xs, cutoff ≤ x.1) :
    (cutoff - 1) ^ xs.length * (xs.map fun x => primePowerSum x.1 x.2).prod ≤
      cutoff ^ xs.length * (xs.map fun x => x.1 ^ x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := (primePowerSum_bound hc (lower x (by simp)) x.2).le
    have tail := ih (fun y hy => lower y (by simp [hy]))
    simpa only [List.length_cons, List.map_cons, List.prod_cons, pow_succ',
      mul_mul_mul_comm] using Nat.mul_le_mul head tail

/-- The search may discard every continuation once the largest possible
remaining abundancy factors cannot make the full number abundant. -/
theorem not_abundant_of_cutoff (xs : List (ℕ × ℕ)) {base cutoff : ℕ} (hc : 2 ≤ cutoff)
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun x y => x.1 < y.1))
    (lower : ∀ x ∈ xs, cutoff ≤ x.1)
    (cop : Nat.Coprime base ((xs.map fun x => x.1 ^ x.2).prod))
    (threshold : σ 1 base * cutoff ^ xs.length ≤ 2 * base * (cutoff - 1) ^ xs.length) :
    ¬ (base * (xs.map fun x => x.1 ^ x.2).prod).Abundant := by
  let factors := (xs.map fun x => x.1 ^ x.2).prod
  let sums := (xs.map fun x => primePowerSum x.1 x.2).prod
  let scale := (cutoff - 1) ^ xs.length
  have scale_pos : 0 < scale := pow_pos (by omega) _
  have product : scale * sums ≤ cutoff ^ xs.length * factors :=
    primePowerProduct_bound xs hc lower
  have bound : σ 1 base * sums ≤ 2 * (base * factors) := by
    apply Nat.le_of_mul_le_mul_left _ scale_pos
    calc
      scale * (σ 1 base * sums) = σ 1 base * (scale * sums) := by ring
      _ ≤ σ 1 base * (cutoff ^ xs.length * factors) := Nat.mul_le_mul_left _ product
      _ = (σ 1 base * cutoff ^ xs.length) * factors := by ring
      _ ≤ (2 * base * scale) * factors := Nat.mul_le_mul_right _ threshold
      _ = scale * (2 * (base * factors)) := by ring
  intro abundant
  have gt := Nat.abundant_iff_sum_divisors.mp abundant
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
    sigma_of_prime_powers xs primes ordered] at gt
  exact (not_lt_of_ge bound) gt

private def mergeDescending : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if y ≤ x then x :: mergeDescending fuel xs (y :: ys)
    else y :: mergeDescending fuel (x :: xs) ys

private theorem mem_mergeDescending {d : ℕ} (fuel : ℕ) (xs ys : List ℕ) :
    d ∈ mergeDescending fuel xs ys ↔ d ∈ xs ∨ d ∈ ys := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeDescending]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeDescending]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeDescending]
      | cons y ys =>
        simp only [mergeDescending]
        split <;> simp [ih, or_assoc, or_left_comm]

private def mergePrimePowers (p : ℕ) (tail : List ℕ) (exponents : List ℕ) : List ℕ :=
  exponents.foldr (fun k rest =>
    let scaled := tail.map fun d => p ^ k * d
    mergeDescending (scaled.length + rest.length) scaled rest) []

private theorem mem_mergePrimePowers {p d : ℕ} {tail exponents : List ℕ} :
    d ∈ mergePrimePowers p tail exponents ↔
      ∃ k ∈ exponents, ∃ q ∈ tail, p ^ k * q = d := by
  induction exponents with
  | nil => simp [mergePrimePowers]
  | cons k ks ih =>
    simp only [mergePrimePowers, List.foldr_cons, mem_mergeDescending, List.mem_map, List.mem_cons]
    rw [← mergePrimePowers, ih]
    aesop

/-- Generate products of allowed powers by merging the scaled divisor lists. -/
def factoredDivisors : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: xs => mergePrimePowers p (factoredDivisors xs) (List.range (e + 1))

private theorem factoredDivisors_dvd (xs : List (ℕ × ℕ)) {d : ℕ}
    (member : d ∈ factoredDivisors xs) : d ∣ (xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod := by
  induction xs generalizing d with
  | nil => simp [factoredDivisors] at member; simp [member]
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    simp only [factoredDivisors, mem_mergePrimePowers, List.mem_range] at member
    obtain ⟨k, hk, q, hq, rfl⟩ := member
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) (ih hq)

/-- The eligible divisors in descending order. The checker verifies strict decrease
before checking subset sums. -/
def candidateDivisors (xs : List (ℕ × ℕ)) (excess : ℕ) : List ℕ :=
  let n := (xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod
  (factoredDivisors xs).filter fun d => 0 < d ∧ d < n ∧ d ≤ excess

private theorem candidateDivisors_proper (xs : List (ℕ × ℕ)) (excess : ℕ) :
    (candidateDivisors xs excess).toFinset ⊆ ((xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).properDivisors := by
  intro d hd
  simp only [candidateDivisors, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq] at hd
  exact Nat.mem_properDivisors.mpr ⟨factoredDivisors_dvd xs hd.1, hd.2.2.1⟩

/-- Check the excess using the factorization, without enumerating all
integers up to the candidate number. -/
def checkFactoredCandidateReserves (xs : List (ℕ × ℕ)) (reserves : List ℕ) : Bool :=
  let n := (xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod
  let sigma := (xs.map fun x : ℕ × ℕ => primePowerSum x.1 x.2).prod
  let excess := sigma - 2 * n
  let ds := candidateDivisors xs excess
  decide (0 < n ∧ 2 * n ≤ sigma) && decide (ds.IsChain (· > ·)) &&
    reserves.any fun reserve => checkExcess reserve excess ds

theorem checkFactoredCandidateReserves_sound (xs : List (ℕ × ℕ)) {reserves : List ℕ}
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun x y => x.1 < y.1))
    (accepted : checkFactoredCandidateReserves xs reserves = true) :
    ((xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  simp only [checkFactoredCandidateReserves, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at accepted
  obtain ⟨⟨⟨positive, abundant⟩, decreasing⟩, ⟨reserve, _, checked⟩⟩ := accepted
  have sigma := sigma_of_prime_powers xs primes ordered
  have equality :
      σ 1 ((xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod) =
        2 * (xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod +
          ((xs.map fun x : ℕ × ℕ => primePowerSum x.1 x.2).prod -
            2 * (xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod) := by omega
  have distinct := (List.isChain_iff_pairwise.mp decreasing).imp
    (fun {_ _} h => ne_of_gt h)
  exact pseudoperfect_of_checkExcess positive equality _ distinct
    (candidateDivisors_proper xs _) checked

def checkFactoredCandidate (xs : List (ℕ × ℕ)) (reserve : ℕ) : Bool :=
  checkFactoredCandidateReserves xs [reserve]

theorem checkFactoredCandidate_sound (xs : List (ℕ × ℕ)) {reserve : ℕ}
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun x y => x.1 < y.1))
    (accepted : checkFactoredCandidate xs reserve = true) :
    ((xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect :=
  checkFactoredCandidateReserves_sound xs primes ordered accepted

/-- A finite scan that stops at the first successful cutoff test. -/
def scanUntil (stop : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, start =>
    if stop start then [] else start :: scanUntil stop fuel (start + 1)

theorem mem_scanUntil_of_no_cutoff {stop : ℕ → Bool} {fuel start target : ℕ}
    (lo : start ≤ target) (hi : target < start + fuel)
    (continues : ∀ k, start ≤ k → k ≤ target → stop k = false) :
    target ∈ scanUntil stop fuel start := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    rw [scanUntil, continues start le_rfl lo]
    simp only [Bool.false_eq_true, if_false, List.mem_cons]
    rcases eq_or_lt_of_le lo with eq | lt
    · exact Or.inl eq.symm
    · exact Or.inr (ih (by omega) (by omega) (fun k hk ht => continues k (by omega) ht))

private theorem scanUntil_bounds {stop : ℕ → Bool} {fuel start target : ℕ}
    (member : target ∈ scanUntil stop fuel start) :
    start ≤ target ∧ target < start + fuel ∧
      ∀ k, start ≤ k → k ≤ target → stop k = false := by
  induction fuel generalizing start with
  | zero => simp [scanUntil] at member
  | succ fuel ih =>
    cases h : stop start with
    | true => simp [scanUntil, h] at member
    | false =>
      rw [scanUntil, h] at member
      simp only [Bool.false_eq_true, if_false, List.mem_cons] at member
      rcases member with rfl | tail
      · refine ⟨le_rfl, by omega, fun k hlo hhi => ?_⟩
        simpa [le_antisymm hhi hlo] using h
      · obtain ⟨lo, hi, continues⟩ := ih tail
        refine ⟨by omega, by omega, fun k hk ht => ?_⟩
        by_cases eq : k = start
        · simpa [eq] using h
        · exact continues k (by omega) ht

/-- The factor list contributes at least one power of the trial prime cutoff
per remaining slot. -/
theorem primePowerProduct_lower (xs : List (ℕ × ℕ)) {cutoff : ℕ} (hc : 2 ≤ cutoff)
    (lower : ∀ x ∈ xs, cutoff ≤ x.1) (exponents : ∀ x ∈ xs, 0 < x.2) :
    cutoff ^ xs.length ≤ (xs.map fun x => x.1 ^ x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hp := lower x (by simp)
    have he := exponents x (by simp)
    have head : cutoff ≤ x.1 ^ x.2 := hp.trans
      (by simpa using Nat.pow_le_pow_right (show 0 < x.1 by omega) he)
    have tail := ih (fun y hy => lower y (by simp [hy]))
      (fun y hy => exponents y (by simp [hy]))
    simpa only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      using Nat.mul_le_mul head tail

/-- The two cutoff tests used when scanning the next prime. -/
def scanPrimeCandidates (limit base baseSigma slots start : ℕ) : List ℕ :=
  scanUntil (fun p => decide
    (limit ≤ base * p ^ slots ∨ baseSigma * p ^ slots ≤ 2 * base * (p - 1) ^ slots))
    limit start

/-- An eligible prime head cannot be omitted by either prime cutoff test. -/
theorem mem_scanPrimeCandidates {limit base start : ℕ} {head : ℕ × ℕ}
    {tail : List (ℕ × ℕ)} (hbase : 0 < base) (hstart : 2 ≤ start)
    (lo : start ≤ head.1)
    (primes : ∀ x ∈ head :: tail, x.1.Prime)
    (ordered : (head :: tail).Pairwise (fun x y => x.1 < y.1))
    (exponents : ∀ x ∈ head :: tail, 0 < x.2)
    (cop : Nat.Coprime base (((head :: tail).map fun x => x.1 ^ x.2).prod))
    (within : base * (((head :: tail).map fun x => x.1 ^ x.2).prod) < limit)
    (abundant : (base * (((head :: tail).map fun x => x.1 ^ x.2).prod)).Abundant) :
    head.1 ∈ scanPrimeCandidates limit base (σ 1 base) (tail.length + 1) start := by
  have lower {k : ℕ} (hk : k ≤ head.1) : ∀ x ∈ head :: tail, k ≤ x.1 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hk
    · exact hk.trans ((List.pairwise_cons.mp ordered).1 x hx).le
  have floor := primePowerProduct_lower (head :: tail) (hstart.trans lo) (lower le_rfl) exponents
  have head_lt : head.1 < limit := by
    have le_pow : head.1 ≤ head.1 ^ (head :: tail).length := by
      simpa using Nat.pow_le_pow_right (show 0 < head.1 by omega)
        (show 1 ≤ (head :: tail).length by simp)
    have le_total := Nat.le_mul_of_pos_left (((head :: tail).map fun x => x.1 ^ x.2).prod) hbase
    exact (le_pow.trans (floor.trans le_total)).trans_lt within
  unfold scanPrimeCandidates
  apply mem_scanUntil_of_no_cutoff lo (by omega)
  intro k hk hkhead
  simp only [decide_eq_false_iff_not, not_or]
  refine ⟨?_, ?_⟩
  · have le := primePowerProduct_lower (head :: tail) (hstart.trans hk) (lower hkhead) exponents
    exact not_le_of_gt ((Nat.mul_le_mul_left base le).trans_lt within)
  · intro threshold
    exact not_abundant_of_cutoff (head :: tail) (hstart.trans hk) primes ordered
      (lower hkhead) cop threshold abundant

/-- Exponents that leave room for the remaining prime factors. -/
def scanExponentCandidates (limit base p slots : ℕ) : List ℕ :=
  scanUntil (fun e => decide (limit ≤ base * p ^ e * p ^ slots)) (Nat.log p limit + 1) 1

/-- The scan includes every positive exponent allowed by the size bound. -/
theorem mem_scanExponentCandidates {limit base p e : ℕ} (tail : List (ℕ × ℕ))
    (hbase : 0 < base) (hp : 2 ≤ p) (he : 0 < e)
    (lower : ∀ x ∈ tail, p ≤ x.1) (exponents : ∀ x ∈ tail, 0 < x.2)
    (within : base * p ^ e * (tail.map fun x => x.1 ^ x.2).prod < limit) :
    e ∈ scanExponentCandidates limit base p tail.length := by
  let factors := (tail.map fun x => x.1 ^ x.2).prod
  have floor : p ^ tail.length ≤ factors := primePowerProduct_lower tail hp lower exponents
  have factors_pos : 0 < factors := (pow_pos (by omega : 0 < p) _).trans_le floor
  have e_le : e ≤ Nat.log p limit := by
    apply Nat.le_log_of_pow_le (by omega)
    exact ((Nat.le_mul_of_pos_left (p ^ e) hbase).trans
      (Nat.le_mul_of_pos_right _ factors_pos)).trans (Nat.le_of_lt within)
  unfold scanExponentCandidates
  apply mem_scanUntil_of_no_cutoff he (by omega)
  intro k _ hke
  simp only [decide_eq_false_iff_not]
  have hpow : p ^ k ≤ p ^ e := Nat.pow_le_pow_right (by omega) hke
  have mul := Nat.mul_le_mul (Nat.mul_le_mul_left base hpow) floor
  exact not_le_of_gt (mul.trans_lt within)

/-- A partial product can be discarded if it is already nondeficient
and at least one further factor is required. -/
theorem primitive_prefix_deficient {base extra : ℕ} (hb : 0 < base) (he : 1 < extra)
    (primitive : ∀ d ∈ (base * extra).properDivisors, d.Deficient) :
    base.Deficient := by
  apply primitive
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hb he⟩

/-- Enumerate increasing prime-power continuations, pruning nondeficient
prefixes and using both the size and abundancy cutoffs. -/
def enumerateSuffix (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, base, baseSigma, _ => if 2 * base < baseSigma then [[]] else []
  | slots + 1, base, baseSigma, start =>
    if baseSigma < 2 * base then
      (scanPrimeCandidates limit base baseSigma (slots + 1) start).flatMap fun p =>
        if 2 ≤ p ∧ p.minFac = p then
          (scanExponentCandidates limit base p slots).flatMap fun e =>
            (enumerateSuffix limit slots (base * p ^ e)
              (baseSigma * primePowerSum p e) (p + 1)).map fun xs => (p, e) :: xs
        else []
    else []

/-- The state of the search immediately before choosing its final prime. -/
structure FinalPrimePrefix where
  factors : List (ℕ × ℕ)
  base : ℕ
  baseSigma : ℕ
  start : ℕ
  deriving DecidableEq

private def FinalPrimePrefix.prepend (state : FinalPrimePrefix) (factor : ℕ × ℕ) :
    FinalPrimePrefix :=
  { state with factors := factor :: state.factors }

/-- Run the original scans up to the final slot, retaining the inputs
for each independent final-prime search. -/
def enumerateFinalPrefixes (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → List FinalPrimePrefix
  | 0, base, baseSigma, start => [⟨[], base, baseSigma, start⟩]
  | slots + 1, base, baseSigma, start =>
    if baseSigma < 2 * base then
      (scanPrimeCandidates limit base baseSigma (slots + 2) start).flatMap fun p =>
        if 2 ≤ p ∧ p.minFac = p then
          (scanExponentCandidates limit base p (slots + 1)).flatMap fun e =>
            (enumerateFinalPrefixes limit slots (base * p ^ e)
              (baseSigma * primePowerSum p e) (p + 1)).map fun state => state.prepend (p, e)
        else []
    else []

/-- The factor choices for the next step of the prefix enumeration. -/
def prefixPrimePowers (limit slots base baseSigma start : ℕ) : List (ℕ × ℕ) :=
  if baseSigma < 2 * base then
    (scanPrimeCandidates limit base baseSigma (slots + 2) start).flatMap fun p =>
      if 2 ≤ p ∧ p.minFac = p then
        (scanExponentCandidates limit base p (slots + 1)).map fun e => (p, e)
      else []
  else []

/-- Continue the prefix enumeration once its first factor is fixed. -/
def prefixesAfterFactor (limit slots base baseSigma : ℕ) (factor : ℕ × ℕ) :
    List FinalPrimePrefix :=
  (enumerateFinalPrefixes limit slots (base * factor.1 ^ factor.2)
    (baseSigma * primePowerSum factor.1 factor.2) (factor.1 + 1)).map
      fun state => state.prepend factor

/-- Each prefix belongs to the group for one of the checked first-factor choices. -/
theorem mem_prefixesAfterFactor {limit slots base baseSigma start : ℕ} {state : FinalPrimePrefix}
    (member : state ∈ enumerateFinalPrefixes limit (slots + 1) base baseSigma start) :
    ∃ factor ∈ prefixPrimePowers limit slots base baseSigma start,
      state ∈ prefixesAfterFactor limit slots base baseSigma factor := by
  by_cases deficient : baseSigma < 2 * base
  · simp only [enumerateFinalPrefixes, if_pos deficient, List.mem_flatMap] at member
    obtain ⟨p, scanned, found⟩ := member
    split at found
    next prime =>
      obtain ⟨e, exponent, result⟩ := List.mem_flatMap.mp found
      refine ⟨(p, e), ?_, result⟩
      simp only [prefixPrimePowers, if_pos deficient, List.mem_flatMap]
      exact ⟨p, scanned, by
        rw [if_pos prime]
        exact List.mem_map.mpr ⟨e, exponent, rfl⟩⟩
    next => simp at found
  · simp [enumerateFinalPrefixes, deficient] at member

/-- Every original candidate decomposes into an enumerated prefix state
and a member of its final-prime search. -/
theorem mem_enumerateFinalPrefixes {limit slots base baseSigma start : ℕ}
    {xs : List (ℕ × ℕ)}
    (member : xs ∈ enumerateSuffix limit (slots + 1) base baseSigma start) :
    ∃ state ∈ enumerateFinalPrefixes limit slots base baseSigma start,
      ∃ last : ℕ × ℕ, xs = state.factors ++ [last] ∧
        [last] ∈ enumerateSuffix limit 1 state.base state.baseSigma state.start := by
  induction slots generalizing base baseSigma start xs with
  | zero =>
    have length : xs.length = 1 := by
      by_cases deficient : baseSigma < 2 * base
      · simp only [enumerateSuffix, Nat.reduceAdd, if_pos deficient, List.mem_flatMap] at member
        obtain ⟨p, _, found⟩ := member
        split at found
        · obtain ⟨e, _, result⟩ := List.mem_flatMap.mp found
          obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp result
          split at ht
          · simp only [List.mem_singleton] at ht
            subst tail
            rfl
          · simp at ht
        · simp at found
      · simp [enumerateSuffix, deficient] at member
    obtain ⟨last, rfl⟩ := List.length_eq_one_iff.mp length
    exact ⟨⟨[], base, baseSigma, start⟩, by simp [enumerateFinalPrefixes], last, rfl, member⟩
  | succ slots ih =>
    by_cases deficient : baseSigma < 2 * base
    · simp only [enumerateSuffix, if_pos deficient, List.mem_flatMap] at member
      obtain ⟨p, hp, found⟩ := member
      split at found
      next prime =>
        obtain ⟨e, he, result⟩ := List.mem_flatMap.mp found
        obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp result
        obtain ⟨state, hs, last, eq, checked⟩ := ih ht
        refine ⟨state.prepend (p, e), ?_, last, ?_, checked⟩
        · simp only [enumerateFinalPrefixes, if_pos deficient, List.mem_flatMap]
          refine ⟨p, hp, ?_⟩
          rw [if_pos prime]
          exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨state, hs, rfl⟩⟩
        · rw [eq]
          rfl
      next => simp at found
    · simp [enumerateSuffix, deficient] at member

/-- Enumerate one-slot continuations whose final prime lies in the
half-open interval `[lo, hi)`. -/
def enumerateFinalInterval (limit base baseSigma lo hi : ℕ) : List (List (ℕ × ℕ)) :=
  if baseSigma < 2 * base then
    (scanUntil (fun p => decide
      (limit ≤ base * p ^ 1 ∨ baseSigma * p ^ 1 ≤ 2 * base * (p - 1) ^ 1))
      (hi - lo) lo).flatMap fun p =>
      if 2 ≤ p ∧ p.minFac = p then
        (scanExponentCandidates limit base p 0).flatMap fun e =>
          (enumerateSuffix limit 0 (base * p ^ e)
            (baseSigma * primePowerSum p e) (p + 1)).map fun xs => (p, e) :: xs
      else []
  else []

/-- A final-prime interval retains every original candidate in its range. -/
theorem mem_enumerateFinalInterval {limit base baseSigma start lo hi p e : ℕ}
    (starts : start ≤ lo) (lower : lo ≤ p) (upper : p < hi)
    (member : [(p, e)] ∈ enumerateSuffix limit 1 base baseSigma start) :
    [(p, e)] ∈ enumerateFinalInterval limit base baseSigma lo hi := by
  by_cases deficient : baseSigma < 2 * base
  · simp only [enumerateSuffix, Nat.reduceAdd, if_pos deficient, List.mem_flatMap] at member
    obtain ⟨q, scanned, candidate⟩ := member
    split at candidate
    next prime =>
      obtain ⟨f, exponent, result⟩ := List.mem_flatMap.mp candidate
      obtain ⟨xs, suffix, eq⟩ := List.mem_map.mp result
      simp only [List.cons.injEq, Prod.mk.injEq] at eq
      obtain ⟨⟨hp, he⟩, ht⟩ := eq
      subst p
      subst e
      subst xs
      have bounds := scanUntil_bounds scanned
      simp only [enumerateFinalInterval, if_pos deficient, List.mem_flatMap]
      refine ⟨q, ?_, ?_⟩
      · apply mem_scanUntil_of_no_cutoff (fuel := hi - lo) lower (by omega)
        exact fun k hk ht => bounds.2.2 k (starts.trans hk) ht
      · rw [if_pos prime]
        exact List.mem_flatMap.mpr ⟨f, exponent, List.mem_map.mpr ⟨[], suffix, rfl⟩⟩
    next => simp at candidate
  · simp [enumerateSuffix, deficient] at member

private theorem finalPrime_bounds {limit base baseSigma start stop p e : ℕ}
    (starts : start ≤ stop)
    (cutoff : limit ≤ base * stop ∨ baseSigma * stop ≤ 2 * base * (stop - 1))
    (member : [(p, e)] ∈ enumerateSuffix limit 1 base baseSigma start) :
    start ≤ p ∧ p < stop ∧ 0 < e := by
  obtain ⟨q, scanned, candidate⟩ : ∃ q,
      q ∈ scanPrimeCandidates limit base baseSigma 1 start ∧
        [(p, e)] ∈ (if 2 ≤ q ∧ q.minFac = q then
          (scanExponentCandidates limit base q 0).flatMap fun f =>
            (enumerateSuffix limit 0 (base * q ^ f)
              (baseSigma * primePowerSum q f) (q + 1)).map fun xs => (q, f) :: xs
        else []) := by
    by_cases deficient : baseSigma < 2 * base
    · simpa only [enumerateSuffix, Nat.reduceAdd, if_pos deficient, List.mem_flatMap] using member
    · simp [enumerateSuffix, deficient] at member
  split at candidate
  · obtain ⟨f, exponent, result⟩ := List.mem_flatMap.mp candidate
    obtain ⟨_, _, eq⟩ := List.mem_map.mp result
    obtain ⟨pq, ef⟩ := Prod.mk.inj (List.cons.inj eq).1
    subst p
    subst e
    obtain ⟨lower, _, continues⟩ := scanUntil_bounds scanned
    refine ⟨lower, ?_, (scanUntil_bounds exponent).1⟩
    by_contra! beyond
    exact (of_decide_eq_false (continues stop starts beyond)) (by simpa only [pow_one] using cutoff)
  · simp at candidate

/-- A cutoff at the end of a finite interval cover makes every one-slot
candidate belong to one of the covered intervals. -/
theorem mem_finalInterval_cover {limit base baseSigma start width count p e : ℕ}
    (width_pos : 0 < width)
    (cutoff : let stop := start + width * count
      limit ≤ base * stop ∨ baseSigma * stop ≤ 2 * base * (stop - 1))
    (member : [(p, e)] ∈ enumerateSuffix limit 1 base baseSigma start) :
    ∃ i < count, [(p, e)] ∈ enumerateFinalInterval limit base baseSigma
      (start + width * i) (start + width * (i + 1)) := by
  obtain ⟨lower, upper, _⟩ := finalPrime_bounds (Nat.le_add_right _ _) cutoff member
  let i := (p - start) / width
  have left : width * i ≤ p - start := Nat.mul_div_le _ _
  have right : p - start < width * (i + 1) := by
    rw [Nat.mul_succ]
    have remainder := Nat.mod_lt (p - start) width_pos
    have split := Nat.mod_add_div (p - start) width
    change (p - start) % width + width * i = p - start at split
    omega
  have index : i < count := by
    by_contra! beyond
    have := Nat.mul_le_mul_left width beyond
    omega
  exact ⟨i, index, mem_enumerateFinalInterval (Nat.le_add_right _ _)
    (by omega) (by omega) member⟩

/-- The immediate cutoffs can discharge a prefix before replay. -/
def FinalPrimePrefix.active (state : FinalPrimePrefix) (limit : ℕ) : Bool :=
  decide (state.baseSigma < 2 * state.base ∧ state.base * state.start < limit ∧
    2 * state.base * (state.start - 1) < state.baseSigma * state.start)

theorem FinalPrimePrefix.active_of_member {state : FinalPrimePrefix} {limit : ℕ}
    {last : ℕ × ℕ}
    (member : [last] ∈ enumerateSuffix limit 1 state.base state.baseSigma state.start) :
    state.active limit = true := by
  by_cases deficient : state.baseSigma < 2 * state.base
  · apply decide_eq_true
    refine ⟨deficient, ?_⟩
    by_contra! cutoff
    obtain ⟨i, hi, _⟩ := mem_finalInterval_cover (width := 1) (count := 0)
      Nat.one_pos (by simp only [Nat.mul_zero, Nat.add_zero]; omega) member
    omega
  · simp [enumerateSuffix, deficient] at member

/-- Every factorization within the size bound whose full product is
primitive abundant occurs in the enumeration. -/
theorem mem_enumerateSuffix (xs : List (ℕ × ℕ)) {limit base start : ℕ}
    (hbase : 0 < base) (hstart : 2 ≤ start)
    (lower : ∀ x ∈ xs, start ≤ x.1)
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun x y => x.1 < y.1))
    (exponents : ∀ x ∈ xs, 0 < x.2)
    (cop : Nat.Coprime base ((xs.map fun x => x.1 ^ x.2).prod))
    (within : base * ((xs.map fun x => x.1 ^ x.2).prod) < limit)
    (abundant : (base * ((xs.map fun x => x.1 ^ x.2).prod)).Abundant)
    (primitive : ∀ d ∈ (base * ((xs.map fun x => x.1 ^ x.2).prod)).properDivisors,
      d.Deficient) :
    xs ∈ enumerateSuffix limit xs.length base (σ 1 base) start := by
  induction xs generalizing base start with
  | nil =>
    have h : 2 * base < σ 1 base := by
      simpa [ArithmeticFunction.sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp abundant
    simp [enumerateSuffix, h]
  | cons x xs ih =>
    let tailProduct := (xs.map fun y => y.1 ^ y.2).prod
    have low := lower x (by simp)
    have hp := primes x (by simp)
    have he := exponents x (by simp)
    have tailPrimes : ∀ y ∈ xs, y.1.Prime := fun y hy => primes y (by simp [hy])
    have tailExponents : ∀ y ∈ xs, 0 < y.2 := fun y hy => exponents y (by simp [hy])
    have tailLower : ∀ y ∈ xs, x.1 + 1 ≤ y.1 :=
      fun y hy => (List.pairwise_cons.mp ordered).1 y hy
    have tailOrder := (List.pairwise_cons.mp ordered).2
    have copHead : Nat.Coprime base (x.1 ^ x.2) :=
      cop.of_dvd_right (dvd_mul_right _ _)
    have copTail : Nat.Coprime base tailProduct :=
      cop.of_dvd_right (dvd_mul_left _ _)
    have headTail := head_coprime_factorProduct x xs primes ordered
    have product : base * (((x :: xs).map fun y => y.1 ^ y.2).prod) =
        (base * x.1 ^ x.2) * tailProduct := by simp [tailProduct, mul_assoc]
    have extra : 1 < ((x :: xs).map fun y => y.1 ^ y.2).prod := by
      have bound := primePowerProduct_lower (x :: xs) hstart lower exponents
      have size : start ≤ start ^ (x :: xs).length := by
        simpa using Nat.pow_le_pow_right (show 0 < start by omega)
          (show 1 ≤ (x :: xs).length by simp)
      omega
    have deficient := primitive_prefix_deficient hbase extra primitive
    have hSigma : σ 1 base < 2 * base := by
      rw [ArithmeticFunction.sigma_one_apply,
        Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at deficient
      omega
    have headMem := mem_scanPrimeCandidates hbase hstart low primes ordered exponents
      cop within abundant
    have exponentMem := mem_scanExponentCandidates xs hbase hp.two_le he
      (fun y hy => (List.pairwise_cons.mp ordered).1 y hy |>.le) tailExponents (product ▸ within)
    have tailMem := ih (base := base * x.1 ^ x.2) (start := x.1 + 1)
      (Nat.mul_pos hbase (pow_pos hp.pos _)) (by omega) tailLower tailPrimes tailOrder tailExponents
      (copTail.mul_left headTail) (product ▸ within) (product ▸ abundant) (product ▸ primitive)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime copHead,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, ← primePowerSum_eq_sum] at tailMem
    rw [List.length_cons, enumerateSuffix, if_pos hSigma]
    apply List.mem_flatMap.mpr
    refine ⟨x.1, headMem, ?_⟩
    rw [if_pos (Nat.prime_def_minFac.mp hp)]
    exact List.mem_flatMap.mpr ⟨x.2, exponentMem, List.mem_map.mpr ⟨xs, tailMem, by cases x; rfl⟩⟩

/-- For each prime occurring with positive exponent, compute the divisor
sum after dividing the product by that prime. -/
def maximalDivisorSums : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (p, e) :: xs =>
    let tailSigma := (xs.map fun x => primePowerSum x.1 x.2).prod
    (if e = 0 then [] else [(p, primePowerSum p (e - 1) * tailSigma)]) ++
      (maximalDivisorSums xs).map fun (q, sum) => (q, primePowerSum p e * sum)

private theorem mem_maximalDivisorSums_append (front back : List (ℕ × ℕ)) {p value : ℕ}
    (member : (p, value) ∈ maximalDivisorSums front) :
    (p, value * (back.map fun x => primePowerSum x.1 x.2).prod) ∈
      maximalDivisorSums (front ++ back) := by
  induction front generalizing p value with
  | nil => simp [maximalDivisorSums] at member
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    simp only [List.cons_append, maximalDivisorSums, List.mem_append, List.mem_map] at member ⊢
    rcases member with head | ⟨⟨r, sum⟩, hmem, eq⟩
    · left
      split at head
      · simp at head
      · rename_i he
        simp only [if_neg he, List.mem_singleton, Prod.mk.injEq] at head ⊢
        obtain ⟨rfl, rfl⟩ := head
        rw [List.map_append, List.prod_append, Nat.mul_assoc]
        exact ⟨rfl, rfl⟩
    · right
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact ⟨(r, sum * _), ih hmem, by simp [Nat.mul_assoc]⟩

private theorem primePowerSum_ge_power (p e : ℕ) : p ^ e ≤ primePowerSum p e := by
  induction e with
  | zero => simp [primePowerSum]
  | succ e ih =>
    rw [pow_succ', primePowerSum]
    exact (Nat.mul_le_mul_left p ih).trans (Nat.le_add_right _ _)

theorem maximalDivisorSums_spec (xs : List (ℕ × ℕ)) {p value : ℕ}
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun a b => a.1 < b.1))
    (member : (p, value) ∈ maximalDivisorSums xs) :
    let n := (xs.map fun x => x.1 ^ x.2).prod
    p.Prime ∧ p ∣ n ∧ σ 1 (n / p) = value := by
  induction xs generalizing p value with
  | nil => simp [maximalDivisorSums] at member
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    let tail := (xs.map fun x => x.1 ^ x.2).prod
    have hq : q.Prime := primes (q, e) (by simp)
    have tailPrimes : ∀ y ∈ xs, y.1.Prime := fun y hy => primes y (by simp [hy])
    have tailOrdered := (List.pairwise_cons.mp ordered).2
    have cop : Nat.Coprime (q ^ e) tail :=
      head_coprime_factorProduct (q, e) xs primes ordered
    change p.Prime ∧ p ∣ q ^ e * tail ∧ σ 1 (q ^ e * tail / p) = value
    simp only [maximalDivisorSums, List.mem_append, List.mem_map] at member
    rcases member with head | ⟨⟨r, sum⟩, hmem, eq⟩
    · split at head
      · simp at head
      · rename_i he
        simp only [List.mem_singleton, Prod.mk.injEq] at head
        obtain ⟨rfl, rfl⟩ := head
        obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
        have reduced : (p ^ (k + 1) * tail) / p = p ^ k * tail := by
          rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
        have copReduced : Nat.Coprime (p ^ k) tail :=
          cop.of_dvd_left (Nat.pow_dvd_pow p (by omega))
        refine ⟨hq, ⟨p ^ k * tail, by rw [pow_succ', mul_assoc]⟩, ?_⟩
        rw [reduced, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime copReduced,
          ArithmeticFunction.sigma_one_apply_prime_pow hq, ← primePowerSum_eq_sum,
          sigma_of_prime_powers xs tailPrimes tailOrdered]
        simp
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      obtain ⟨hr, dvd, sigma⟩ := ih tailPrimes tailOrdered hmem
      have reducedCop : Nat.Coprime (q ^ e) (tail / r) :=
        cop.of_dvd_right (Nat.div_dvd_of_dvd dvd)
      refine ⟨hr, dvd_mul_of_dvd_right dvd _, ?_⟩
      rw [Nat.mul_div_assoc _ dvd, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime reducedCop,
        ArithmeticFunction.sigma_one_apply_prime_pow hq, ← primePowerSum_eq_sum, sigma]

/-- Test the deficiency of the maximal proper divisors using only the factor list. -/
def checkMaximalDeficiency (xs : List (ℕ × ℕ)) : Bool :=
  let n := (xs.map fun x => x.1 ^ x.2).prod
  (maximalDivisorSums xs).all fun (p, value) => value < 2 * (n / p)

theorem checkMaximalDeficiency_of_primitive (xs : List (ℕ × ℕ))
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun a b => a.1 < b.1))
    (primitive : ∀ d ∈ ((xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).properDivisors, d.Deficient) :
    checkMaximalDeficiency xs = true := by
  let n := (xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have positive : 0 < n := by
    apply List.prod_pos_iff_forall_pos_nat.mpr
    intro x h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact pow_pos (primes y hy).pos _
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨p, value⟩ := x
  obtain ⟨prime, dvd, sigma⟩ := maximalDivisorSums_spec xs primes ordered hx
  have deficient := (proper_divisors_deficient_iff positive).mp primitive p prime dvd
  change σ 1 (n / p) = value at sigma
  change decide (value < 2 * (n / p)) = true
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at sigma
  unfold Nat.Deficient at deficient
  exact decide_eq_true (by omega)

/-- The fixed prefix of the four-slot branch. -/
def fixedPrimePrefix : List (ℕ × ℕ) := [(3, 3), (7, 3), (13, 2)]

/-- The abundant continuations satisfying the maximal-proper-divisor filter. -/
def fixedPrimeCandidates : List (List (ℕ × ℕ)) :=
  ((enumerateSuffix (10 ^ 21) 4 (27 * 343 * 169) (40 * 400 * 183) 31).map
    (fixedPrimePrefix ++ ·)).filter checkMaximalDeficiency

/-- If a divisor obtained by removing a prefix prime is already nondeficient
after adjoining any eligible final prime, the prefix search is empty. -/
theorem FinalPrimePrefix.no_candidate_of_divisor_cutoff (state : FinalPrimePrefix)
    (d value stop : ℕ)
    (base_eq : ((fixedPrimePrefix ++ state.factors).map fun x => x.1 ^ x.2).prod = state.base)
    (divides : d ∣ state.base)
    (divisor : (d, value) ∈ maximalDivisorSums (fixedPrimePrefix ++ state.factors))
    (starts : state.start ≤ stop)
    (cutoff : 10 ^ 21 ≤ state.base * stop ∨ state.baseSigma * stop ≤ 2 * state.base * (stop - 1))
    (overlap : (2 * (state.base / d) - value) * (stop - 1) ≤ value)
    {p e : ℕ}
    (member : [(p, e)] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [(p, e)]) = true) :
    False := by
  obtain ⟨_, upper, exponent⟩ := finalPrime_bounds starts cutoff member
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have found := mem_maximalDivisorSums_append (fixedPrimePrefix ++ state.factors) [(p, k + 1)] divisor
  have strict := List.all_eq_true.mp deficient _ found
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    decide_eq_true_eq] at strict
  have product : (((fixedPrimePrefix ++ state.factors) ++ [(p, k + 1)]).map
      fun x => x.1 ^ x.2).prod = state.base * p ^ (k + 1) := by
    rw [List.map_append, List.prod_append, base_eq]
    simp
  change value * primePowerSum p (k + 1) <
    2 * ((((fixedPrimePrefix ++ state.factors) ++ [(p, k + 1)]).map
      fun x => x.1 ^ x.2).prod / d) at strict
  rw [product, Nat.mul_comm state.base, Nat.mul_div_assoc _ divides,
    Nat.mul_comm (p ^ (k + 1))] at strict
  have power := primePowerSum_ge_power p k
  have sum : (p + 1) * p ^ k ≤ primePowerSum p (k + 1) := by
    rw [primePowerSum_eq_sum, Finset.sum_range_succ, ← primePowerSum_eq_sum, pow_succ',
      Nat.add_mul, Nat.one_mul]
    omega
  have le := Nat.mul_le_mul_left value sum
  have gap := (Nat.mul_le_mul_left (2 * (state.base / d) - value)
    (show p ≤ stop - 1 by omega)).trans overlap
  have small : 2 * (state.base / d) * p ≤ value * (p + 1) := by
    by_cases h : value ≤ 2 * (state.base / d)
    · have eq := Nat.sub_add_cancel h
      rw [← eq, Nat.add_mul]
      rw [Nat.mul_succ]
      nlinarith
    · have t := Nat.mul_le_mul_right p (show 2 * (state.base / d) ≤ value by omega)
      exact t.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have large := Nat.mul_le_mul_right (p ^ k) small
  rw [pow_succ'] at strict
  exact (not_lt_of_ge ((by simpa only [Nat.mul_assoc] using large :
    2 * (state.base / d * (p * p ^ k)) ≤ value * ((p + 1) * p ^ k)).trans le)) strict

/-- The arithmetic premises for a divisor-cutoff certificate. -/
def FinalPrimePrefix.checkDivisorCutoff (state : FinalPrimePrefix) (d value stop : ℕ) : Bool :=
  let factors := fixedPrimePrefix ++ state.factors
  decide (((factors.map fun x => x.1 ^ x.2).prod = state.base) ∧ d ∣ state.base ∧
    (d, value) ∈ maximalDivisorSums factors ∧ state.start ≤ stop ∧
    (10 ^ 21 ≤ state.base * stop ∨ state.baseSigma * stop ≤ 2 * state.base * (stop - 1)) ∧
    (2 * (state.base / d) - value) * (stop - 1) ≤ value)

theorem FinalPrimePrefix.no_candidate_of_checked_divisor (state : FinalPrimePrefix)
    {d value stop p e : ℕ} (checked : state.checkDivisorCutoff d value stop = true)
    (member : [(p, e)] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [(p, e)]) = true) :
    False := by
  simp only [FinalPrimePrefix.checkDivisorCutoff, decide_eq_true_eq] at checked
  obtain ⟨base, divides, divisor, starts, cutoff, overlap⟩ := checked
  exact state.no_candidate_of_divisor_cutoff d value stop base divides divisor starts cutoff
    overlap member deficient

/-- The eligible full factorizations for one final-prime search. -/
def FinalPrimePrefix.candidates (state : FinalPrimePrefix) : List (List (ℕ × ℕ)) :=
  ((enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start).map
    (fun last => fixedPrimePrefix ++ state.factors ++ last)).filter checkMaximalDeficiency

theorem FinalPrimePrefix.mem_candidates {state : FinalPrimePrefix} {last : ℕ × ℕ}
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [last]) = true) :
    fixedPrimePrefix ++ state.factors ++ [last] ∈ state.candidates :=
  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨[last], member, rfl⟩, deficient⟩

/-- An empty replay excludes all eligible candidates for its listed states. -/
theorem FinalPrimePrefix.no_candidate_of_empty_batch (states : List FinalPrimePrefix)
    (empty : states.all (fun state => state.candidates.isEmpty) = true)
    {state : FinalPrimePrefix} (found : state ∈ states) {last : ℕ × ℕ}
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [last]) = true) :
    False := by
  have candidate := state.mem_candidates member deficient
  rw [List.isEmpty_iff.mp (List.all_eq_true.mp empty state found)] at candidate
  exact List.not_mem_nil candidate

/-- The eligible full factorizations for one bounded final-prime search. -/
def FinalPrimePrefix.intervalCandidates (state : FinalPrimePrefix) (width i : ℕ) :
    List (List (ℕ × ℕ)) :=
  ((enumerateFinalInterval (10 ^ 21) state.base state.baseSigma (state.start + width * i)
    (state.start + width * (i + 1))).map
    (fun last => fixedPrimePrefix ++ state.factors ++ last)).filter checkMaximalDeficiency

/-- Empty intervals with a verified cutoff exclude the entire prefix state. -/
theorem FinalPrimePrefix.no_candidate_of_empty_intervals (state : FinalPrimePrefix)
    {width count : ℕ} (width_pos : 0 < width)
    (cutoff : let stop := state.start + width * count
      10 ^ 21 ≤ state.base * stop ∨ state.baseSigma * stop ≤ 2 * state.base * (stop - 1))
    (empty : ∀ i < count, (state.intervalCandidates width i).isEmpty = true)
    (last : ℕ × ℕ)
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [last]) = true) :
    False := by
  obtain ⟨i, hi, covered⟩ := mem_finalInterval_cover width_pos cutoff member
  have candidate : fixedPrimePrefix ++ state.factors ++ [last] ∈
      state.intervalCandidates width i :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨[last], covered, rfl⟩, deficient⟩
  rw [List.isEmpty_iff.mp (empty i hi)] at candidate
  exact List.not_mem_nil candidate

private theorem factorProducts_coprime_of_append (front tail : List (ℕ × ℕ))
    (primes : ∀ x ∈ front ++ tail, x.1.Prime)
    (ordered : (front ++ tail).Pairwise (fun a b => a.1 < b.1)) :
    Nat.Coprime ((front.map fun x : ℕ × ℕ => x.1 ^ x.2).prod)
      ((tail.map fun x : ℕ × ℕ => x.1 ^ x.2).prod) := by
  induction front with
  | nil => simp
  | cons x front ih =>
    have head := head_coprime_factorProduct x (front ++ tail) primes ordered
    have tailDvd : (tail.map fun x : ℕ × ℕ => x.1 ^ x.2).prod ∣
        ((front ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod := by
      rw [List.map_append, List.prod_append]
      exact dvd_mul_left _ _
    exact (head.of_dvd_right tailDvd).mul_left
      (ih (fun y hy => primes y (by simp [hy])) (List.pairwise_cons.mp ordered).2)

/-- The filtered fixed-prime enumeration covers every primitive abundant
factorization in the specified branch. -/
theorem mem_fixedPrimeCandidates (tail : List (ℕ × ℕ)) (length : tail.length = 4)
    (lower : ∀ x ∈ tail, 31 ≤ x.1)
    (exponents : ∀ x ∈ tail, 0 < x.2)
    (primes : ∀ x ∈ fixedPrimePrefix ++ tail, x.1.Prime)
    (ordered : (fixedPrimePrefix ++ tail).Pairwise (fun a b => a.1 < b.1))
    (within : (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod) < 10 ^ 21)
    (abundant : (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Abundant)
    (primitive : ∀ d ∈ (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).properDivisors,
      d.Deficient) :
    fixedPrimePrefix ++ tail ∈ fixedPrimeCandidates := by
  have cop := factorProducts_coprime_of_append fixedPrimePrefix tail primes ordered
  have sum : σ 1 (27 * 343 * 169) = 40 * 400 * 183 := by
    change σ 1 ((fixedPrimePrefix.map fun x : ℕ × ℕ => x.1 ^ x.2).prod) = _
    rw [sigma_of_prime_powers fixedPrimePrefix]
    · decide
    · intro x hx
      simp only [fixedPrimePrefix, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    · decide
  have product : (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod) =
      (27 * 343 * 169) * ((tail.map fun x : ℕ × ℕ => x.1 ^ x.2).prod) := by
    rw [List.map_append, List.prod_append]
    rfl
  have mem := mem_enumerateSuffix tail (base := 27 * 343 * 169) (start := 31) (by decide)
    (by decide) lower (fun x hx => primes x (by simp [hx]))
    (ordered.sublist (List.sublist_append_right fixedPrimePrefix tail)) exponents
    cop (product ▸ within) (product ▸ abundant) (product ▸ primitive)
  rw [length, sum] at mem
  exact List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨tail, mem, rfl⟩,
      checkMaximalDeficiency_of_primitive (fixedPrimePrefix ++ tail) primes ordered primitive⟩


theorem exceptional_case_1 : Nat.Pseudoperfect 26950082698045143 := by
  apply pseudoperfect_of_excess (n := 26950082698045143) (excess := 8308208517714) (by decide)
    (witness := {7593711664707, 692039203401, 22323845271, 132093759, 1681533, 28987, 49, 7})
  · rewrite [show (26950082698045143 : ℕ) = 3^3 * 7^3 * 13^2 * 31^2 * 41^1 * 101^1 * 4327^1 by decide,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^2 * 41^1 * 101^1) (4327^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^2 * 41^1) (101^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^2) (41^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2) (31^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3) (13^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3) (7^3))]
    rewrite [ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 3),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 7),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 13),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 31),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 41),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 101),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 4327)]
    norm_num [Finset.sum_range_succ]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

theorem exceptional_case_2 : Nat.Pseudoperfect 44143050654022355217 := by
  apply pseudoperfect_of_excess (n := 44143050654022355217) (excess := 864261409369566) (by decide)
    (witness := {847096594846047, 16850621454093, 309652734807, 4425074199, 113463441, 1772281, 23653, 1029, 13, 3})
  · rewrite [show (44143050654022355217 : ℕ) = 3^3 * 7^3 * 13^2 * 31^3 * 41^2 * 109^1 * 5167^1 by decide,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^3 * 41^2 * 109^1) (5167^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^3 * 41^2) (109^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^3) (41^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2) (31^3)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3) (13^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3) (7^3))]
    rewrite [ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 3),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 7),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 13),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 31),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 41),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 109),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 5167)]
    norm_num [Finset.sum_range_succ]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

theorem exceptional_case_3 : Nat.Pseudoperfect 23402337571366299 := by
  apply pseudoperfect_of_excess (n := 23402337571366299) (excess := 14357989299402) (by decide)
    (witness := {12908073674223, 1418581413067, 30517211907, 782492613, 34193957, 311799, 1833, 3})
  · rewrite [show (23402337571366299 : ℕ) = 3^3 * 7^3 * 13^2 * 37^1 * 47^1 * 53^2 * 3061^1 by decide,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^1 * 47^1 * 53^2) (3061^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^1 * 47^1) (53^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^1) (47^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2) (37^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3) (13^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3) (7^3))]
    rewrite [ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 3),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 7),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 13),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 37),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 47),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 53),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 3061)]
    norm_num [Finset.sum_range_succ]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

theorem exceptional_case_4 : Nat.Pseudoperfect 1452078494981598393 := by
  apply pseudoperfect_of_excess (n := 1452078494981598393) (excess := 25033348163214) (by decide)
    (witness := {24667105423779, 354863008773, 11325352311, 53195233, 1181817, 1281, 13, 7})
  · rewrite [show (1452078494981598393 : ℕ) = 3^3 * 7^3 * 13^2 * 37^3 * 43^1 * 61^1 * 6983^1 by decide,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^3 * 43^1 * 61^1) (6983^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^3 * 43^1) (61^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^3) (43^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2) (37^3)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3) (13^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3) (7^3))]
    rewrite [ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 3),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 7),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 13),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 37),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 43),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 61),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 6983)]
    norm_num [Finset.sum_range_succ]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

set_option maxRecDepth 8192 in
/-- A complete kernel replay on the first primitive abundant candidate
of the fixed-prime branch. -/
theorem first_candidate_pseudoperfect : Nat.Pseudoperfect 75463982626851 := by
  let factors : List (ℕ × ℕ) :=
    [(3, 3), (7, 3), (13, 2), (31, 1), (37, 1), (127, 1), (331, 1)]
  have checked : checkFactoredCandidate factors 1000 = true := by decide +kernel
  have primes : ∀ x ∈ factors, x.1.Prime := by
    intro x h
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have ordered : factors.Pairwise (fun x y => x.1 < y.1) := by decide
  exact checkFactoredCandidate_sound factors primes ordered checked

/-- Replay the bounded greedy-and-bitset verifier, using the four explicit
certificates for its exceptions. -/
def checkFixedPrimeCandidate (xs : List (ℕ × ℕ)) : Bool :=
  let n := (xs.map fun x => x.1 ^ x.2).prod
  decide (n ∈ [26950082698045143, 44143050654022355217,
    23402337571366299, 1452078494981598393]) ||
    checkFactoredCandidateReserves xs [0, 100, 1000, 10000, 100000, 1000000]

theorem checkFixedPrimeCandidate_sound (xs : List (ℕ × ℕ))
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun a b => a.1 < b.1))
    (accepted : checkFixedPrimeCandidate xs = true) :
    ((xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  simp only [checkFixedPrimeCandidate, Bool.or_eq_true, decide_eq_true_eq] at accepted
  rcases accepted with exception | checked
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at exception
    rcases exception with h | h | h | h <;> rw [h]
    · exact exceptional_case_1
    · exact exceptional_case_2
    · exact exceptional_case_3
    · exact exceptional_case_4
  · exact checkFactoredCandidateReserves_sound xs primes ordered checked

/-- Verify a supplied excess representation using the factorization and
divisibility tests on the witness entries. -/
def checkExcessWitness (xs : List (ℕ × ℕ)) (witness : List ℕ) : Bool :=
  let n := (xs.map fun x => x.1 ^ x.2).prod
  let sigma := (xs.map fun x => primePowerSum x.1 x.2).prod
  decide (0 < n ∧ sigma = 2 * n + witness.sum) &&
    decide witness.Nodup &&
    witness.all fun d => d < n ∧ n % d = 0

theorem checkExcessWitness_sound (xs : List (ℕ × ℕ)) (witness : List ℕ)
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun a b => a.1 < b.1))
    (accepted : checkExcessWitness xs witness = true) :
    ((xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  simp only [checkExcessWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  obtain ⟨⟨⟨positive, equality⟩, distinct⟩, proper⟩ := accepted
  refine pseudoperfect_of_excess positive ?_ witness.toFinset ?_ (List.sum_toFinset _ distinct)
  rw [sigma_of_prime_powers xs primes ordered]
  simpa only [List.map_id_fun', id_eq] using equality
  intro d hd
  obtain ⟨lt, mod⟩ := proper d (List.mem_toFinset.mp hd)
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero mod, lt⟩

/-- A batch whose factor lists cover a candidate proves pseudoperfectness
for that candidate once every supplied witness passes replay. -/
theorem pseudoperfect_of_witness_batch {α : Type} (rows : List α)
    (factors : α → List (ℕ × ℕ)) (witness : α → List ℕ)
    (accepted : rows.all (fun row => checkExcessWitness (factors row) (witness row)) = true)
    (xs : List (ℕ × ℕ)) (covered : xs ∈ rows.map factors)
    (primes : ∀ x ∈ xs, x.1.Prime)
    (ordered : xs.Pairwise (fun a b => a.1 < b.1)) :
    ((xs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp covered
  exact checkExcessWitness_sound _ _ primes ordered (List.all_eq_true.mp accepted row member)

/-- Witness rows for all consecutive final-prime intervals of one prefix. -/
structure FinalPrimeWitnessCover where
  state : FinalPrimePrefix
  width : ℕ
  intervals : List (List ((ℕ × ℕ) × List ℕ))

private def FinalPrimeWitnessCover.factors (cover : FinalPrimeWitnessCover)
    (row : (ℕ × ℕ) × List ℕ) : List (ℕ × ℕ) :=
  fixedPrimePrefix ++ cover.state.factors ++ [row.1]

def FinalPrimeWitnessCover.checkBounds (cover : FinalPrimeWitnessCover) : Bool :=
  let state := cover.state
  let stop := state.start + cover.width * cover.intervals.length
  decide (0 < cover.width ∧
    (10 ^ 21 ≤ state.base * stop ∨ state.baseSigma * stop ≤ 2 * state.base * (stop - 1)))

def FinalPrimeWitnessCover.checkInterval (cover : FinalPrimeWitnessCover) (i : ℕ)
    (rows : List ((ℕ × ℕ) × List ℕ)) : Bool :=
  decide (rows.map cover.factors = cover.state.intervalCandidates cover.width i) &&
    rows.all fun row => checkExcessWitness (cover.factors row) row.2

def FinalPrimeWitnessCover.check (cover : FinalPrimeWitnessCover) : Bool :=
  cover.checkBounds && cover.intervals.zipIdx.all
    (fun (rows, i) => cover.checkInterval i rows)

theorem FinalPrimeWitnessCover.check_of_intervals (cover : FinalPrimeWitnessCover)
    (bounds : cover.checkBounds = true)
    (intervals : ∀ i (hi : i < cover.intervals.length),
      cover.checkInterval i cover.intervals[i] = true) :
    cover.check = true := by
  simp only [FinalPrimeWitnessCover.check, Bool.and_eq_true]
  refine ⟨bounds, List.all_eq_true.mpr ?_⟩
  intro row member
  obtain ⟨rows, i⟩ := row
  have atIndex := List.mk_mem_zipIdx_iff_getElem?.mp member
  have hi : i < cover.intervals.length := List.getElem?_eq_some_iff.mp atIndex |>.1
  have eq : cover.intervals[i] = rows :=
    Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans atIndex)
  exact eq ▸ intervals i hi

theorem FinalPrimeWitnessCover.sound (cover : FinalPrimeWitnessCover)
    (checked : cover.check = true)
    (last : ℕ × ℕ)
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 cover.state.base
      cover.state.baseSigma cover.state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ cover.state.factors ++ [last]) = true)
    (primes : ∀ x ∈ fixedPrimePrefix ++ cover.state.factors ++ [last], x.1.Prime)
    (ordered : (fixedPrimePrefix ++ cover.state.factors ++ [last]).Pairwise
      (fun a b => a.1 < b.1)) :
    (((fixedPrimePrefix ++ cover.state.factors ++ [last]).map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  simp only [FinalPrimeWitnessCover.check, Bool.and_eq_true] at checked
  have bounds := checked.1
  simp only [FinalPrimeWitnessCover.checkBounds, decide_eq_true_eq] at bounds
  obtain ⟨i, hi, covered⟩ := mem_finalInterval_cover bounds.1 bounds.2 member
  have indexed : (cover.intervals[i], i) ∈ cover.intervals.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have replay := List.all_eq_true.mp checked.2 _ indexed
  simp only [FinalPrimeWitnessCover.checkInterval, Bool.and_eq_true, decide_eq_true_eq] at replay
  apply pseudoperfect_of_witness_batch _ cover.factors Prod.snd replay.2 _ _ primes ordered
  rw [replay.1]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨[last], covered, rfl⟩, deficient⟩

/-- The first candidate also passes a direct replay of its excess witness. -/
theorem first_candidate_witness :
    checkExcessWitness [(3, 3), (7, 3), (13, 2), (31, 1), (37, 1), (127, 1), (331, 1)]
      [347760288603, 28295456553, 764742069, 12212109, 248031, 6253,
        3, 7, 9, 13, 21, 27, 37, 39, 49, 63, 91, 93, 111, 117] = true := by
  decide +kernel

/-- All that remains to exclude weirdness in the fixed branch is the
finite Boolean replay over the verified candidate enumeration. -/
theorem fixedPrimeBranch_not_weird
    (checked : fixedPrimeCandidates.all checkFixedPrimeCandidate = true)
    (tail : List (ℕ × ℕ)) (length : tail.length = 4)
    (lower : ∀ x ∈ tail, 31 ≤ x.1)
    (exponents : ∀ x ∈ tail, 0 < x.2)
    (primes : ∀ x ∈ fixedPrimePrefix ++ tail, x.1.Prime)
    (ordered : (fixedPrimePrefix ++ tail).Pairwise (fun a b => a.1 < b.1))
    (within : (((fixedPrimePrefix ++ tail).map fun x => x.1 ^ x.2).prod) < 10 ^ 21)
    (primitive : ∀ d ∈ (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).properDivisors,
      d.Deficient) :
    ¬ (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Weird := by
  intro weird
  have candidate := mem_fixedPrimeCandidates tail length lower exponents primes ordered
    within weird.1 primitive
  exact weird.2 (checkFixedPrimeCandidate_sound _ primes ordered
    (List.all_eq_true.mp checked _ candidate))

/-- Pseudoperfectness proofs for the individual final-prime searches
suffice to exclude weirdness across the fixed-prime branch. -/
theorem fixedPrimeBranch_not_weird_of_prefixes
    (checked : ∀ state ∈ enumerateFinalPrefixes (10 ^ 21) 3 (27 * 343 * 169)
        (40 * 400 * 183) 31, state.active (10 ^ 21) = true → ∀ last,
      [last] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start →
      let factors := fixedPrimePrefix ++ state.factors ++ [last]
      checkMaximalDeficiency factors = true →
      (∀ x ∈ factors, x.1.Prime) →
      factors.Pairwise (fun a b => a.1 < b.1) →
      ((factors.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect)
    (tail : List (ℕ × ℕ)) (length : tail.length = 4)
    (lower : ∀ x ∈ tail, 31 ≤ x.1)
    (exponents : ∀ x ∈ tail, 0 < x.2)
    (primes : ∀ x ∈ fixedPrimePrefix ++ tail, x.1.Prime)
    (ordered : (fixedPrimePrefix ++ tail).Pairwise (fun a b => a.1 < b.1))
    (within : (((fixedPrimePrefix ++ tail).map fun x => x.1 ^ x.2).prod) < 10 ^ 21)
    (primitive : ∀ d ∈ (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).properDivisors,
      d.Deficient) :
    ¬ (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Weird := by
  intro weird
  have candidate := mem_fixedPrimeCandidates tail length lower exponents primes ordered
    within weird.1 primitive
  obtain ⟨enumerated, deficient⟩ := List.mem_filter.mp candidate
  obtain ⟨suffix, fromSearch, equal⟩ := List.mem_map.mp enumerated
  have sameTail : suffix = tail := (List.append_right_inj _).mp equal
  subst suffix
  obtain ⟨state, found, last, eq, member⟩ := mem_enumerateFinalPrefixes (slots := 3) fromSearch
  apply weird.2
  rw [eq, ← List.append_assoc] at deficient primes ordered ⊢
  exact checked state found (FinalPrimePrefix.active_of_member member)
    last member deficient primes ordered

/-- To cover all active states it suffices to cover the states grouped
by each possible first factor. -/
theorem fixedActivePrefixes_covered {covered : FinalPrimePrefix → Prop}
    (groups : ∀ factor ∈ prefixPrimePowers (10 ^ 21) 2 (27 * 343 * 169)
        (40 * 400 * 183) 31,
      ∀ state ∈ prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) factor,
        state.active (10 ^ 21) = true → covered state)
    {state : FinalPrimePrefix}
    (member : state ∈ enumerateFinalPrefixes (10 ^ 21) 3 (27 * 343 * 169) (40 * 400 * 183) 31)
    (active : state.active (10 ^ 21) = true) : covered state := by
  obtain ⟨factor, choice, found⟩ := mem_prefixesAfterFactor (slots := 2) member
  exact groups factor choice state found active

set_option maxRecDepth 16384 in
/-- Replay the check for the first candidate from the verified enumeration. -/
theorem first_enumerated_replay :
    (fixedPrimeCandidates.take 1).length = 1 ∧
      (fixedPrimeCandidates.take 1).all
        checkFixedPrimeCandidate = true := by decide +kernel


end Erdos470Audit


namespace PrefixCoverage_43_4

open Erdos470Audit

theorem firstChoices :
    prefixPrimePowers (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) 31 =
      [(31, 1), (31, 2), (31, 3), (31, 4), (31, 5), (31, 6), (37, 1), (37, 2), (37, 3), (37, 4), (37, 5), (37, 6), (41, 1), (41, 2), (41, 3), (41, 4), (41, 5), (41, 6), (43, 1), (43, 2), (43, 3), (43, 4), (43, 5), (43, 6), (47, 1), (47, 2), (47, 3), (47, 4), (47, 5), (53, 1), (53, 2), (53, 3), (53, 4), (53, 5), (59, 1), (59, 2), (59, 3), (59, 4), (59, 5)] := by decide +kernel

def activeGroup (factor : ℕ × ℕ) : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) factor).filter
    (fun state => state.active (10 ^ 21))


set_option maxRecDepth 16384 in
def group_43_4 : List FinalPrimePrefix := [⟨[(43, 4), (47, 1), (53, 1)], 13328833369843719, 26564341464576000, 54⟩,
  ⟨[(43, 4), (47, 1), (53, 2)], 706428168601717107, 1408402029871872000, 54⟩,
  ⟨[(43, 4), (47, 1), (59, 1)], 14837757902278857, 29515934960640000, 60⟩,
  ⟨[(43, 4), (47, 1), (59, 2)], 875427716234452563, 1741932094927104000, 60⟩,
  ⟨[(43, 4), (47, 1), (61, 1)], 15340732746423903, 30499799459328000, 62⟩,
  ⟨[(43, 4), (47, 1), (61, 2)], 935784697531858083, 1860979699268352000, 62⟩,
  ⟨[(43, 4), (47, 1), (67, 1)], 16849657278859041, 33451392955392000, 68⟩,
  ⟨[(43, 4), (47, 1), (67, 2)], 1128927037683555747, 2241735260260608000, 68⟩,
  ⟨[(43, 4), (47, 1), (71, 1)], 17855606967149133, 35419121952768000, 72⟩,
  ⟨[(43, 4), (47, 1), (71, 2)], 1267748094667588443, 2515249590895872000, 72⟩,
  ⟨[(43, 4), (47, 1), (73, 1)], 18358581811294179, 36402986451456000, 74⟩,
  ⟨[(43, 4), (47, 1), (73, 2)], 1340176472224475067, 2657909943205632000, 74⟩,
  ⟨[(43, 4), (47, 1), (79, 1)], 19867506343729317, 39354579947520000, 80⟩,
  ⟨[(43, 4), (47, 1), (79, 2)], 1569533001154616043, 3109503748103424000, 80⟩,
  ⟨[(43, 4), (47, 1), (83, 1)], 20873456032019409, 41322308944896000, 84⟩,
  ⟨[(43, 4), (47, 1), (83, 2)], 1732496850657610947, 3430243574675712000, 84⟩,
  ⟨[(43, 4), (47, 1), (89, 1)], 22382380564454547, 44273902440960000, 90⟩,
  ⟨[(43, 4), (47, 1), (89, 2)], 1992031870236454683, 3940869249494784000, 90⟩,
  ⟨[(43, 4), (47, 2), (53, 1)], 626455168382654793, 1249077472615584000, 54⟩,
  ⟨[(43, 4), (47, 2), (59, 1)], 697374621407106279, 1387863858461760000, 60⟩,
  ⟨[(43, 4), (47, 2), (61, 1)], 721014439081923441, 1434125987077152000, 62⟩,
  ⟨[(43, 4), (47, 2), (67, 1)], 791933892106374927, 1572912372923328000, 68⟩,
  ⟨[(43, 4), (47, 2), (71, 1)], 839213527456009251, 1665436630154112000, 72⟩,
  ⟨[(43, 4), (47, 2), (73, 1)], 862853345130826413, 1711698758769504000, 74⟩,
  ⟨[(43, 4), (47, 2), (79, 1)], 933772798155277899, 1850485144615680000, 80⟩,
  ⟨[(43, 4), (47, 2), (83, 1)], 981052433504912223, 1943009401846464000, 84⟩,
  ⟨[(43, 4), (47, 2), (89, 1)], 1051971886529363709, 2081795787692640000, 90⟩,
  ⟨[(43, 4), (53, 1), (59, 1)], 16731939762144243, 33205426830720000, 60⟩,
  ⟨[(43, 4), (53, 1), (59, 2)], 987184445966510337, 1959673606792992000, 60⟩,
  ⟨[(43, 4), (53, 1), (61, 1)], 17299124160860997, 34312274391744000, 62⟩,
  ⟨[(43, 4), (53, 1), (61, 2)], 1055246573812520817, 2093602161676896000, 62⟩,
  ⟨[(43, 4), (53, 1), (67, 1)], 19000677357011259, 37632817074816000, 68⟩,
  ⟨[(43, 4), (53, 1), (67, 2)], 1273045382919754353, 2521952167793184000, 68⟩,
  ⟨[(43, 4), (53, 1), (71, 1)], 20135046154444767, 39846512196864000, 72⟩,
  ⟨[(43, 4), (53, 1), (71, 2)], 1429588276965578457, 2829655789757856000, 72⟩,
  ⟨[(43, 4), (53, 1), (73, 1)], 20702230553161521, 40953359757888000, 74⟩,
  ⟨[(43, 4), (53, 1), (73, 2)], 1511262830380791033, 2990148686106336000, 74⟩,
  ⟨[(43, 4), (53, 1), (79, 1)], 22403783749311783, 44273902440960000, 80⟩,
  ⟨[(43, 4), (53, 1), (79, 2)], 1769898916195630857, 3498191716616352000, 80⟩,
  ⟨[(43, 4), (53, 2), (59, 1)], 886792807393644879, 1760502537339840000, 60⟩,
  ⟨[(43, 4), (53, 2), (61, 1)], 916853580525632841, 1819185955251168000, 62⟩,
  ⟨[(43, 4), (53, 2), (67, 1)], 1007035899921596727, 1995236208985152000, 68⟩,
  ⟨[(43, 4), (53, 2), (71, 1)], 1067157446185572651, 2112603044807808000, 72⟩,
  ⟨[(43, 4), (53, 2), (73, 1)], 1097218219317560613, 2171286462719136000, 74⟩,
  ⟨[(43, 4), (53, 2), (79, 1)], 1187400538713524499, 2347336716453120000, 80⟩,
  ⟨[(43, 4), (59, 1), (61, 1)], 19257515575298091, 38124749324160000, 62⟩,
  ⟨[(43, 4), (59, 1), (61, 2)], 1174708450093183551, 2326224624085440000, 62⟩,
  ⟨[(43, 4), (59, 1), (67, 1)], 21151697435163477, 41814241194240000, 68⟩,
  ⟨[(43, 4), (59, 1), (67, 2)], 1417163728155952959, 2802169075325760000, 68⟩,
  ⟨[(43, 4), (59, 1), (71, 1)], 22414485341740401, 44273902440960000, 72⟩,
  ⟨[(43, 4), (59, 1), (71, 2)], 1591428459263568471, 3144061988619840000, 72⟩,
  ⟨[(43, 4), (59, 1), (73, 1)], 23045879295028863, 45503733064320000, 74⟩,
  ⟨[(43, 4), (59, 1), (73, 2)], 1682349188537106999, 3322387429007040000, 74⟩,
  ⟨[(43, 4), (59, 2), (61, 1)], 1136193418942587369, 2249995622614176000, 62⟩,
  ⟨[(43, 4), (59, 2), (67, 1)], 1247950148674645143, 2467737134480064000, 68⟩,
  ⟨[(43, 4), (59, 2), (71, 1)], 1322454635162683659, 2612898142390656000, 72⟩,
  ⟨[(43, 4), (59, 2), (73, 1)], 1359706878406702917, 2685478646345952000, 74⟩,
  ⟨[(43, 4), (61, 1), (67, 1)], 21868704127880883, 43208049234048000, 68⟩,
  ⟨[(43, 4), (61, 1), (67, 2)], 1465203176568019161, 2895574711169952000, 68⟩,
  ⟨[(43, 4), (61, 1), (71, 1)], 23174298404172279, 45749699188992000, 72⟩,
  ⟨[(43, 4), (61, 1), (71, 2)], 1645375186696231809, 3248864054907168000, 72⟩,
  ⟨[(43, 4), (61, 1), (73, 1)], 23827095542317977, 47020524166464000, 74⟩,
  ⟨[(43, 4), (61, 1), (73, 2)], 1739377974589212321, 3433133676640608000, 74⟩,
  ⟨[(43, 4), (61, 2), (67, 1)], 1333990951800733863, 2636387907296832000, 68⟩,
  ⟨[(43, 4), (61, 2), (71, 1)], 1413632202654509019, 2791469548902528000, 72⟩,
  ⟨[(43, 4), (61, 2), (73, 1)], 1453452828081396597, 2869010369705376000, 74⟩]

set_option maxRecDepth 16384 in
theorem group_43_4_coverage : activeGroup (43, 4) = group_43_4 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_43_4_empty : group_43_4.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_43_5 : List FinalPrimePrefix := [⟨[(43, 5), (47, 1), (53, 1)], 573139834903279917, 1142266690566144000, 54⟩,
  ⟨[(43, 5), (47, 1), (59, 1)], 638023589797990851, 1269185211740160000, 60⟩,
  ⟨[(43, 5), (47, 1), (61, 1)], 659651508096227829, 1311491385464832000, 62⟩,
  ⟨[(43, 5), (47, 1), (67, 1)], 724535262990938763, 1438409906638848000, 68⟩,
  ⟨[(43, 5), (47, 1), (71, 1)], 767791099587412719, 1523022254088192000, 72⟩,
  ⟨[(43, 5), (47, 1), (73, 1)], 789419017885649697, 1565328427812864000, 74⟩,
  ⟨[(43, 5), (47, 1), (79, 1)], 854302772780360631, 1692246948986880000, 80⟩,
  ⟨[(43, 5), (47, 1), (83, 1)], 897558609376834587, 1776859296436224000, 84⟩,
  ⟨[(43, 5), (47, 1), (89, 1)], 962442364271545521, 1903777817610240000, 90⟩,
  ⟨[(43, 5), (53, 1), (59, 1)], 719473409772202449, 1427833363207680000, 60⟩,
  ⟨[(43, 5), (53, 1), (61, 1)], 743862338917022871, 1475427808647936000, 62⟩,
  ⟨[(43, 5), (53, 1), (67, 1)], 817029126351484137, 1618211144968704000, 68⟩,
  ⟨[(43, 5), (53, 1), (71, 1)], 865806984641124981, 1713400035849216000, 72⟩,
  ⟨[(43, 5), (53, 1), (73, 1)], 890195913785945403, 1760994481289472000, 74⟩,
  ⟨[(43, 5), (53, 1), (79, 1)], 963362701220406669, 1903777817610240000, 80⟩,
  ⟨[(43, 5), (59, 1), (61, 1)], 828073169737817913, 1639364231831040000, 62⟩,
  ⟨[(43, 5), (59, 1), (67, 1)], 909522989712029511, 1798012383298560000, 68⟩,
  ⟨[(43, 5), (59, 1), (71, 1)], 963822869694837243, 1903777817610240000, 72⟩,
  ⟨[(43, 5), (59, 1), (73, 1)], 990972809686241109, 1956660534766080000, 74⟩,
  ⟨[(43, 5), (61, 1), (67, 1)], 940354277498877969, 1857946129408512000, 68⟩,
  ⟨[(43, 5), (61, 1), (71, 1)], 996494831379407997, 1967237078197248000, 72⟩,
  ⟨[(43, 5), (61, 1), (73, 1)], 1024565108319673011, 2021882552591616000, 74⟩]

set_option maxRecDepth 16384 in
theorem group_43_5_coverage : activeGroup (43, 5) = group_43_5 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_43_5_empty : group_43_5.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_43_6 : List FinalPrimePrefix := []

set_option maxRecDepth 16384 in
theorem group_43_6_coverage : activeGroup (43, 6) = group_43_6 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_43_6_empty : group_43_6.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


end PrefixCoverage_43_4


namespace WitnessReplay_43_1

open Erdos470Audit

private theorem appendChecks (left right : List FinalPrimeWitnessCover)
    (leftChecked : left.all FinalPrimeWitnessCover.check = true)
    (rightChecked : right.all FinalPrimeWitnessCover.check = true) :
    (left ++ right).all FinalPrimeWitnessCover.check = true := by
  rw [List.all_append, leftChecked, rightChecked]
  rfl

set_option maxRecDepth 16384 in
def witnessBatch_0 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (53, 1)], 167643520317, 333932544000, 54⟩, 1000, [[((157, 1), [96410376153, 23949074331, 888379947, 27650259, 1084713, 6909, 147, 3]), ((163, 1), [100094849127, 12969100053, 85037589, 578487, 27391, 1, 3, 7]), ((167, 1), [102551164443, 5091192561, 87725547, 1501227, 21801, 507, 27, 9]), ((173, 1), [96353252541, 3237951213, 13065507, 356083, 903, 63, 7, 1]), ((179, 1), [91210304367, 263176641, 4013001, 146601, 5733, 27, 53, 91]), ((181, 1), [88464948039, 299898963, 3788811, 17199, 189, 1, 3, 7, 13, 21]), ((191, 1), [72607511067, 2495511837, 120085329, 575211, 3339, 27, 47, 49]), ((193, 1), [67830606753, 4683051009, 1024647, 10647, 579, 3]), ((197, 1), [65139592707, 1920214751, 36739759, 156933, 2709, 197, 43, 3]), ((199, 1), [59679893637, 4590761049, 114466989, 2563239, 28059, 819, 39, 3]), ((211, 1), [43190210973, 4867590861, 75133513, 808353, 10339, 47, 49, 91]), ((223, 1), [31601441277, 274375647, 3950037, 27391, 223, 43]), ((227, 1), [25019775879, 1432850601, 9109737, 71487, 371, 7]), ((229, 1), [22892287509, 802155627, 56617197, 1725633, 27391, 1431, 1, 3, 9, 13]), ((233, 1), [17139508659, 1188961137, 6260943, 97149, 387, 3]), ((239, 1), [9367968519, 837184257, 2673783, 21801, 13, 21, 27, 53]), ((241, 1), [7347170103, 151521279, 163611, 189, 21, 3])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (53, 2)], 8885106576801, 17704608768000, 54⟩, 1000, [[((251, 1), [1216673077347, 21108761401, 125602659, 530901, 9261, 329]), ((257, 1), [842920778973, 1348874009, 12014093, 1183, 27, 1]), ((263, 1), [424946904837, 25313693951, 381803149, 12817467, 133341, 423, 477, 1029]), ((269, 1), [56315677509, 692471871, 20627971, 255619, 7943, 47, 49, 53])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (53, 3)], 470910648570453, 938350448640000, 54⟩, 1000, [[((271, 2), [327343318488823, 1386007854959, 7924541079, 24086751, 70119, 689, 27, 7])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (53, 4)], 24958264374234009, 49732579961856000, 54⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_0_checked : witnessBatch_0.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_4 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (53, 5)], 1322788011834402477, 2635826744162304000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (59, 1)], 186622032051, 371036160000, 60⟩, 1000, [[((127, 1), [86816842749, 3808612899, 6813261, 69797, 329, 1, 3, 7]), ((131, 1), [81220884381, 576034641, 3668679, 134799, 131, 7]), ((137, 1), [66065163801, 2401354221, 86134503, 628719, 16497, 273, 9, 3]), ((139, 1), [62809836453, 1323560511, 3862131, 223587, 6909, 189, 39, 3]), ((149, 1), [36253823697, 5527068729, 263193749, 13950963, 407631, 4023, 9, 1]), ((151, 1), [36740452203, 882249361, 19225773, 709371, 3717, 169, 3, 1]), ((157, 1), [23647828113, 730100397, 16979079, 300027, 8319, 3, 21, 27]), ((163, 1), [10969848981, 174923613, 3001271, 17199, 301, 9]), ((167, 1), [2203002711, 111283263, 1886157, 2773, 59, 3])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (59, 2)], 11010699891009, 21897317376000, 60⟩, 1000, [[((173, 1), [427192438023, 3808612899, 59869719, 209573, 4671, 1])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (59, 3)], 649631293569531, 1291947909120000, 60⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_4_checked : witnessBatch_4.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_8 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (59, 4)], 38328246320602329, 76224932822016000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (59, 5)], 2261366532915537411, 4497271042682880000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (61, 1)], 192948202629, 383404032000, 62⟩, 1000, [[((113, 1), [79865006949, 21438689181, 456142323, 5748197, 260897, 6063, 189, 47]), ((127, 1), [64316067543, 2376993087, 174429801, 5096637, 40131, 147, 381, 507]), ((131, 1), [49854466557, 6577209093, 463214297, 8222739, 22139, 351, 1, 3, 9, 13]), ((137, 1), [41497494129, 439050339, 12304929, 45073, 1183, 1]), ((139, 1), [33820681167, 3118218831, 25106319, 140483, 2303, 27, 7, 1]), ((149, 1), [11700969553, 320087313, 19150523, 197127, 11739, 63, 91, 149]), ((151, 1), [6812059527, 243314253, 288561, 7399, 301, 1])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (61, 2)], 11769840360369, 23393829888000, 62⟩, 1000, [[((157, 1), [480839171631, 14377250979, 31823883, 900081, 1521, 39])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_8_checked : witnessBatch_8.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_12 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (61, 3)], 717960261982509, 1427029807104000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (61, 4)], 43795575980933049, 87048824417280000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (61, 5)], 2671530134836915989, 5309978295638016000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (67, 1)], 211926714363, 420507648000, 68⟩, 1000, [[((97, 1), [75299968107, 19977542559, 686625849, 2749077, 31941, 1, 3, 7, 13, 21]), ((101, 1), [78405121431, 3892452837, 275169349, 10670751, 368433, 11817, 49, 7]), ((103, 1), [72519772689, 3363916101, 8530641, 13377, 387, 27]), ((107, 1), [58594724643, 3740088807, 170830101, 3417687, 48363, 637, 67, 13]), ((109, 1), [54609957129, 1145436201, 60476143, 1664481, 14749, 147, 13, 3]), ((113, 1), [39714293073, 2695904393, 23857561, 368433, 2457, 1, 3, 7, 13, 21])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_12_checked : witnessBatch_12.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_16 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (67, 2)], 14199089862321, 28180196352000, 68⟩, 1000, [[((127, 1), [460844470359, 35449574643, 13857543, 122811, 1029, 67, 13, 1])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (67, 3)], 951339020775507, 1888079339520000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (67, 4)], 63739714391958969, 126501321931776000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (67, 5)], 4270560864261250923, 8475588575612928000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_16_checked : witnessBatch_16.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_20 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (71, 1)], 224579055519, 445243392000, 72⟩, 1000, [[((89, 1), [93838196907, 2892970899, 101868599, 357201, 3913, 91, 7, 1]), ((97, 1), [63510695001, 1919479107, 82901091, 2548481, 21371, 213, 49, 1]), ((101, 1), [45638802027, 4124838081, 92011101, 1075347, 42441, 27, 47, 91]), ((103, 1), [41380398423, 642599181, 4133493, 197451, 2457, 71, 9, 1]), ((107, 1), [26034625071, 328911687, 4839289, 78819, 21, 47]), ((109, 1), [18502733977, 35529039, 753081, 117, 301, 343]), ((113, 1), [2856853909, 22433229, 833469, 19383, 639, 13, 21, 43])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (71, 2)], 15945112941849, 31618464768000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (71, 3)], 1132103018871279, 2244917182464000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (71, 4)], 80379314339860809, 159389126138880000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_20_checked : witnessBatch_20.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_24 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (71, 5)], 5706931318130117439, 11316627962044416000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (73, 1)], 230905226097, 457611264000, 74⟩, 1000, [[((89, 1), [76968408699, 6657131559, 255708999, 2228471, 35217, 1677, 91, 21]), ((97, 1), [44177133987, 5920646823, 186039113, 6031557, 153811, 3783, 13, 21, 27, 47]), ((101, 1), [32986460871, 501525297, 5218551, 51611, 73, 3]), ((103, 1), [25061368059, 33420933, 89817, 1183, 1, 3, 9, 13]), ((107, 1), [8003517717, 291516043, 3073941, 18963, 559, 3, 7, 9]), ((109, 2), [434011231017, 12453572313, 217950187, 1344733, 8541, 273, 21, 1])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (73, 2)], 16856081505081, 33411806208000, 74⟩, 1000, [[((109, 1), [645350503707, 26521253577, 1021766473, 20899333, 342151, 6909, 189, 3])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (73, 3)], 1230493949870913, 2439068037120000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_24_checked : witnessBatch_24.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_28 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (73, 4)], 89826058340576649, 178051972893696000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (73, 5)], 6557302258862095377, 12997794027423744000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (79, 1)], 249883737831, 494714880000, 80⟩, 1000, [[((83, 1), [68904818073, 6407275329, 36167859, 1174201, 4563, 7, 9, 13]), ((89, 1), [43865192637, 1072979817, 95074161, 614901, 4563, 3]), ((97, 1), [4407841893, 201722073, 3502863, 33417, 507, 3, 9, 21])]]⟩,
  ⟨⟨[(43, 1), (47, 1), (79, 2)], 19740815288649, 39088659456000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_28_checked : witnessBatch_28.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_32 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (79, 3)], 1559524407803271, 3088010280960000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (79, 4)], 123202428216458409, 243952818379776000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (79, 5)], 9732991829100214311, 19272272658186240000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (83, 1)], 262536078987, 519450624000, 84⟩, 1000, [[((89, 1), [18412695847, 678387801, 42349671, 659269, 7553, 169, 3, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_32_checked : witnessBatch_32.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_36 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 1), (83, 2)], 21790494555921, 43120585728000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (83, 3)], 1808611048141443, 3579014799360000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 1), (83, 4)], 150114716995739769, 297058234530816000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (53, 1)], 7879245454899, 15701786496000, 54⟩, 1000, [[((251, 1), [1382033968679, 86585114889, 353190383, 6238827, 119727, 189, 7, 1]), ((257, 1), [1125606493557, 3045478527, 100026199, 145089, 6321, 189, 3, 7, 9, 13]), ((263, 1), [764947048593, 23314786677, 263176641, 655133, 39, 43]), ((269, 1), [439460300097, 8764165529, 74578049, 139167, 1431, 9, 13, 43]), ((271, 1), [322208468127, 12369302127, 303509973, 9011639, 62699, 2107, 63, 7]), ((277, 2), [13927860126453, 292058208351, 3739556457, 21517587, 169247, 3087, 63, 13])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_36_checked : witnessBatch_36.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_40 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 2), (53, 2)], 417600009109647, 832485458112000, 54⟩, 1000, [[((277, 1), [76052072664939, 4402816675803, 97352736117, 65498589, 808353, 7479, 49, 53, 63, 117]), ((281, 1), [64018332002079, 5661485143041, 14108364543, 141710499, 739557, 2597, 63, 7]), ((283, 1), [61842387534291, 2323238172129, 97638533811, 1674953329, 8472737, 80613, 849, 39]), ((293, 1), [36644744734689, 473419935807, 1172760309, 9221823, 21801, 129, 141, 159]), ((307, 2), [550567001812569, 10190846260413, 184943231343, 2736440721, 18310401, 86151, 2149, 47])]]⟩,
  ⟨⟨[(43, 1), (47, 2), (53, 3)], 22132800482811291, 44122020053760000, 54⟩, 1000, [[((307, 1), [41530030060467, 1148043832299, 2013607323, 24264513, 176967, 5733, 21, 3])]]⟩,
  ⟨⟨[(43, 1), (47, 2), (53, 4)], 1173038425588998423, 2338467353623104000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (59, 1)], 8771235506397, 17446429440000, 60⟩, 1000, [[((173, 1), [827836193457, 3314447661, 86570757, 132741, 2021, 1]), ((179, 1), [248386514103, 6368884977, 230440483, 1996029, 73927, 351, 3, 1]), ((181, 1), [62207344017, 683597187, 13551651, 269451, 1911, 9, 21, 39])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_40_checked : witnessBatch_40.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_44 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 2), (59, 2)], 517502894877423, 1029630110784000, 60⟩, 1000, [[((191, 1), [2806685774529, 67994073693, 747187623, 304263, 12033, 273])]]⟩,
  ⟨⟨[(43, 1), (47, 2), (59, 3)], 30532670797767957, 60748467310080000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (59, 4)], 1801427577068309463, 3584159862068544000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (61, 1)], 9068565523563, 18027977088000, 62⟩, 1000, [[((157, 1), [864459494353, 26092048073, 251616521, 2315593, 29939, 169, 183, 387]), ((163, 1), [233851634289, 1998731917, 31253131, 129259, 1833, 3, 9, 21])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_44_checked : witnessBatch_44.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_48 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 2), (61, 2)], 553182496937343, 1099997376192000, 62⟩, 1000, [[((167, 1), [35219777731047, 1307760040041, 77509107039, 175206213, 1068249, 30561, 141, 147]), ((173, 2), [817953606582567, 5046699993153, 113521924089, 3793041, 5733, 27, 47, 49])]]⟩,
  ⟨⟨[(43, 1), (47, 2), (61, 3)], 33744132313177923, 67100130721536000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (61, 4)], 2058392071103853303, 4093108264787520000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (67, 1)], 9960555575061, 19772620032000, 68⟩, 1000, [[((127, 1), [899069337621, 14878215989, 299661453, 808353, 6909, 169, 9, 3]), ((131, 1), [309128827371, 11030515587, 124168219, 46389, 441, 1, 3, 7])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_48_checked : witnessBatch_48.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_52 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 2), (67, 2)], 667357223529087, 1325056315968000, 68⟩, 1000, [[((137, 1), [1890452197413, 1898483391, 5847023, 86151, 67, 117])]]⟩,
  ⟨⟨[(43, 1), (47, 2), (67, 3)], 44712933976448829, 88779063943680000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (67, 4)], 2995766576422071543, 5948197575000384000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (71, 1)], 10555215609393, 20935715328000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_52_checked : witnessBatch_52.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_56 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 2), (71, 2)], 749420308266903, 1486726562112000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (71, 3)], 53208841886950113, 105557876683776000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (71, 4)], 3777827773973458023, 7494609535321920000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (73, 1)], 10852545626559, 21517262976000, 74⟩, 1000, [[((109, 1), [1018886712571, 24608946999, 474579351, 10527111, 3913, 189, 3, 1]), ((113, 1), [286728467571, 5920646823, 18292729, 249617, 4859, 63, 3, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_56_checked : witnessBatch_56.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_60 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 2), (73, 2)], 792235830738807, 1571050971072000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (73, 3)], 57833215643932911, 114687011662080000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (73, 4)], 4221824742007102503, 8372152142105664000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (79, 1)], 11744535678057, 23261905920000, 80⟩, 1000, [[((101, 1), [306431956467, 11435769891, 323679447, 5427513, 39087, 13, 21, 47]), ((103, 2), [8807364035379, 419398287399, 13189057609, 150623109, 1886157, 56889, 3, 7, 9, 13])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_60_checked : witnessBatch_60.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_64 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 2), (79, 2)], 927818318566503, 1837981341504000, 80⟩, 1000, [[((103, 1), [19201383727617, 282835439523, 1653438709, 18942833, 166803, 819, 7, 9, 13, 49])]]⟩,
  ⟨⟨[(43, 1), (47, 2), (79, 3)], 73297647166753737, 145200816752640000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (79, 4)], 5790514126173545223, 11470864814232384000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (83, 1)], 12339195712389, 24425001216000, 84⟩, 1000, [[((97, 2), [9278309954277, 222539438067, 792814659, 2568657, 129, 9])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_64_checked : witnessBatch_64.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_68 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 2), (83, 2)], 1024153244128287, 2027565874752000, 84⟩, 1000, [[((97, 1), [15716320942959, 9941624381, 101605861, 628719, 6321, 13, 21, 47])]]⟩,
  ⟨⟨[(43, 1), (47, 2), (83, 3)], 85004719262647821, 168288258378240000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (83, 4)], 7055391698799769143, 13967925736167744000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (89, 1)], 13231185763887, 26169644160000, 90⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_68_checked : witnessBatch_68.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_72 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 2), (89, 2)], 1177575532985943, 2329389104064000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (89, 3)], 104804222435748927, 207315921035520000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 2), (89, 4)], 9327575796781654503, 18451117262935104000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (53, 1)], 370324536380253, 737990922240000, 54⟩, 1000, [[((277, 1), [1667071271957, 16076264789, 79565031, 934407, 23373, 277, 3, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_72_checked : witnessBatch_72.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_76 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 3), (53, 2)], 19627200428153409, 39127185377280000, 54⟩, 1000, [[((307, 1), [71894507062833, 138723883389, 85031037, 67257, 2303, 7, 21, 27])]]⟩,
  ⟨⟨[(43, 1), (47, 3), (53, 3)], 1040241622692130677, 2073754491494400000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (59, 1)], 412248068800659, 819989913600000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (59, 2)], 24322636059238881, 48393071400960000, 60⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_76_checked : witnessBatch_76.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_80 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 3), (59, 3)], 1435035527495093979, 2855204879155200000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (61, 1)], 426222579607461, 847322910720000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (61, 2)], 25999577356055121, 51700364052480000, 62⟩, 1000, [[((173, 1), [9370505308437, 209034910959, 393320863, 2880969, 11163, 15743])]]⟩,
  ⟨⟨[(43, 1), (47, 3), (61, 3)], 1585974218719362381, 3153735873699840000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_80_checked : witnessBatch_80.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_84 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 3), (67, 1)], 468146112027867, 929321902080000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (67, 2)], 31365789505867089, 62278233937920000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (67, 3)], 2101507896893094963, 4172655340339200000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (71, 1)], 496095133641471, 983987896320000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_84_checked : witnessBatch_84.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_88 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 3), (71, 2)], 35222754488544441, 69876807137280000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (71, 3)], 2500815568686655311, 4961266973245440000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (73, 1)], 510069644448273, 1011320893440000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (73, 2)], 37235084044723929, 73840091719680000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_88_checked : witnessBatch_88.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_92 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 3), (73, 3)], 2718161135264846817, 5390340362035200000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (79, 1)], 551993176868679, 1093319884800000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (79, 2)], 43607460972625641, 86385937397760000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (79, 3)], 3444989416837425639, 6824502720921600000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_92_checked : witnessBatch_92.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_96 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 3), (83, 1)], 579942198482283, 1147985879040000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (83, 2)], 48135202474029489, 95296494458880000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (83, 3)], 3995221805344447587, 7909622706585600000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (89, 1)], 621865730902689, 1229984870400000, 90⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_96_checked : witnessBatch_96.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_100 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 3), (89, 2)], 55346050050339321, 109482319964160000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 3), (89, 3)], 4925798454480199569, 9743940143308800000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (53, 1)], 17405253209871891, 34685580302208000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (53, 2)], 922478420123210223, 1838978081578176000, 54⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_100_checked : witnessBatch_100.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_104 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 4), (59, 1)], 19375659233630973, 38539533669120000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (59, 2)], 1143163894784227407, 2274474812039232000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (61, 1)], 20032461241550667, 39824184791424000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (61, 2)], 1221980135734590687, 2429917597838016000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_104_checked : witnessBatch_104.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_108 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 4), (67, 1)], 22002867265309749, 43678138158336000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (67, 2)], 1474192106775753183, 2927077582169664000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (71, 1)], 23316471281149137, 46247440402944000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (71, 2)], 1655469460961588727, 3284210594170176000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_108_checked : witnessBatch_108.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_112 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 4), (73, 1)], 23973273289068831, 47532091525248000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (73, 2)], 1750048950102024663, 3470485006904256000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (79, 1)], 25943679312827913, 51386044892160000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (79, 2)], 2049550665713405127, 4060139872041792000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_112_checked : witnessBatch_112.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_116 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 4), (83, 1)], 27257283328667301, 53955347136768000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (83, 2)], 2262354516279385983, 4478936137912896000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (89, 1)], 29227689352426383, 57809300503680000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 4), (89, 2)], 2601264352365948087, 5145670070388672000, 90⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_116_checked : witnessBatch_116.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_120 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 5), (53, 1)], 818046900863978877, 1630222281160704000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 5), (59, 1)], 910655983980655731, 1811358090178560000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 5), (61, 1)], 941525678352881349, 1871736693184512000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 5), (67, 1)], 1034134761469558203, 2052872502202368000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_120_checked : witnessBatch_120.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_124 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 5), (71, 1)], 1095874150214009439, 2173629708214272000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 5), (73, 1)], 1126743844586235057, 2234008311220224000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 5), (79, 1)], 1219352927702911911, 2415144120238080000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (47, 5), (83, 1)], 1281092316447363147, 2535901326249984000, 84⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_124_checked : witnessBatch_124.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_128 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (47, 5), (89, 1)], 1373701399564040001, 2717037135267840000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (59, 1)], 210446121249, 417415680000, 60⟩, 1000, [[((97, 1), [74773896561, 5396054391, 19109097, 56889, 689, 63, 3, 1]), ((101, 1), [61968099843, 4294818801, 19897101, 51207, 707, 43]), ((103, 1), [58425742557, 872517429, 31296447, 182133, 4017, 27, 43, 53]), ((107, 1), [44413678449, 986192571, 23495157, 124313, 2107, 117]), ((109, 1), [36010403793, 2445221961, 14656249, 84429, 1239, 43, 3, 1]), ((113, 1), [23382902361, 1175095701, 6020301, 98943, 413, 7])]]⟩,
  ⟨⟨[(43, 1), (53, 1), (59, 2)], 12416321153691, 24634482048000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (59, 3)], 732562948067769, 1453441397760000, 60⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_128_checked : witnessBatch_128.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_132 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 1), (59, 4)], 43221213935998371, 85753049424768000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (59, 5)], 2550051622223903889, 5059429923018240000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (61, 1)], 217579888071, 431329536000, 62⟩, 1000, [[((89, 1), [72526629357, 17398571463, 509554773, 3326757, 80703, 301, 7, 1]), ((97, 1), [56887463997, 2904258861, 4355169, 163611, 559, 7, 9, 13]), ((101, 1), [43344316953, 1071404061, 58096311, 1461369, 2727, 189, 21, 27]), ((103, 1), [35181677349, 1548878877, 84047691, 196833, 559, 9, 13, 43]), ((107, 1), [20917383669, 562221933, 14203287, 30927, 963, 27]), ((109, 1), [12410365149, 1378929461, 43406307, 649467, 10017, 117, 3, 1]), ((113, 2), [260944640817, 2220541869, 65163189, 378261, 6321, 63, 113, 169])]]⟩,
  ⟨⟨[(43, 1), (53, 1), (61, 2)], 13272373172331, 26318058624000, 62⟩, 1000, [[((113, 1), [658086076557, 44094263031, 164643087, 1203111, 3339, 9, 21, 39])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_132_checked : witnessBatch_132.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_136 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 1), (61, 3)], 809614763512191, 1605408532992000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (61, 4)], 49386500574243651, 97929927469440000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (61, 5)], 3012576535028862711, 5973725582592768000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (67, 1)], 238981188537, 473071104000, 68⟩, 1000, [[((79, 1), [79660396179, 6969181947, 30674007, 266643, 11739, 129, 237, 273]), ((83, 1), [65898467271, 1188961137, 7957791, 50869, 1743, 43, 3, 1]), ((89, 1), [35272513731, 2460873051, 13895063, 510237, 8281, 3, 21, 27]), ((97, 2), [328883136309, 10056819059, 39715389, 164619, 3339, 3, 7, 9])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_136_checked : witnessBatch_136.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_140 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 1), (67, 2)], 16011739631979, 31702720896000, 68⟩, 1000, [[((97, 1), [573325487007, 15560485551, 264652479, 8578479, 507, 3, 21, 27])]]⟩,
  ⟨⟨[(43, 1), (53, 1), (67, 3)], 1072786555342593, 2124089256960000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (67, 4)], 71876699207953731, 142313987173248000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (67, 5)], 4815738846932899977, 9535037147564544000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_140_checked : witnessBatch_140.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_144 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 1), (71, 1)], 253248722181, 500898816000, 72⟩, 1000, [[((73, 1), [86794163001, 5313928347, 89142417, 1706229, 5183, 387, 9, 1]), ((79, 1), [58328422893, 274375647, 4368843, 7791, 39, 189]), ((83, 1), [36178388883, 33784569, 485427, 3053, 21, 1]), ((89, 1), [2516371137, 103072333, 1419817, 27477, 923, 91, 3, 1])]]⟩,
  ⟨⟨[(43, 1), (53, 1), (71, 2)], 17980659274851, 35570772864000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (71, 3)], 1276626808514421, 2525531830272000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (71, 4)], 90640503404523891, 179312766906240000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_144_checked : witnessBatch_144.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_148 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 1), (71, 5)], 6435475741721196261, 12731206457299968000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (73, 1)], 260382489003, 514812672000, 74⟩, 1000, [[((79, 1), [43124143881, 1421675073, 34672547, 5767, 237, 21]), ((83, 1), [20029422231, 741830453, 20511, 43, 117, 147])]]⟩,
  ⟨⟨[(43, 1), (53, 1), (73, 2)], 19007921697219, 37588281984000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (73, 3)], 1387578283896987, 2743951541760000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_148_checked : witnessBatch_148.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_152 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 1), (73, 4)], 101293214724480051, 200308469505408000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (73, 5)], 7394404674887043723, 14622518280851712000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (79, 1)], 281783789469, 556554240000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (79, 2)], 22260919368051, 43974741888000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_152_checked : witnessBatch_152.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_156 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 1), (79, 3)], 1758612630076029, 3474011566080000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (79, 4)], 138930397776006291, 274446920677248000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 1), (79, 5)], 10975501424304496989, 21681306740459520000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (59, 1)], 11153644426197, 22130760960000, 60⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_156_checked : witnessBatch_156.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_160 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 2), (59, 2)], 658065021145623, 1306083742656000, 60⟩, 1000, [[((127, 1), [29752316726769, 444314676393, 7052613911, 4848207, 112749, 1677, 49, 3])]]⟩,
  ⟨⟨[(43, 1), (53, 2), (59, 3)], 38825836247591757, 77059309662720000, 60⟩, 1000, [[((131, 2), [6210237543876093, 78655034078439, 1400980250761, 13829754757, 183717027, 997041, 2107, 21])]]⟩,
  ⟨⟨[(43, 1), (53, 2), (59, 4)], 2290724338607913663, 4546499638946496000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (61, 1)], 11531734067763, 22868452992000, 62⟩, 1000, [[((113, 1), [791187583277, 38597374179, 1859657163, 95784091, 1373463, 1323, 63, 3])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_160_checked : witnessBatch_160.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_164 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 2), (61, 2)], 703435778133543, 1395344478528000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (61, 3)], 42909582466146123, 85116382036224000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (61, 4)], 2617484530434913503, 5192099673055680000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (67, 1)], 12666002992461, 25081529088000, 68⟩, 1000, [[((97, 1), [732619135521, 52565023329, 82997523, 2908269, 21801, 27, 43, 53]), ((101, 2), [3027388095459, 168487601373, 5189321319, 74695257, 1737099, 23517, 637, 13, 3, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_164_checked : witnessBatch_164.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_168 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 2), (67, 2)], 848622200494887, 1680831294912000, 68⟩, 1000, [[((101, 1), [21904125287499, 1150033440003, 53195148279, 222644149, 4468947, 65403, 2457, 67, 21, 1]), ((103, 2), [677582067061809, 2221014954249, 9091522321, 115617411, 2560271, 27391, 169, 13])]]⟩,
  ⟨⟨[(43, 1), (53, 2), (67, 3)], 56857687433157429, 112616065605120000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (67, 4)], 3809465058021547743, 7545276764389056000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (71, 1)], 13422182275593, 26556913152000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_168_checked : witnessBatch_168.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_172 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 2), (71, 2)], 952974941567103, 1885909679808000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (71, 3)], 67661220851264313, 133899956112384000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (71, 4)], 4803946680439766223, 9506897252825280000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (73, 1)], 13800271917159, 27294605184000, 74⟩, 1000, [[((89, 1), [66022910317, 42250169, 143577, 1533, 49, 53])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_172_checked : witnessBatch_172.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_176 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 2), (73, 2)], 1007419849952607, 1992875024448000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (73, 3)], 73541649046540311, 145480245630720000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (73, 4)], 5368540380397442703, 10620058299888576000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (79, 1)], 14934540841857, 29507681280000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_176_checked : witnessBatch_176.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_180 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 2), (79, 2)], 1179828726506703, 2331475667136000, 80⟩, 1000, [[((83, 2), [1685224983807729, 14403632340237, 4506776911, 7035273, 13377, 507, 3, 7, 9, 13])]]⟩,
  ⟨⟨[(43, 1), (53, 2), (79, 3)], 93206469394029537, 184186946549760000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 2), (79, 4)], 7363311082128333423, 14550769146277056000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (59, 1)], 591143154588441, 1172938060800000, 60⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_180_checked : witnessBatch_180.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_184 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 3), (59, 2)], 34877446120718019, 69222894554880000, 60⟩, 1000, [[((131, 2), [7667881841188387, 140089735252131, 1801260322407, 9384974417, 33937449, 316771, 301, 3, 7, 9])]]⟩,
  ⟨⟨[(43, 1), (53, 3), (59, 3)], 2057769321122363121, 4084170327705600000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (61, 1)], 611181905591439, 1212035996160000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (61, 2)], 37282096241077779, 73953744733440000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_184_checked : witnessBatch_184.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_188 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 3), (61, 3)], 2274207870705744519, 4511197977707520000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (67, 1)], 671298158600433, 1329329802240000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (67, 2)], 44976976626229011, 89084645717760000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (67, 3)], 3013457433957343737, 5968690812057600000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_188_checked : witnessBatch_188.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_192 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 3), (71, 1)], 711375660606429, 1407525672960000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (71, 2)], 50507671903056459, 99953871747840000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (71, 3)], 3586044705117008589, 7096744443064320000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (73, 1)], 731414411609427, 1446623608320000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_192_checked : witnessBatch_192.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_196 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 3), (73, 2)], 53393252047488171, 105623072375040000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (73, 3)], 3897707399466636483, 7710503832345600000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (79, 1)], 791530664618421, 1563917414400000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 3), (79, 2)], 62530922504855259, 123569024705280000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_196_checked : witnessBatch_196.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_200 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 3), (79, 3)], 4939942877883565461, 9761972500684800000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 4), (59, 1)], 31330587193187373, 62165724952320000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 4), (59, 2)], 1848504644398055007, 3668813867602752000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 4), (61, 1)], 32392640996346267, 64237915784064000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_200_checked : witnessBatch_200.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_204 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 4), (61, 2)], 1975951100777122287, 3919548958243776000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 4), (67, 1)], 35578802405822949, 70454488279296000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 4), (67, 2)], 2383779761190137583, 4721486810128704000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 4), (71, 1)], 37702910012140737, 74598869942784000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_204_checked : witnessBatch_204.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_208 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 4), (71, 2)], 2676906610861992327, 5297555861353536000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 4), (73, 1)], 38764963815299631, 76671060774528000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 4), (73, 2)], 2829842358516873063, 5598023531956416000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 4), (79, 1)], 41951125224776313, 82887633269760000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_208_checked : witnessBatch_208.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_212 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 4), (79, 2)], 3314138892757328727, 6549159123726912000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 5), (59, 1)], 1660521121238930769, 3294783430202880000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 5), (61, 1)], 1716809972806352151, 3404609544542976000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 5), (67, 1)], 1885676527508616297, 3734087887563264000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_212_checked : witnessBatch_212.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_216 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (53, 5), (71, 1)], 1998254230643459061, 3953740116243456000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 5), (73, 1)], 2054543082210880443, 4063566230583552000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (53, 5), (79, 1)], 2223409636913144589, 4393044573603840000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (61, 1)], 242211573513, 479255040000, 62⟩, 1000, [[((79, 1), [70090528599, 877698927, 6233409, 120393, 3599, 3, 7, 9]), ((83, 1), [48676902183, 1502845227, 121656171, 744261, 8967, 3, 9, 21]), ((89, 1), [18631659501, 653613597, 8097201, 141777, 2537, 63, 9, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_216_checked : witnessBatch_216.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_220 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 1), (61, 2)], 14774905984293, 29242287360000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (61, 3)], 901269265041873, 1783787258880000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (61, 4)], 54977425167554253, 108811030521600000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (61, 5)], 3353622935220809433, 6637472869547520000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_220_checked : witnessBatch_220.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_224 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 1), (67, 1)], 266035662711, 525634560000, 68⟩, 1000, [[((71, 1), [62752598181, 5753436507, 118178151, 2107, 91, 1]), ((73, 1), [55329354353, 417638403, 3569559, 120393, 1407, 13, 27, 39]), ((79, 1), [16962725871, 167002927, 360477, 2301, 79, 7])]]⟩,
  ⟨⟨[(43, 1), (59, 1), (67, 2)], 17824389401637, 35225245440000, 68⟩, 1000, [[((83, 1), [71438713619, 524725173, 12846379, 3087])]]⟩,
  ⟨⟨[(43, 1), (59, 1), (67, 3)], 1194234089909679, 2360099174400000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (67, 4)], 80013684023948493, 158126652414720000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_224_checked : witnessBatch_224.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_228 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 1), (67, 5)], 5360916829604549031, 10594485719516160000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (71, 1)], 281918388843, 556554240000, 72⟩, 1000, [[((73, 1), [22790744613, 2063989809, 74076093, 174447, 3913, 43, 3, 1])]]⟩,
  ⟨⟨[(43, 1), (59, 1), (71, 2)], 20016205607853, 39523080960000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (71, 3)], 1421150598157563, 2806146478080000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_228_checked : witnessBatch_228.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_232 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 1), (71, 4)], 100901692469186973, 199236407673600000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (71, 5)], 7164020165312275083, 14145784952555520000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (73, 1)], 289859751909, 572014080000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (73, 2)], 21159761889357, 41764757760000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_232_checked : witnessBatch_232.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_236 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 1), (73, 3)], 1544662617923061, 3048835046400000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (73, 4)], 112760371108383453, 222564966117120000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 1), (73, 5)], 8231507090911992069, 16247242534279680000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (61, 1)], 14290482837267, 28284034944000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_236_checked : witnessBatch_236.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_240 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 2), (61, 2)], 871719453073287, 1725782325696000, 62⟩, 1000, [[((97, 1), [12249281029713, 841637422717, 3086916651, 16591939, 29197, 97, 7, 1])]]⟩,
  ⟨⟨[(43, 1), (59, 2), (61, 3)], 53174886637470507, 105273178061568000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (61, 4)], 3243668084885700927, 6421664317949760000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (67, 1)], 15696104099949, 31021199616000, 68⟩, 1000, [[((83, 1), [227241695499, 239990583, 5428449, 37583, 351, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_240_checked : witnessBatch_240.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_244 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 2), (67, 2)], 1051638974696583, 2078876568384000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (67, 3)], 70459811304671061, 139285186275840000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (67, 4)], 4720807357412961087, 9332107936675392000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (71, 1)], 16633184941737, 32845976064000, 72⟩, 1000, [[((79, 2), [3989688582243, 10441421809, 127669451, 107991, 1239, 3, 9, 21])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_244_checked : witnessBatch_244.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_248 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 2), (71, 2)], 1180956130863327, 2332520494656000, 72⟩, 1000, [[((79, 1), [10186214034087, 382557865521, 2091814851, 32237541, 120393, 1917, 21, 3])]]⟩,
  ⟨⟨[(43, 1), (59, 2), (71, 3)], 83847885291296217, 165609411314688000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (71, 4)], 5953199855682031407, 11758268659536960000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (73, 1)], 17101725362631, 33758364288000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_248_checked : witnessBatch_248.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_252 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 2), (73, 2)], 1248425951472063, 2464816787136000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (73, 3)], 91135094457460599, 179932081655040000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 2), (73, 4)], 6652861895394623727, 13135042417012032000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 3), (61, 1)], 843138487398753, 1668766049280000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_252_checked : witnessBatch_252.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_256 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 3), (61, 2)], 51431447731323933, 101821644587520000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 3), (61, 3)], 3137318311610759913, 6211147235420160000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 3), (67, 1)], 926070141896991, 1830259537920000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 3), (67, 2)], 62046699507098397, 122654304622080000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_256_checked : witnessBatch_256.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_260 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 3), (67, 3)], 4157128866975592599, 8217865325260800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 3), (71, 1)], 981357911562483, 1937921863680000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 3), (71, 2)], 69676411720936293, 137619367902720000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 3), (71, 3)], 4947025232186476803, 9771002036674560000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_260_checked : witnessBatch_260.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_264 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 3), (73, 1)], 1009001796395229, 1991753026560000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 3), (73, 2)], 73657131136851717, 145424886520320000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 3), (73, 3)], 5376970572990175341, 10616043631564800000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 4), (61, 1)], 49745170756526427, 98457204895104000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_264_checked : witnessBatch_264.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_268 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 4), (61, 2)], 3034455416148112047, 6007477518035136000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 4), (67, 1)], 54638138371922469, 107985321497856000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 4), (67, 2)], 3660755270918805423, 7236604559790144000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 4), (71, 1)], 57900116782186497, 114337399233024000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_268_checked : witnessBatch_268.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_272 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 4), (71, 2)], 4110908291535241287, 8119543364978496000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 4), (73, 1)], 59531105987318511, 117513438100608000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 4), (73, 2)], 4345770737074251303, 8580069000778176000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 5), (61, 1)], 2934965074635059193, 5808975096798720000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_272_checked : witnessBatch_272.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_276 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (59, 5), (67, 1)], 3223650163943425671, 6371133977134080000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 5), (71, 1)], 3416106890149003323, 6745906564024320000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (59, 5), (73, 1)], 3512335253251792149, 6933292857469440000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 1), (67, 1)], 275053820769, 543155712000, 68⟩, 1000, [[((71, 1), [45734944437, 3518072649, 311122071, 4546269, 28609, 639, 117, 1, 3, 7]), ((73, 1), [33298389579, 2350887357, 15098517, 478179, 1971, 21, 39, 63]), ((79, 2), [63812159229, 1636209211, 16339491, 5293, 117, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_276_checked : witnessBatch_276.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_280 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (61, 1), (67, 2)], 18428605991523, 36399420288000, 68⟩, 1000, [[((79, 1), [230321131677, 3437628831, 115617411, 1979649, 21567, 201, 27, 3])]]⟩,
  ⟨⟨[(43, 1), (61, 1), (67, 3)], 1234716601432041, 2438769146880000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 1), (67, 4)], 82726012295946747, 163397540828544000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 1), (67, 5)], 5542642823828432049, 10947635243500032000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_280_checked : witnessBatch_280.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_284 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (61, 1), (71, 1)], 291474944397, 575106048000, 72⟩, 1000, [[((73, 1), [2491238841, 14323257, 105651, 2107, 169, 13])]]⟩,
  ⟨⟨[(43, 1), (61, 1), (71, 2)], 20694721052187, 40840516992000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 1), (71, 3)], 1469325194705277, 2899684694016000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 1), (71, 4)], 104322088824074667, 205877621262720000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_284_checked : witnessBatch_284.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_288 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (61, 1), (71, 5)], 7406868306509301357, 14617311117640704000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 2), (67, 1)], 16778283066909, 33141259008000, 68⟩, 1000, [[((79, 1), [324317191653, 7622062911, 56570241, 238693, 4819, 61])]]⟩,
  ⟨⟨[(43, 1), (61, 2), (67, 2)], 1124144965482903, 2220951724992000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 2), (67, 3)], 75317712687354501, 148804252945920000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_288_checked : witnessBatch_288.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_292 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (61, 2), (67, 4)], 5046286750052751567, 9969885434748096000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 2), (71, 1)], 17779971608217, 35090744832000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 2), (71, 2)], 1262377984183407, 2491930254528000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 2), (71, 3)], 89628836877021897, 176927535442944000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_292_checked : witnessBatch_292.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_296 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (61, 2), (71, 4)], 6363647418268554687, 12561855503820480000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 2), (73, 2)], 1334499559157583, 2633267976768000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 2), (73, 3)], 97418467818503559, 192229049675520000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 2), (73, 4)], 7111548150750759807, 14032721113684416000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_296_checked : witnessBatch_296.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_300 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (61, 3), (67, 1)], 1023475267081449, 2021625560064000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 3), (67, 2)], 68572842894457083, 135478642311936000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 3), (67, 3)], 4594380473928624561, 9077098764687360000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 3), (71, 1)], 1084578268101237, 2140544710656000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_300_checked : witnessBatch_300.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_304 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (61, 3), (71, 2)], 77005057035187827, 152008404244224000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 3), (71, 3)], 5467359049498335717, 10792626431127552000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 3), (73, 2)], 81404473108612563, 160630042662144000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 3), (73, 3)], 5942526536928717099, 11726022844124160000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_304_checked : witnessBatch_304.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_308 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (61, 4), (67, 1)], 62431991291968389, 123319167924480000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 4), (67, 2)], 4182943416561882063, 8264197768115520000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 4), (71, 1)], 66159274354175457, 130573236625920000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 4), (71, 2)], 4697308479146457447, 9272513317615680000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_308_checked : witnessBatch_308.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_312 : List FinalPrimeWitnessCover := [⟨⟨[(43, 1), (61, 4), (73, 2)], 4965672859625366343, 9798433298470080000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 5), (67, 1)], 3808351468810071729, 7522469252153856000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 1), (61, 5), (71, 1)], 4035715735604702877, 7964967443457024000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_312_checked : witnessBatch_312.all FinalPrimeWitnessCover.check = true := by decide +kernel

def covers : List FinalPrimeWitnessCover := witnessBatch_0 ++ witnessBatch_4 ++ witnessBatch_8 ++ witnessBatch_12 ++ witnessBatch_16 ++ witnessBatch_20 ++ witnessBatch_24 ++ witnessBatch_28 ++ witnessBatch_32 ++ witnessBatch_36 ++ witnessBatch_40 ++ witnessBatch_44 ++ witnessBatch_48 ++ witnessBatch_52 ++ witnessBatch_56 ++ witnessBatch_60 ++ witnessBatch_64 ++ witnessBatch_68 ++ witnessBatch_72 ++ witnessBatch_76 ++ witnessBatch_80 ++ witnessBatch_84 ++ witnessBatch_88 ++ witnessBatch_92 ++ witnessBatch_96 ++ witnessBatch_100 ++ witnessBatch_104 ++ witnessBatch_108 ++ witnessBatch_112 ++ witnessBatch_116 ++ witnessBatch_120 ++ witnessBatch_124 ++ witnessBatch_128 ++ witnessBatch_132 ++ witnessBatch_136 ++ witnessBatch_140 ++ witnessBatch_144 ++ witnessBatch_148 ++ witnessBatch_152 ++ witnessBatch_156 ++ witnessBatch_160 ++ witnessBatch_164 ++ witnessBatch_168 ++ witnessBatch_172 ++ witnessBatch_176 ++ witnessBatch_180 ++ witnessBatch_184 ++ witnessBatch_188 ++ witnessBatch_192 ++ witnessBatch_196 ++ witnessBatch_200 ++ witnessBatch_204 ++ witnessBatch_208 ++ witnessBatch_212 ++ witnessBatch_216 ++ witnessBatch_220 ++ witnessBatch_224 ++ witnessBatch_228 ++ witnessBatch_232 ++ witnessBatch_236 ++ witnessBatch_240 ++ witnessBatch_244 ++ witnessBatch_248 ++ witnessBatch_252 ++ witnessBatch_256 ++ witnessBatch_260 ++ witnessBatch_264 ++ witnessBatch_268 ++ witnessBatch_272 ++ witnessBatch_276 ++ witnessBatch_280 ++ witnessBatch_284 ++ witnessBatch_288 ++ witnessBatch_292 ++ witnessBatch_296 ++ witnessBatch_300 ++ witnessBatch_304 ++ witnessBatch_308 ++ witnessBatch_312

theorem checked : covers.all FinalPrimeWitnessCover.check = true :=
  appendChecks witnessBatch_0 _ witnessBatch_0_checked (appendChecks witnessBatch_4 _ witnessBatch_4_checked (appendChecks witnessBatch_8 _ witnessBatch_8_checked (appendChecks witnessBatch_12 _ witnessBatch_12_checked (appendChecks witnessBatch_16 _ witnessBatch_16_checked (appendChecks witnessBatch_20 _ witnessBatch_20_checked (appendChecks witnessBatch_24 _ witnessBatch_24_checked (appendChecks witnessBatch_28 _ witnessBatch_28_checked (appendChecks witnessBatch_32 _ witnessBatch_32_checked (appendChecks witnessBatch_36 _ witnessBatch_36_checked (appendChecks witnessBatch_40 _ witnessBatch_40_checked (appendChecks witnessBatch_44 _ witnessBatch_44_checked (appendChecks witnessBatch_48 _ witnessBatch_48_checked (appendChecks witnessBatch_52 _ witnessBatch_52_checked (appendChecks witnessBatch_56 _ witnessBatch_56_checked (appendChecks witnessBatch_60 _ witnessBatch_60_checked (appendChecks witnessBatch_64 _ witnessBatch_64_checked (appendChecks witnessBatch_68 _ witnessBatch_68_checked (appendChecks witnessBatch_72 _ witnessBatch_72_checked (appendChecks witnessBatch_76 _ witnessBatch_76_checked (appendChecks witnessBatch_80 _ witnessBatch_80_checked (appendChecks witnessBatch_84 _ witnessBatch_84_checked (appendChecks witnessBatch_88 _ witnessBatch_88_checked (appendChecks witnessBatch_92 _ witnessBatch_92_checked (appendChecks witnessBatch_96 _ witnessBatch_96_checked (appendChecks witnessBatch_100 _ witnessBatch_100_checked (appendChecks witnessBatch_104 _ witnessBatch_104_checked (appendChecks witnessBatch_108 _ witnessBatch_108_checked (appendChecks witnessBatch_112 _ witnessBatch_112_checked (appendChecks witnessBatch_116 _ witnessBatch_116_checked (appendChecks witnessBatch_120 _ witnessBatch_120_checked (appendChecks witnessBatch_124 _ witnessBatch_124_checked (appendChecks witnessBatch_128 _ witnessBatch_128_checked (appendChecks witnessBatch_132 _ witnessBatch_132_checked (appendChecks witnessBatch_136 _ witnessBatch_136_checked (appendChecks witnessBatch_140 _ witnessBatch_140_checked (appendChecks witnessBatch_144 _ witnessBatch_144_checked (appendChecks witnessBatch_148 _ witnessBatch_148_checked (appendChecks witnessBatch_152 _ witnessBatch_152_checked (appendChecks witnessBatch_156 _ witnessBatch_156_checked (appendChecks witnessBatch_160 _ witnessBatch_160_checked (appendChecks witnessBatch_164 _ witnessBatch_164_checked (appendChecks witnessBatch_168 _ witnessBatch_168_checked (appendChecks witnessBatch_172 _ witnessBatch_172_checked (appendChecks witnessBatch_176 _ witnessBatch_176_checked (appendChecks witnessBatch_180 _ witnessBatch_180_checked (appendChecks witnessBatch_184 _ witnessBatch_184_checked (appendChecks witnessBatch_188 _ witnessBatch_188_checked (appendChecks witnessBatch_192 _ witnessBatch_192_checked (appendChecks witnessBatch_196 _ witnessBatch_196_checked (appendChecks witnessBatch_200 _ witnessBatch_200_checked (appendChecks witnessBatch_204 _ witnessBatch_204_checked (appendChecks witnessBatch_208 _ witnessBatch_208_checked (appendChecks witnessBatch_212 _ witnessBatch_212_checked (appendChecks witnessBatch_216 _ witnessBatch_216_checked (appendChecks witnessBatch_220 _ witnessBatch_220_checked (appendChecks witnessBatch_224 _ witnessBatch_224_checked (appendChecks witnessBatch_228 _ witnessBatch_228_checked (appendChecks witnessBatch_232 _ witnessBatch_232_checked (appendChecks witnessBatch_236 _ witnessBatch_236_checked (appendChecks witnessBatch_240 _ witnessBatch_240_checked (appendChecks witnessBatch_244 _ witnessBatch_244_checked (appendChecks witnessBatch_248 _ witnessBatch_248_checked (appendChecks witnessBatch_252 _ witnessBatch_252_checked (appendChecks witnessBatch_256 _ witnessBatch_256_checked (appendChecks witnessBatch_260 _ witnessBatch_260_checked (appendChecks witnessBatch_264 _ witnessBatch_264_checked (appendChecks witnessBatch_268 _ witnessBatch_268_checked (appendChecks witnessBatch_272 _ witnessBatch_272_checked (appendChecks witnessBatch_276 _ witnessBatch_276_checked (appendChecks witnessBatch_280 _ witnessBatch_280_checked (appendChecks witnessBatch_284 _ witnessBatch_284_checked (appendChecks witnessBatch_288 _ witnessBatch_288_checked (appendChecks witnessBatch_292 _ witnessBatch_292_checked (appendChecks witnessBatch_296 _ witnessBatch_296_checked (appendChecks witnessBatch_300 _ witnessBatch_300_checked (appendChecks witnessBatch_304 _ witnessBatch_304_checked (appendChecks witnessBatch_308 _ witnessBatch_308_checked (witnessBatch_312_checked))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def expectedStates : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) (43, 1)).filter
    (fun state => state.active (10 ^ 21))

set_option maxRecDepth 16384 in
theorem coverage : covers.map FinalPrimeWitnessCover.state = expectedStates := by decide +kernel

theorem groupPseudoperfect (state : FinalPrimePrefix) (found : state ∈ expectedStates)
    (last : ℕ × ℕ)
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [last]) = true)
    (primes : ∀ x ∈ fixedPrimePrefix ++ state.factors ++ [last], x.1.Prime)
    (ordered : (fixedPrimePrefix ++ state.factors ++ [last]).Pairwise (fun a b => a.1 < b.1)) :
    (((fixedPrimePrefix ++ state.factors ++ [last]).map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  rw [← coverage] at found
  obtain ⟨cover, hcover, rfl⟩ := List.mem_map.mp found
  exact cover.sound (List.all_eq_true.mp checked cover hcover) last member deficient primes ordered


end WitnessReplay_43_1


namespace WitnessReplay_43_2

open Erdos470Audit

private theorem appendChecks (left right : List FinalPrimeWitnessCover)
    (leftChecked : left.all FinalPrimeWitnessCover.check = true)
    (rightChecked : right.all FinalPrimeWitnessCover.check = true) :
    (left ++ right).all FinalPrimeWitnessCover.check = true := by
  rw [List.all_append, leftChecked, rightChecked]
  rfl

set_option maxRecDepth 16384 in
def witnessBatch_0 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 1), (53, 1)], 7208671373631, 14366688768000, 54⟩, 1000, [[((251, 1), [1625675215437, 26405389647, 458065713, 1287377, 14749, 301, 13, 1]), ((257, 1), [1294639093657, 52606086351, 1348874009, 21517587, 521703, 4277, 39, 43]), ((263, 1), [1034304730641, 10308685023, 78133881, 655133, 17199, 189, 27, 1]), ((269, 1), [715811221671, 24602349681, 354186651, 575211, 13181, 117, 9, 1]), ((271, 1), [632831209023, 6575683023, 53172639, 321339, 1911, 63]), ((277, 1), [329342234949, 6093551457, 99966321, 750393, 9261, 1, 3, 7, 13, 21]), ((281, 1), [126975280887, 5930735139, 14405559, 171691, 2067, 27, 7, 1]), ((283, 1), [31192055391, 419133169, 1423773, 24037, 477, 7])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (53, 2)], 382059582802443, 761700554496000, 54⟩, 1000, [[((293, 1), [49119551452881, 3778427034837, 149299548489, 221402571, 152607, 987, 27, 3]), ((307, 1), [18915060783801, 269472052603, 2360743119, 50228577, 255619, 1161, 1269, 1849]), ((311, 1), [9260426330883, 251189732283, 877759129, 5785533, 24037, 559, 27, 3]), ((313, 1), [4551617608083, 121287649301, 2340533559, 30996077, 622167, 5031, 441, 3, 7, 13])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (53, 3)], 20249157888529479, 40370395438080000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (53, 4)], 1073205368092062387, 2139631224268032000, 54⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_0_checked : witnessBatch_0.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_4 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 1), (59, 1)], 8024747378193, 15962987520000, 60⟩, 1000, [[((173, 1), [912742469709, 84153561037, 336763917, 2812329, 18189, 7, 13, 21]), ((179, 1), [465315769581, 12740066703, 135508191, 834673, 27391, 351, 13, 3]), ((181, 1), [297212865859, 7897729203, 66654601, 479493, 4887, 91])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (59, 2)], 473460095313387, 942082313472000, 60⟩, 1000, [[((191, 1), [17974732300707, 70305341463, 2722584087, 16598473, 84231, 1183, 21, 1]), ((193, 1), [8194583301541, 175152909597, 2261129157, 24734073, 524097, 2107, 43, 3])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (59, 3)], 27934145623489833, 55583122544640000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (59, 4)], 1648114591785900147, 3279404496183552000, 60⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_4_checked : witnessBatch_4.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_8 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 1), (61, 1)], 8296772713047, 16495087104000, 62⟩, 1000, [[((157, 1), [1026472274191, 10566050859, 91574847, 634207, 1099, 39]), ((163, 1), [438086800203, 8183855589, 107180983, 2724449, 40131, 1323]), ((167, 1), [51505930749, 1020889961, 20105631, 385581, 2379, 1])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (61, 2)], 506103135495867, 1006466363136000, 62⟩, 1000, [[((173, 1), [12977003474253, 484748962971, 549709979, 1931199, 15093, 519, 3, 1])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (61, 3)], 30872291265247887, 61394714201088000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (61, 4)], 1883209767180121107, 3745077832316160000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_8_checked : witnessBatch_8.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_12 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 1), (67, 1)], 9112848717609, 18091385856000, 68⟩, 1000, [[((127, 1), [1012538746401, 21209371729, 66256281, 896259, 24037, 603, 3, 1]), ((131, 1), [485870240947, 10624722381, 73560123, 435267, 19257, 441, 1, 3, 9, 13])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (67, 2)], 610560864079803, 1212388902144000, 68⟩, 1000, [[((137, 1), [15655406771277, 333093761091, 3207702519, 29637621, 132741, 637, 91, 1]), ((139, 2), [1004910678497817, 2596668419891, 7430188311, 74701449, 815409, 13467, 129, 1])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (67, 3)], 40907577893346801, 81230322493440000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (67, 4)], 2740807718854235667, 5442431873110272000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_12_checked : witnessBatch_12.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_16 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 1), (71, 1)], 9656899387317, 19155585024000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (71, 2)], 685639856499507, 1360312586496000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (71, 3)], 48680429811464997, 96582459691008000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (71, 4)], 3456310516614014787, 6857354904111360000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_16_checked : witnessBatch_16.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_20 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 1), (73, 1)], 9928924722171, 19687684608000, 74⟩, 1000, [[((109, 1), [1103213858019, 36369687627, 133222299, 676053, 611, 637, 657, 819]), ((113, 1), [456641633539, 2321469423, 93978521, 1003779, 15933, 147, 9, 3])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (73, 2)], 724811504718483, 1437467026176000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (73, 3)], 52911239844449259, 104935358960640000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (73, 4)], 3862520508644795907, 7660281470176512000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_20_checked : witnessBatch_20.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_24 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 1), (79, 1)], 10745000726733, 21283983360000, 80⟩, 1000, [[((101, 1), [471231034911, 4853793259, 70877457, 214011, 273, 3, 7, 13]), ((103, 1), [63579885957, 533220597, 6562101, 62933, 1339, 63, 9, 3])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (79, 2)], 848855057411907, 1681700735232000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (79, 3)], 67059549535540653, 132854624133120000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (79, 4)], 5297704413307711587, 10495515572566272000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_24_checked : witnessBatch_24.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_28 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 1), (83, 1)], 11289051396441, 22348182528000, 84⟩, 1000, [[((97, 1), [45556350021, 356232597, 4222127, 29197, 441, 63])]]⟩,
  ⟨⟨[(43, 2), (47, 1), (83, 2)], 936991265904603, 1855165199616000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (83, 3)], 77770275070082049, 153978977617920000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (83, 4)], 6454932830816810067, 12780255408337152000, 84⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_28_checked : witnessBatch_28.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_32 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 1), (89, 1)], 12105127401003, 23944481280000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (89, 2)], 1077356338689267, 2131324883712000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (89, 3)], 95884714143344763, 189688180700160000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 1), (89, 4)], 8533739558757683907, 16882248348364032000, 90⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_32_checked : witnessBatch_32.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_36 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 2), (53, 1)], 338807554560657, 675533678112000, 54⟩, 1000, [[((293, 1), [65266675533381, 402689502579, 5017211577, 10079667, 55601, 189, 3, 1]), ((307, 1), [35127970027059, 1395616729731, 10671067953, 99966321, 457821, 3549, 159, 9]), ((311, 1), [26927970730479, 1241053313409, 39408265169, 201838689, 67257, 343]), ((313, 1), [23782633903899, 256090366259, 7021600677, 25931451, 389207, 5031, 53, 141]), ((317, 1), [15708935906937, 11018659743, 93195147, 389207, 8281, 147])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (53, 2)], 17956800391714821, 35815794822864000, 54⟩, 1000, [[((331, 1), [3242608254041247, 198527035961709, 880793733729, 5696615589, 94322091, 937443, 24037, 637, 13, 3]), ((337, 1), [2739448497966453, 115682012043507, 55481847057, 119999971, 385151, 507]), ((347, 1), [1866130498929333, 10832563591317, 162586720569, 853140099, 4177407, 27391, 47, 63]), ((349, 1), [1601564870101833, 79510312700091, 438832427943, 564662371, 5474889, 86903, 903, 9]), ((353, 1), [1259938489023123, 30246026626881, 105864333939, 361700391, 1501227, 6627, 169, 13, 3, 1]), ((359, 1), [696090199829999, 7309170848343, 55606540689, 2564649, 14749, 13, 27, 53])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (53, 3)], 951710420760885513, 1898249635494720000, 54⟩, 1000, [[((367, 1), [413248120174071, 3723159940227, 52026705297, 257319783, 2812329, 40131, 1521, 91, 7, 1])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (59, 1)], 377163126775071, 750592975680000, 60⟩, 1000, [[((191, 1), [35644808121741, 1871461232277, 20565508047, 67299687, 320307, 819]), ((193, 1), [29626570397879, 436397927301, 7332570063, 45746181, 99029, 2107, 27, 7]), ((197, 1), [14768661493677, 366533650899, 2021251323, 18716481, 145089, 4459, 91, 7]), ((199, 1), [7527375612099, 143209104857, 93258763, 1514589, 29939, 1393, 43, 59])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_36_checked : witnessBatch_36.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_40 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 2), (59, 2)], 22252624479729189, 44297495448048000, 60⟩, 1000, [[((211, 1), [454135193463861, 7234685670121, 133406620263, 1239524923, 15083757, 94987, 329, 1])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (59, 3)], 1312904844304022151, 2613564741317760000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 2), (61, 1)], 389948317513209, 775612741536000, 62⟩, 1000, [[((173, 1), [33380039054817, 1110963867559, 8062947243, 100967139, 854883, 2021, 21, 3]), ((179, 1), [8787706009677, 8075222883, 25467561, 50869, 47, 141]), ((181, 1), [225871798509, 2120309919, 27621867, 38857, 1183, 7])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (61, 2)], 23786847368305749, 47324887116624000, 62⟩, 1000, [[((191, 2), [9577907295097869, 48967868931639, 666251051973, 211920039, 891261, 637, 43, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_40_checked : witnessBatch_40.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_44 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 2), (61, 3)], 1450997689466650689, 2886830623996992000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 2), (67, 1)], 428303889727623, 850672039104000, 68⟩, 1000, [[((137, 1), [34989643943163, 2462446300419, 23416100253, 103803119, 835289, 1029, 1, 3, 9, 13]), ((139, 1), [24230460184021, 1345497789051, 27819127651, 351453921, 1725633, 507, 21, 1])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (67, 2)], 28696360611750741, 57007536502896000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 2), (67, 3)], 1922656160987299647, 3819517455576960000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_44_checked : witnessBatch_44.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_48 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 2), (71, 1)], 453874271203899, 900711570816000, 72⟩, 1000, [[((127, 1), [6960757449933, 55045061487, 371684131, 4414851, 46389, 819, 43, 1])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (71, 2)], 32225073255476829, 63963031410864000, 72⟩, 1000, [[((131, 1), [147002980689747, 3939410953933, 10894140387, 13057681, 276017, 1029, 7, 1])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (71, 3)], 2287980201138854859, 4541387740054272000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 2), (73, 1)], 466659461942037, 925731336672000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_48_checked : witnessBatch_48.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_52 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 2), (73, 2)], 34066140721768701, 67590897459984000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 2), (73, 3)], 2486828272689115173, 4934148024461760000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 2), (79, 1)], 505015034156451, 1000790634240000, 80⟩, 1000, [[((107, 1), [12118548700323, 51133116879, 1494644697, 11586393, 389207, 1911, 63, 13]), ((109, 2), [301799890388451, 11060204686167, 391866021099, 1583657621, 1458093, 38829, 1029, 49])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (79, 2)], 39896187698359629, 79074969987888000, 80⟩, 1000, [[((109, 1), [873756170207193, 3914845226019, 109051400367, 355044249, 3389217, 13377, 129, 327])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_52_checked : witnessBatch_52.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_56 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 2), (79, 3)], 3151798828170410691, 6246935138926080000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 2), (83, 1)], 530585415632727, 1050830165952000, 84⟩, 1000, [[((101, 1), [6392595369069, 29620819137, 752935911, 168259, 747, 3, 7, 13])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (83, 2)], 44038589497516341, 87231413656944000, 84⟩, 1000, [[((103, 1), [116819251545087, 764478825663, 102806249, 628719, 4017, 3, 7, 9])]]⟩,
  ⟨⟨[(43, 2), (47, 2), (83, 3)], 3655202928293856303, 7240219843409280000, 84⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_56_checked : witnessBatch_56.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_60 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 2), (89, 1)], 568940987847141, 1125889463520000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 2), (89, 2)], 50635747918395549, 100216672136208000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 2), (89, 3)], 4506581564737203861, 8919296330005440000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (53, 1)], 15923955064350879, 31750382177280000, 54⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_60_checked : witnessBatch_60.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_64 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 3), (53, 2)], 843969618410596587, 1683358225436160000, 54⟩, 1000, [[((367, 1), [2029637237850747, 96649392278607, 759987852429, 509554773, 1436071, 11739, 689, 63, 21, 3])]]⟩,
  ⟨⟨[(43, 2), (47, 3), (59, 1)], 17726666958428337, 35278202419200000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (59, 2)], 1045873350547271883, 2082001912773120000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (61, 1)], 18327570923120823, 36454142499840000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_64_checked : witnessBatch_64.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_68 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 3), (61, 2)], 1117981826310370203, 2224290662530560000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (67, 1)], 20130282817198281, 39981962741760000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (67, 2)], 1348728948752284827, 2679379473738240000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (71, 1)], 21332090746583253, 42333842903040000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_68_checked : witnessBatch_68.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_72 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 3), (71, 2)], 1514578443007410963, 3006290816156160000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (73, 1)], 21932994711275739, 43509782983680000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (73, 2)], 1601108613923128947, 3176802127848960000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (79, 1)], 23735706605353197, 47037603225600000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_72_checked : witnessBatch_72.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_76 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 3), (79, 2)], 1875120821822902563, 3716558624862720000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (83, 1)], 24937514534738169, 49389483386880000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (83, 2)], 2069813706383268027, 4099915091151360000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 3), (89, 1)], 26740226428815627, 52917303628800000, 90⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_76_checked : witnessBatch_76.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_80 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 3), (89, 2)], 2379880152164590803, 4710227993003520000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 4), (53, 1)], 748425888024491313, 1492268261638176000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 4), (59, 1)], 833153347046131839, 1658075846264640000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 4), (61, 1)], 861395833386678681, 1713345041140128000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_80_checked : witnessBatch_80.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_84 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 4), (67, 1)], 946123292408319207, 1879152625766592000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 4), (71, 1)], 1002608265089412891, 1989691015517568000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 4), (73, 1)], 1030850751429959733, 2044960210393056000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 4), (79, 1)], 1115578210451600259, 2210767795019520000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_84_checked : witnessBatch_84.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_88 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (47, 4), (83, 1)], 1172063183132693943, 2321306184770496000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (47, 4), (89, 1)], 1256790642154334469, 2487113769396960000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (59, 1)], 9049183213707, 17958360960000, 60⟩, 1000, [[((127, 1), [170739305919, 6839896609, 87119333, 271803, 4563, 27, 39, 129])]]⟩,
  ⟨⟨[(43, 2), (53, 1), (59, 2)], 533901809608713, 1059842602656000, 60⟩, 1000, [[((131, 1), [15685386198417, 1229431648627, 33986043819, 629042743, 173901, 1677, 9, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_88_checked : witnessBatch_88.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_92 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 1), (59, 3)], 31500206766914067, 62531012862720000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (59, 4)], 1858512199247929953, 3689330058206496000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (61, 1)], 9355935187053, 18556972992000, 62⟩, 1000, [[((113, 1), [1039548354117, 13579006077, 436968623, 4398771, 82173, 3913, 159, 189])]]⟩,
  ⟨⟨[(43, 2), (53, 1), (61, 2)], 570712046410233, 1132274658528000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_92_checked : witnessBatch_92.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_96 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 1), (61, 3)], 34813434831024213, 69069053476224000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (61, 4)], 2123619524692476993, 4213212561355680000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (67, 1)], 10276191107091, 20352809088000, 68⟩, 1000, [[((97, 1), [968698287063, 24838417617, 658238217, 20357883, 544509, 2881, 169, 7]), ((101, 1), [193890398247, 1989437097, 43503831, 4343, 91, 9])]]⟩,
  ⟨⟨[(43, 2), (53, 1), (67, 2)], 688504804175097, 1363937514912000, 68⟩, 1000, [[((103, 1), [16800756889371, 700176681477, 10806903891, 149527469, 758641, 16641, 507, 21])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_96_checked : witnessBatch_96.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_100 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 1), (67, 3)], 46129821879731499, 91384112805120000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (67, 4)], 3090698065942010433, 6122735857249056000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (71, 1)], 10889695053783, 21550033152000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (71, 2)], 773168348818593, 1530351659808000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_100_checked : witnessBatch_100.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_104 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 1), (71, 3)], 54894952766120103, 108655267152384000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (71, 4)], 3897541646394527313, 7714524267125280000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (73, 1)], 11196447027129, 22148645184000, 74⟩, 1000, [[((89, 1), [405569306233, 4912877151, 13429299, 117747, 559, 49])]]⟩,
  ⟨⟨[(43, 2), (53, 1), (73, 2)], 817340632980417, 1617150404448000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_104_checked : witnessBatch_104.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_108 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 1), (73, 3)], 59665866207570441, 118052278830720000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (73, 4)], 4355608233152642193, 8617816653948576000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (79, 1)], 12116702947167, 23944481280000, 80⟩, 1000, [[((83, 2), [20524211114589, 409314751573, 1233352029, 153467, 1323, 13, 27, 53])]]⟩,
  ⟨⟨[(43, 2), (53, 1), (79, 2)], 957219532826193, 1891913327136000, 80⟩, 1000, [[((83, 1), [22260919368051, 16039910439, 69812379, 1179549, 5229, 301, 13, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_108_checked : witnessBatch_108.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_112 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 1), (79, 3)], 75620343093269247, 149461452149760000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 1), (79, 4)], 5974007104368270513, 11807455019137056000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 2), (59, 1)], 479606710326471, 952125693120000, 60⟩, 1000, [[((131, 1), [23192498727489, 437594315613, 3240163563, 52843173, 250341, 3913, 477, 7, 9, 13])]]⟩,
  ⟨⟨[(43, 2), (53, 2), (59, 2)], 28296795909261789, 56191284655632000, 60⟩, 1000, [[((137, 1), [1048029478120807, 27000571397709, 172951671399, 338183937, 111671, 63, 91, 137]), ((139, 1), [266679410901579, 3893875864767, 15669189081, 57396297, 349461, 1431, 39, 3])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_112_checked : witnessBatch_112.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_116 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 2), (59, 3)], 1669510958646445551, 3315301663443840000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 2), (61, 1)], 495864564913809, 983863216224000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 2), (61, 2)], 30247738459742349, 60031524951216000, 62⟩, 1000, [[((127, 1), [1082407096192527, 27176764114773, 40899806857, 219498069, 1466257, 11739, 1113, 3, 7, 9])]]⟩,
  ⟨⟨[(43, 2), (53, 2), (61, 3)], 1845112046044283289, 3661938890785728000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_116_checked : witnessBatch_116.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_120 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 2), (67, 1)], 544638128675823, 1079075785536000, 68⟩, 1000, [[((103, 1), [27139684205907, 1267831203327, 19407882429, 264652479, 575211, 5047, 53, 9])]]⟩,
  ⟨⟨[(43, 2), (53, 2), (67, 2)], 36490754621280141, 72313946392464000, 68⟩, 1000, [[((107, 1), [875647173015693, 9064847304877, 9395658369, 16103997, 77787, 1029, 67, 7]), ((109, 2), [22862767265486967, 355951680884397, 1161275327667, 951003963, 4407851, 2709, 3, 1])]]⟩,
  ⟨⟨[(43, 2), (53, 2), (67, 3)], 2444880559625769447, 4845050277056640000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 2), (71, 1)], 577153837850499, 1142550831744000, 72⟩, 1000, [[((97, 1), [2125352958183, 11560880513, 53656617, 412923, 6887, 71])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_120_checked : witnessBatch_120.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_124 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 2), (71, 2)], 40977922487385429, 81136977815376000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 2), (71, 3)], 2909432496604365459, 5760741293653248000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 2), (73, 1)], 593411692437837, 1174288354848000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 2), (73, 2)], 43319053547962101, 85738918665456000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_124_checked : witnessBatch_124.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_128 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 2), (73, 3)], 3162290909001233373, 6258956931339840000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 2), (79, 1)], 642185256199851, 1269500924160000, 80⟩, 1000, [[((83, 1), [35043639884673, 277992126009, 3438685103, 29554889, 14027, 3, 9, 21])]]⟩,
  ⟨⟨[(43, 2), (53, 2), (79, 2)], 50732635239788229, 100306441770192000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 2), (79, 3)], 4007878183943270091, 7924224768606720000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_128_checked : witnessBatch_128.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_132 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 3), (59, 1)], 25419155647302963, 50462994297600000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 3), (59, 2)], 1499730183190874817, 2978157713463360000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 3), (61, 1)], 26280821940431877, 52145094107520000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 3), (61, 2)], 1603130138366344497, 3181691790463680000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_132_checked : witnessBatch_132.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_136 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 3), (67, 1)], 28865820819818619, 57191393537280000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 3), (67, 2)], 1934009994927847473, 3832664416902720000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 3), (71, 1)], 30589153406076447, 60555593157120000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 3), (71, 2)], 2171829891831427737, 4300288164060480000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_136_checked : witnessBatch_136.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_140 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 3), (73, 1)], 31450819699205361, 62237692967040000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 3), (73, 2)], 2295909838041991353, 4544192636498880000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 3), (79, 1)], 34035818578592103, 67283992396800000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 3), (79, 2)], 2688829667708776137, 5316276449252160000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_140_checked : witnessBatch_140.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_144 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 4), (59, 1)], 1347215249307057039, 2674539030335040000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 4), (61, 1)], 1392883562842889481, 2763690331346208000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 4), (67, 1)], 1529888503450386807, 3031144234379712000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 4), (71, 1)], 1621225130522051691, 3209446836402048000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_144_checked : witnessBatch_144.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_148 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (53, 4), (73, 1)], 1666893444057884133, 3298598137413216000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (53, 4), (79, 1)], 1803898384665381459, 3566052040446720000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 1), (61, 1)], 10415097661059, 20618858880000, 62⟩, 1000, [[((97, 1), [116483854851, 2710147713, 29803319, 188307, 351, 13])]]⟩,
  ⟨⟨[(43, 2), (59, 1), (61, 2)], 635320957324599, 1258082953920000, 62⟩, 1000, [[((101, 2), [209555051756337, 942988631403, 4859022231, 1866783, 13377, 1029, 39, 3])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_148_checked : witnessBatch_148.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_152 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 1), (61, 3)], 38754578396800539, 76743392751360000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 1), (61, 4)], 2364029282204832879, 4681347290395200000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 1), (67, 1)], 11439533496573, 22614232320000, 68⟩, 1000, [[((83, 1), [624248047479, 8703571149, 2819427, 10707, 117, 3])]]⟩,
  ⟨⟨[(43, 2), (59, 1), (67, 2)], 766448744270391, 1515486127680000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_152_checked : witnessBatch_152.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_156 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 1), (67, 3)], 51352065866116197, 101537903116800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 1), (67, 4)], 3440588413029785199, 6803039841387840000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 1), (71, 1)], 12122490720249, 23944481280000, 72⟩, 1000, [[((79, 1), [192420487623, 12268941503, 279141681, 29323, 507, 21])]]⟩,
  ⟨⟨[(43, 2), (59, 1), (71, 2)], 860696841137679, 1700390733120000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_156_checked : witnessBatch_156.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_160 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 1), (71, 3)], 61109475720775209, 120728074613760000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 1), (71, 4)], 4338772776175039839, 8571693630139200000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 1), (73, 1)], 12463969332087, 24609605760000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 1), (73, 2)], 909869761242351, 1796833782720000, 74⟩, 1000, [[((79, 2), [789886935584019, 2069755809849, 23949756999, 103856481, 1076677, 10731, 59, 3])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_160_checked : witnessBatch_160.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_164 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 1), (73, 3)], 66420492570691623, 131169198700800000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 1), (73, 4)], 4848695957660488479, 9575351837720640000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 2), (61, 1)], 614490762002481, 1216856321568000, 62⟩, 1000, [[((101, 2), [425006458959069, 5130349666351, 17884573889, 46891371, 395213, 707, 1, 7, 9, 21])]]⟩,
  ⟨⟨[(43, 2), (59, 2), (61, 2)], 37483936482151341, 74247862330512000, 62⟩, 1000, [[((101, 1), [1492265504413593, 33577926054309, 936764284001, 7924641699, 198243717, 15093, 637, 9, 21, 39]), ((103, 1), [85316895181791, 1440637091439, 9514541673, 3249897, 6903, 3, 21, 27])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_164_checked : witnessBatch_164.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_168 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 2), (61, 3)], 2286520125411231801, 4529139228876096000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 2), (67, 1)], 674932476297807, 1334616610752000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 2), (67, 2)], 45220475911953069, 89438939635248000, 68⟩, 1000, [[((89, 1), [255482914756797, 4330218894183, 41124356469, 585709579, 950313, 6321, 49, 7])]]⟩,
  ⟨⟨[(43, 2), (59, 2), (67, 3)], 3029771886100855623, 5992428582276480000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_168_checked : witnessBatch_168.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_172 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 2), (71, 1)], 715226952494691, 1413123470208000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 2), (71, 2)], 50781113627123061, 100351393099632000, 72⟩, 1000, [[((83, 2), [86016988388800287, 2050965250293141, 12510755657127, 64599426801, 236627937, 1573929, 21801, 507, 9, 3])]]⟩,
  ⟨⟨[(43, 2), (59, 2), (71, 3)], 3605459067525737331, 7124968536788736000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 2), (73, 1)], 735374190593133, 1452376899936000, 74⟩, 1000, [[((79, 1), [1021191461563, 8676674461, 12763647, 263081, 2133, 91, 9, 1])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_172_checked : witnessBatch_172.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_176 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 2), (73, 2)], 53682315913298709, 106043140410192000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 2), (73, 3)], 3918809061670805757, 7741168876658880000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 3), (61, 1)], 36254954958146379, 71794866620160000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 3), (61, 2)], 2211552252446929119, 4380644845549440000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_176_checked : witnessBatch_176.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_180 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 3), (67, 1)], 39821016101570613, 78742756938240000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 3), (67, 2)], 2668008078805231071, 5276922696581760000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 3), (71, 1)], 42198390197186769, 83374683816960000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 3), (71, 2)], 2996085704000260599, 5920760532723840000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_180_checked : witnessBatch_180.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_184 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 3), (73, 1)], 43387077244994847, 85690647256320000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 3), (73, 2)], 3167256638884623831, 6256575231431040000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 4), (61, 1)], 2139042342530636361, 4235897474237088000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 4), (67, 1)], 2349439949992666167, 4645823036260032000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_184_checked : witnessBatch_184.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_188 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (59, 4), (71, 1)], 2489705021634019371, 4919106744275328000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (59, 4), (73, 1)], 2559837557454695973, 5055748598282976000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 1), (67, 1)], 11827314293067, 23368040064000, 68⟩, 1000, [[((79, 1), [706241745391, 21157986213, 146553589, 527223, 2989, 9])]]⟩,
  ⟨⟨[(43, 2), (61, 1), (67, 2)], 792430057635489, 1566002331936000, 68⟩, 1000, [[((83, 1), [800405179119, 5834261979, 74755317, 920673, 15687, 3, 21, 27])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_188_checked : witnessBatch_188.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_192 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (61, 1), (67, 3)], 53092813861577763, 104922499887360000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 1), (67, 4)], 3557218528725710121, 7029807836100768000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 1), (71, 1)], 12533422609071, 24742630656000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 1), (71, 2)], 889873005244041, 1757070424224000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_192_checked : witnessBatch_192.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_196 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (61, 1), (71, 3)], 63180983372326911, 124752343767552000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 1), (71, 4)], 4485849819435210681, 8857416751143840000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 1), (73, 1)], 12886476767073, 25429925952000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 1), (73, 2)], 940712803996329, 1856728242144000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_196_checked : witnessBatch_196.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_200 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (61, 1), (73, 3)], 68672034691732017, 135541505324160000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 1), (73, 4)], 5013058532496437241, 9894530232311328000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 2), (67, 1)], 721466171877087, 1425827347776000, 68⟩, 1000, [[((83, 1), [6079976877429, 32629571793, 75041407, 96363, 559, 7])]]⟩,
  ⟨⟨[(43, 2), (61, 2), (67, 2)], 48338233515764829, 95551400350224000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_200_checked : witnessBatch_200.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_204 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (61, 2), (67, 3)], 3238661645556243543, 6401964791514240000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 2), (71, 1)], 764538779153331, 1509699544704000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 2), (71, 2)], 54282253319886501, 107209635723216000, 72⟩, 1000, [[((79, 1), [172615948648353, 2205051423939, 12268941503, 46112157, 83993, 2769, 117, 1, 3, 7])]]⟩,
  ⟨⟨[(43, 2), (61, 2), (71, 3)], 3854039985711941571, 7611905104397568000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_204_checked : witnessBatch_204.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_208 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (61, 2), (73, 1)], 786075082791453, 1551635643168000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 2), (73, 2)], 57383481043776069, 113290370000496000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 2), (73, 3)], 4188994116195653037, 8270217978085440000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 3), (67, 1)], 44009436484502307, 86975845118208000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_208_checked : witnessBatch_208.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_212 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (61, 3), (67, 2)], 2948632244461654569, 5828660679465792000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 3), (71, 1)], 46636865528353191, 92092071301632000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 3), (71, 2)], 3311217452513076561, 6539816118961728000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 3), (73, 1)], 47950580050278633, 94650184393344000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_212_checked : witnessBatch_212.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_216 : List FinalPrimeWitnessCover := [⟨⟨[(43, 2), (61, 3), (73, 2)], 3500392343670340209, 6910742517259968000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 4), (67, 1)], 2684575625554640727, 5305526929114560000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 4), (71, 1)], 2844848797229544651, 5617616748474240000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 2), (61, 4), (73, 1)], 2924985383066996613, 5773661658154080000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_216_checked : witnessBatch_216.all FinalPrimeWitnessCover.check = true := by decide +kernel

def covers : List FinalPrimeWitnessCover := witnessBatch_0 ++ witnessBatch_4 ++ witnessBatch_8 ++ witnessBatch_12 ++ witnessBatch_16 ++ witnessBatch_20 ++ witnessBatch_24 ++ witnessBatch_28 ++ witnessBatch_32 ++ witnessBatch_36 ++ witnessBatch_40 ++ witnessBatch_44 ++ witnessBatch_48 ++ witnessBatch_52 ++ witnessBatch_56 ++ witnessBatch_60 ++ witnessBatch_64 ++ witnessBatch_68 ++ witnessBatch_72 ++ witnessBatch_76 ++ witnessBatch_80 ++ witnessBatch_84 ++ witnessBatch_88 ++ witnessBatch_92 ++ witnessBatch_96 ++ witnessBatch_100 ++ witnessBatch_104 ++ witnessBatch_108 ++ witnessBatch_112 ++ witnessBatch_116 ++ witnessBatch_120 ++ witnessBatch_124 ++ witnessBatch_128 ++ witnessBatch_132 ++ witnessBatch_136 ++ witnessBatch_140 ++ witnessBatch_144 ++ witnessBatch_148 ++ witnessBatch_152 ++ witnessBatch_156 ++ witnessBatch_160 ++ witnessBatch_164 ++ witnessBatch_168 ++ witnessBatch_172 ++ witnessBatch_176 ++ witnessBatch_180 ++ witnessBatch_184 ++ witnessBatch_188 ++ witnessBatch_192 ++ witnessBatch_196 ++ witnessBatch_200 ++ witnessBatch_204 ++ witnessBatch_208 ++ witnessBatch_212 ++ witnessBatch_216

theorem checked : covers.all FinalPrimeWitnessCover.check = true :=
  appendChecks witnessBatch_0 _ witnessBatch_0_checked (appendChecks witnessBatch_4 _ witnessBatch_4_checked (appendChecks witnessBatch_8 _ witnessBatch_8_checked (appendChecks witnessBatch_12 _ witnessBatch_12_checked (appendChecks witnessBatch_16 _ witnessBatch_16_checked (appendChecks witnessBatch_20 _ witnessBatch_20_checked (appendChecks witnessBatch_24 _ witnessBatch_24_checked (appendChecks witnessBatch_28 _ witnessBatch_28_checked (appendChecks witnessBatch_32 _ witnessBatch_32_checked (appendChecks witnessBatch_36 _ witnessBatch_36_checked (appendChecks witnessBatch_40 _ witnessBatch_40_checked (appendChecks witnessBatch_44 _ witnessBatch_44_checked (appendChecks witnessBatch_48 _ witnessBatch_48_checked (appendChecks witnessBatch_52 _ witnessBatch_52_checked (appendChecks witnessBatch_56 _ witnessBatch_56_checked (appendChecks witnessBatch_60 _ witnessBatch_60_checked (appendChecks witnessBatch_64 _ witnessBatch_64_checked (appendChecks witnessBatch_68 _ witnessBatch_68_checked (appendChecks witnessBatch_72 _ witnessBatch_72_checked (appendChecks witnessBatch_76 _ witnessBatch_76_checked (appendChecks witnessBatch_80 _ witnessBatch_80_checked (appendChecks witnessBatch_84 _ witnessBatch_84_checked (appendChecks witnessBatch_88 _ witnessBatch_88_checked (appendChecks witnessBatch_92 _ witnessBatch_92_checked (appendChecks witnessBatch_96 _ witnessBatch_96_checked (appendChecks witnessBatch_100 _ witnessBatch_100_checked (appendChecks witnessBatch_104 _ witnessBatch_104_checked (appendChecks witnessBatch_108 _ witnessBatch_108_checked (appendChecks witnessBatch_112 _ witnessBatch_112_checked (appendChecks witnessBatch_116 _ witnessBatch_116_checked (appendChecks witnessBatch_120 _ witnessBatch_120_checked (appendChecks witnessBatch_124 _ witnessBatch_124_checked (appendChecks witnessBatch_128 _ witnessBatch_128_checked (appendChecks witnessBatch_132 _ witnessBatch_132_checked (appendChecks witnessBatch_136 _ witnessBatch_136_checked (appendChecks witnessBatch_140 _ witnessBatch_140_checked (appendChecks witnessBatch_144 _ witnessBatch_144_checked (appendChecks witnessBatch_148 _ witnessBatch_148_checked (appendChecks witnessBatch_152 _ witnessBatch_152_checked (appendChecks witnessBatch_156 _ witnessBatch_156_checked (appendChecks witnessBatch_160 _ witnessBatch_160_checked (appendChecks witnessBatch_164 _ witnessBatch_164_checked (appendChecks witnessBatch_168 _ witnessBatch_168_checked (appendChecks witnessBatch_172 _ witnessBatch_172_checked (appendChecks witnessBatch_176 _ witnessBatch_176_checked (appendChecks witnessBatch_180 _ witnessBatch_180_checked (appendChecks witnessBatch_184 _ witnessBatch_184_checked (appendChecks witnessBatch_188 _ witnessBatch_188_checked (appendChecks witnessBatch_192 _ witnessBatch_192_checked (appendChecks witnessBatch_196 _ witnessBatch_196_checked (appendChecks witnessBatch_200 _ witnessBatch_200_checked (appendChecks witnessBatch_204 _ witnessBatch_204_checked (appendChecks witnessBatch_208 _ witnessBatch_208_checked (appendChecks witnessBatch_212 _ witnessBatch_212_checked (witnessBatch_216_checked))))))))))))))))))))))))))))))))))))))))))))))))))))))

def expectedStates : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) (43, 2)).filter
    (fun state => state.active (10 ^ 21))

set_option maxRecDepth 16384 in
theorem coverage : covers.map FinalPrimeWitnessCover.state = expectedStates := by decide +kernel

theorem groupPseudoperfect (state : FinalPrimePrefix) (found : state ∈ expectedStates)
    (last : ℕ × ℕ)
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [last]) = true)
    (primes : ∀ x ∈ fixedPrimePrefix ++ state.factors ++ [last], x.1.Prime)
    (ordered : (fixedPrimePrefix ++ state.factors ++ [last]).Pairwise (fun a b => a.1 < b.1)) :
    (((fixedPrimePrefix ++ state.factors ++ [last]).map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  rw [← coverage] at found
  obtain ⟨cover, hcover, rfl⟩ := List.mem_map.mp found
  exact cover.sound (List.all_eq_true.mp checked cover hcover) last member deficient primes ordered


end WitnessReplay_43_2


namespace WitnessReplay_43_3

open Erdos470Audit

private theorem appendChecks (left right : List FinalPrimeWitnessCover)
    (leftChecked : left.all FinalPrimeWitnessCover.check = true)
    (rightChecked : right.all FinalPrimeWitnessCover.check = true) :
    (left ++ right).all FinalPrimeWitnessCover.check = true := by
  rw [List.all_append, leftChecked, rightChecked]
  rfl

set_option maxRecDepth 16384 in
def witnessBatch_0 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (47, 1), (53, 1)], 309972869066133, 617775206400000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (53, 2)], 16428562060505049, 32753526220800000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (53, 3)], 870713789206767597, 1735948329984000000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (59, 1)], 345064137262299, 686416896000000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (59, 2)], 20358784098475641, 40510037145600000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (59, 3)], 1201168261810062819, 2390103631872000000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (61, 1)], 356761226661021, 709297459200000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (61, 2)], 21762434826322281, 43278585292800000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_0_checked : witnessBatch_0.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_8 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (47, 1), (61, 3)], 1327508524405659141, 2640005143142400000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (67, 1)], 391852494857187, 777939148800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (67, 2)], 26254117155431529, 52133363251200000, 68⟩, 1000, [[((139, 1), [25850734117299, 433945177029, 1261045391, 17565457, 128037, 1677, 47, 1])]]⟩,
  ⟨⟨[(43, 3), (47, 1), (67, 3)], 1759025849413912443, 3492946778112000000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (71, 1)], 415246673654631, 823700275200000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (71, 2)], 29482513829478801, 58494159820800000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (71, 3)], 2093258481892994871, 4153096787558400000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (73, 1)], 426943763053353, 846580838400000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_8_checked : witnessBatch_8.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_16 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (47, 1), (73, 2)], 31166894702894769, 61811841484800000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (73, 3)], 2275183313311318137, 4512275868672000000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (79, 1)], 462035031249519, 915222528000000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (79, 2)], 36500767468712001, 72314019993600000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (79, 3)], 2883560630028248079, 5712819019776000000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (83, 1)], 485429210046963, 960983654400000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (83, 2)], 40290624433897929, 79773083596800000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (83, 3)], 3344121828013528107, 6621177378816000000, 84⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_16_checked : witnessBatch_16.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_24 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (47, 1), (89, 1)], 520520478243129, 1029625344000000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (89, 2)], 46326322563638481, 91648095897600000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 1), (89, 3)], 4123042708163824809, 8156691975168000000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (53, 1)], 14568724846108251, 29048305017600000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (53, 2)], 772142416843737303, 1540098097507200000, 54⟩, 1000, [[((367, 1), [3564167519610243, 1740327212367, 11473194769, 26235729, 163611, 2809, 63, 7])]]⟩,
  ⟨⟨[(43, 3), (47, 2), (59, 1)], 16218014451328053, 32275894464000000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (59, 2)], 956862852628355127, 1904815704950400000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (61, 1)], 16767777653067987, 33351757612800000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_24_checked : witnessBatch_24.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_32 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (47, 2), (61, 2)], 1022834436837147207, 2034995145955200000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (67, 1)], 18417067258287789, 36579347059200000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (67, 2)], 1233943506305281863, 2451354184540800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (71, 1)], 19516593661767657, 38731073356800000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (71, 2)], 1385678149985503647, 2750444139907200000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (73, 1)], 20066356863507591, 39806936505600000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (73, 2)], 1464844051036054143, 2906444296483200000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (79, 1)], 21715646468727393, 43034525952000000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_32_checked : witnessBatch_32.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_40 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (47, 2), (79, 2)], 1715536071029464047, 3400265481782400000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (83, 1)], 22815172872207261, 45186252249600000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (83, 2)], 1893659348393202663, 3750996868291200000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (89, 1)], 24464462477427063, 48413841696000000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 2), (89, 2)], 2177337160491008607, 4309369842518400000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 3), (53, 1)], 684730067767087797, 1365283206144000000, 54⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 3), (59, 1)], 762246679212418491, 1516981340160000000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 3), (61, 1)], 788085549694195389, 1567547384832000000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_40_checked : witnessBatch_40.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_48 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (47, 3), (67, 1)], 865602161139526083, 1719245518848000000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 3), (71, 1)], 917279902103079879, 1820377608192000000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 3), (73, 1)], 943118772584856777, 1870943652864000000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 3), (79, 1)], 1020635384030187471, 2022641786880000000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 3), (83, 1)], 1072313124993741267, 2123773876224000000, 84⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (47, 3), (89, 1)], 1149829736439071961, 2275472010240000000, 90⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (59, 1)], 389114878189401, 772219008000000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (59, 2)], 22957777813174659, 45573791788800000, 60⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_48_checked : witnessBatch_48.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_56 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (53, 1), (59, 3)], 1354508890977304881, 2688866585856000000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (61, 1)], 402305213043279, 797959641600000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (61, 2)], 24540617995640019, 48688408454400000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (61, 3)], 1496977697734041159, 2970005786035200000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (67, 1)], 441876217604913, 875181542400000, 68⟩, 1000, [[((103, 2), [89769724681077, 508624327089, 240778629, 365753, 3339, 67, 9, 3])]]⟩,
  ⟨⟨[(43, 3), (53, 1), (67, 2)], 29605706579529171, 58650033657600000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (67, 3)], 1983582340828454457, 3929565125376000000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (71, 1)], 468256887312669, 926662809600000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_56_checked : witnessBatch_56.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_64 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (53, 1), (71, 2)], 33246238999199499, 65805929798400000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (71, 3)], 2360482968943164429, 4672233886003200000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (73, 1)], 481447222166547, 952403443200000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (73, 2)], 35145647218157931, 69538321670400000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (73, 3)], 2565632246925528963, 5076310352256000000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (79, 1)], 521018226728181, 1029625344000000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (79, 2)], 41160439911526299, 81353272492800000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 1), (79, 3)], 3251674753010577621, 6426921397248000000, 80⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_64_checked : witnessBatch_64.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_72 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (53, 2), (59, 1)], 20623088544038253, 40941907776000000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (59, 2)], 1216762224098256927, 2416254923913600000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (61, 1)], 21322176291293787, 42306638035200000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (61, 2)], 1300652753768921007, 2581387285276800000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (67, 1)], 23419439533060389, 46400828812800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (67, 2)], 1569102448715046063, 3109537895587200000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (71, 1)], 24817615027571457, 49130289331200000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (71, 2)], 1762050666957573447, 3488932907644800000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_72_checked : witnessBatch_72.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_80 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (53, 2), (73, 1)], 25516702774826991, 50495019590400000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (73, 2)], 1862719302562370343, 3686818795228800000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (79, 1)], 27613966016593593, 54589210368000000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 2), (79, 2)], 2181503315310893847, 4313229984201600000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 3), (59, 1)], 1093023692834027409, 2169935412480000000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 3), (61, 1)], 1130075343438570711, 2242266592896000000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 3), (67, 1)], 1241230295252200617, 2459260134144000000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 3), (71, 1)], 1315333596461287221, 2603922494976000000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_80_checked : witnessBatch_80.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_88 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (53, 3), (73, 1)], 1352385247065830523, 2676253675392000000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (53, 3), (79, 1)], 1463540198879460429, 2893247216640000000, 80⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (61, 1)], 447849199425537, 886621824000000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (61, 2)], 27318801164957757, 54098231616000000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (61, 3)], 1666446871062423177, 3300006428928000000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (67, 1)], 491899940352639, 972423936000000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (67, 2)], 32957296003626813, 65166704064000000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (67, 3)], 2208138832242996471, 4366183472640000000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_88_checked : witnessBatch_88.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_96 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (59, 1), (71, 1)], 521267100970707, 1029625344000000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (71, 2)], 37009964168920197, 73117699776000000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (71, 3)], 2627707455993333987, 5191370984448000000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (73, 1)], 535950681279741, 1058226048000000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (73, 2)], 39124399733421093, 77264801856000000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 1), (73, 3)], 2856081180539739789, 5640344835840000000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 2), (61, 1)], 26423102766106683, 52325464646400000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 2), (61, 2)], 1611809268732507663, 3192697302537600000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_96_checked : witnessBatch_96.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_104 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (59, 2), (67, 1)], 29022096480805701, 57389219289600000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 2), (67, 2)], 1944480464213981967, 3845921651510400000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 2), (71, 1)], 30754758957271713, 60765055718400000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 2), (71, 2)], 2183587885966291623, 4315162915113600000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 2), (73, 1)], 31621090195504719, 62452973932800000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 2), (73, 2)], 2308339584271844487, 4559911056201600000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 3), (61, 1)], 1558963063200294297, 3087217191168000000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 3), (67, 1)], 1712303692367536359, 3385980145152000000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_104_checked : witnessBatch_104.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_112 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (59, 3), (71, 1)], 1814530778479031067, 3585155447808000000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (59, 3), (73, 1)], 1865644321534778421, 3684743099136000000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 1), (67, 1)], 508574514601881, 1004838067200000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 1), (67, 2)], 34074492478326027, 67338927532800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 1), (67, 3)], 2282990996047843809, 4511722921728000000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 1), (71, 1)], 538937172190053, 1063946188800000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 1), (71, 2)], 38264539225493763, 75554956435200000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 1), (71, 3)], 2716782285010057173, 5364416683929600000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_112_checked : witnessBatch_112.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_120 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (61, 1), (73, 1)], 554118500984139, 1093500249600000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 1), (73, 2)], 40450650571842147, 79840295251200000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 1), (73, 3)], 2952897491744476731, 5828356330368000000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 2), (67, 1)], 31023045390714741, 61311329164800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 2), (67, 2)], 2078544041177887647, 4108760691235200000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 2), (71, 1)], 32875167503593233, 64917877939200000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 2), (71, 2)], 2334136892755119543, 4610070970876800000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 2), (73, 1)], 33801228560032479, 66721152326400000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_120_checked : witnessBatch_120.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_128 : List FinalPrimeWitnessCover := [⟨⟨[(43, 3), (61, 2), (73, 2)], 2467489684882370967, 4871545757020800000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 3), (67, 1)], 1892405768833599201, 3740007286118400000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 3), (71, 1)], 2005385217719187213, 3960007714713600000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(43, 3), (61, 3), (73, 1)], 2061874942161981219, 4070007929011200000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_128_checked : witnessBatch_128.all FinalPrimeWitnessCover.check = true := by decide +kernel

def covers : List FinalPrimeWitnessCover := witnessBatch_0 ++ witnessBatch_8 ++ witnessBatch_16 ++ witnessBatch_24 ++ witnessBatch_32 ++ witnessBatch_40 ++ witnessBatch_48 ++ witnessBatch_56 ++ witnessBatch_64 ++ witnessBatch_72 ++ witnessBatch_80 ++ witnessBatch_88 ++ witnessBatch_96 ++ witnessBatch_104 ++ witnessBatch_112 ++ witnessBatch_120 ++ witnessBatch_128

theorem checked : covers.all FinalPrimeWitnessCover.check = true :=
  appendChecks witnessBatch_0 _ witnessBatch_0_checked (appendChecks witnessBatch_8 _ witnessBatch_8_checked (appendChecks witnessBatch_16 _ witnessBatch_16_checked (appendChecks witnessBatch_24 _ witnessBatch_24_checked (appendChecks witnessBatch_32 _ witnessBatch_32_checked (appendChecks witnessBatch_40 _ witnessBatch_40_checked (appendChecks witnessBatch_48 _ witnessBatch_48_checked (appendChecks witnessBatch_56 _ witnessBatch_56_checked (appendChecks witnessBatch_64 _ witnessBatch_64_checked (appendChecks witnessBatch_72 _ witnessBatch_72_checked (appendChecks witnessBatch_80 _ witnessBatch_80_checked (appendChecks witnessBatch_88 _ witnessBatch_88_checked (appendChecks witnessBatch_96 _ witnessBatch_96_checked (appendChecks witnessBatch_104 _ witnessBatch_104_checked (appendChecks witnessBatch_112 _ witnessBatch_112_checked (appendChecks witnessBatch_120 _ witnessBatch_120_checked (witnessBatch_128_checked))))))))))))))))

def expectedStates : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) (43, 3)).filter
    (fun state => state.active (10 ^ 21))

set_option maxRecDepth 16384 in
theorem coverage : covers.map FinalPrimeWitnessCover.state = expectedStates := by decide +kernel

theorem groupPseudoperfect (state : FinalPrimePrefix) (found : state ∈ expectedStates)
    (last : ℕ × ℕ)
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [last]) = true)
    (primes : ∀ x ∈ fixedPrimePrefix ++ state.factors ++ [last], x.1.Prime)
    (ordered : (fixedPrimePrefix ++ state.factors ++ [last]).Pairwise (fun a b => a.1 < b.1)) :
    (((fixedPrimePrefix ++ state.factors ++ [last]).map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  rw [← coverage] at found
  obtain ⟨cover, hcover, rfl⟩ := List.mem_map.mp found
  exact cover.sound (List.all_eq_true.mp checked cover hcover) last member deficient primes ordered


end WitnessReplay_43_3


namespace Erdos470Audit

private theorem largePrefixes (factor : ℕ × ℕ)
    (choice : factor ∈ prefixPrimePowers (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) 31)
    (large : 43 ≤ factor.1 ∧ factor.1 < 47)
    (state : FinalPrimePrefix)
    (found : state ∈ prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) factor)
    (active : state.active (10 ^ 21) = true) (last : ℕ × ℕ)
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [last]) = true)
    (primes : ∀ x ∈ fixedPrimePrefix ++ state.factors ++ [last], x.1.Prime)
    (ordered : (fixedPrimePrefix ++ state.factors ++ [last]).Pairwise (fun a b => a.1 < b.1)) :
    (((fixedPrimePrefix ++ state.factors ++ [last]).map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  have listed : factor ∈ (prefixPrimePowers (10 ^ 21) 2 (27 * 343 * 169)
      (40 * 400 * 183) 31).filter (fun pair => 43 ≤ pair.1 ∧ pair.1 < 47) :=
    List.mem_filter.mpr ⟨choice, decide_eq_true large⟩
  have choices : (prefixPrimePowers (10 ^ 21) 2 (27 * 343 * 169)
      (40 * 400 * 183) 31).filter (fun pair => 43 ≤ pair.1 ∧ pair.1 < 47) = [(43, 1), (43, 2), (43, 3), (43, 4), (43, 5), (43, 6)] := by decide +kernel
  rw [choices] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact WitnessReplay_43_1.groupPseudoperfect state
      (List.mem_filter.mpr ⟨found, active⟩) last member deficient primes ordered
  · exact WitnessReplay_43_2.groupPseudoperfect state
      (List.mem_filter.mpr ⟨found, active⟩) last member deficient primes ordered
  · exact WitnessReplay_43_3.groupPseudoperfect state
      (List.mem_filter.mpr ⟨found, active⟩) last member deficient primes ordered
  · have inBatch : state ∈ PrefixCoverage_43_4.group_43_4 :=
      PrefixCoverage_43_4.group_43_4_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_43_4.group_43_4_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_43_4.group_43_5 :=
      PrefixCoverage_43_4.group_43_5_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_43_4.group_43_5_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_43_4.group_43_6 :=
      PrefixCoverage_43_4.group_43_6_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_43_4.group_43_6_empty
      inBatch member deficient).elim

private theorem largeBranch (tail : List (ℕ × ℕ)) (length : tail.length = 4)
    (large : 43 ≤ (tail.head?.map Prod.fst).getD 0 ∧ (tail.head?.map Prod.fst).getD 0 < 47)
    (lower : ∀ x ∈ tail, 31 ≤ x.1) (exponents : ∀ x ∈ tail, 0 < x.2)
    (primes : ∀ x ∈ fixedPrimePrefix ++ tail, x.1.Prime)
    (ordered : (fixedPrimePrefix ++ tail).Pairwise (fun a b => a.1 < b.1))
    (within : (((fixedPrimePrefix ++ tail).map fun x => x.1 ^ x.2).prod) < 10 ^ 21)
    (primitive : ∀ d ∈ (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).properDivisors,
      d.Deficient) :
    ¬ (((fixedPrimePrefix ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Weird := by
  intro weird
  have candidate := mem_fixedPrimeCandidates tail length lower exponents primes ordered
    within weird.1 primitive
  obtain ⟨enumerated, deficient⟩ := List.mem_filter.mp candidate
  obtain ⟨suffix, fromSearch, equal⟩ := List.mem_map.mp enumerated
  have sameTail : suffix = tail := (List.append_right_inj _).mp equal
  subst suffix
  obtain ⟨state, found, last, eq, member⟩ := mem_enumerateFinalPrefixes (slots := 3) fromSearch
  obtain ⟨factor, choice, grouped⟩ := mem_prefixesAfterFactor (slots := 2) found
  have largeFactor : 43 ≤ factor.1 ∧ factor.1 < 47 := by
    obtain ⟨rest, _, rfl⟩ := List.mem_map.mp grouped
    simpa [eq, FinalPrimePrefix.prepend] using large
  apply weird.2
  rw [eq, ← List.append_assoc] at deficient primes ordered ⊢
  exact largePrefixes factor choice largeFactor state grouped
    (FinalPrimePrefix.active_of_member member) last member deficient primes ordered

end Erdos470Audit

open Erdos470Audit

private theorem suffix_bounds (ys : List (ℕ × ℕ)) (start : ℕ)
    (tail : (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) start)) :
    ∀ x ∈ ys, start ≤ x.1 ∧ 0 < x.2 := by
  induction ys generalizing start with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨lower, _, _, _, positive, rest⟩ := tail
    intro x member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨lower, positive⟩
    · obtain ⟨next, positive⟩ := ih (y.1 + 2) rest x member
      exact ⟨by omega, positive⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro xs ys specs order first region key large n within weird primitive
  obtain ⟨prefixSpec, tail, length⟩ := specs
  obtain ⟨a, xsA, ha, restA, eqA⟩ := List.forall₂_cons_left_iff.mp prefixSpec
  obtain ⟨b, xsB, hb, restB, eqB⟩ := List.forall₂_cons_left_iff.mp restA
  obtain ⟨c, xsC, hc, restC, eqC⟩ := List.forall₂_cons_left_iff.mp restB
  have eqNil := List.forall₂_nil_left_iff.mp restC
  subst xs xsA xsB xsC
  have ea : a = (3, 3) := Prod.ext ha.2.1.symm (ha.2.2.2 rfl).symm
  have eb : b = (7, 3) := Prod.ext hb.2.1.symm (hb.2.2.2 rfl).symm
  have ec : c = (13, 2) := Prod.ext hc.2.1.symm (hc.2.2.2 rfl).symm
  subst a b c
  have bound := suffix_bounds ys 31 tail
  exact Erdos470Audit.largeBranch ys length ⟨large, region.2⟩ (fun x hx => (bound x hx).1) (fun x hx => (bound x hx).2)
    order.1 order.2 within primitive weird
