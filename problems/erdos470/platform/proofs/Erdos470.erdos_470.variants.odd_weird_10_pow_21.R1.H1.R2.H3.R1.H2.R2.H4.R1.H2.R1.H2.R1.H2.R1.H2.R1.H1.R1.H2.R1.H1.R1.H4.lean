import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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


namespace PrefixCoverage_47_4

open Erdos470Audit

theorem firstChoices :
    prefixPrimePowers (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) 31 =
      [(31, 1), (31, 2), (31, 3), (31, 4), (31, 5), (31, 6), (37, 1), (37, 2), (37, 3), (37, 4), (37, 5), (37, 6), (41, 1), (41, 2), (41, 3), (41, 4), (41, 5), (41, 6), (43, 1), (43, 2), (43, 3), (43, 4), (43, 5), (43, 6), (47, 1), (47, 2), (47, 3), (47, 4), (47, 5), (53, 1), (53, 2), (53, 3), (53, 4), (53, 5), (59, 1), (59, 2), (59, 3), (59, 4), (59, 5)] := by decide +kernel

def activeGroup (factor : ℕ × ℕ) : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) factor).filter
    (fun state => state.active (10 ^ 21))


set_option maxRecDepth 16384 in
def group_47_4 : List FinalPrimePrefix := [⟨[(47, 4), (53, 1), (59, 1)], 23881626497266083, 47298518593920000, 60⟩,
  ⟨[(47, 4), (53, 1), (59, 2)], 1409015963338698897, 2791400905684512000, 60⟩,
  ⟨[(47, 4), (53, 1), (61, 1)], 24691173158190357, 48875135880384000, 62⟩,
  ⟨[(47, 4), (53, 1), (61, 2)], 1506161562649611777, 2982171597346656000, 62⟩,
  ⟨[(47, 4), (53, 1), (67, 1)], 27119813140963179, 53604987739776000, 68⟩,
  ⟨[(47, 4), (53, 1), (67, 2)], 1817027480444532993, 3592322487208224000, 68⟩,
  ⟨[(47, 4), (53, 1), (71, 1)], 28738906462811727, 56758222312704000, 72⟩,
  ⟨[(47, 4), (53, 1), (71, 2)], 2040462358859632617, 4030622092845216000, 72⟩,
  ⟨[(47, 4), (53, 1), (73, 1)], 29548453123736001, 58334839599168000, 74⟩,
  ⟨[(47, 4), (53, 1), (73, 2)], 2157037078032728073, 4259231599382496000, 74⟩,
  ⟨[(47, 4), (53, 2), (59, 1)], 1265726204355102399, 2507697383970240000, 60⟩,
  ⟨[(47, 4), (53, 2), (61, 1)], 1308632177384088921, 2591287296769248000, 62⟩,
  ⟨[(47, 4), (53, 2), (67, 1)], 1437350096471048487, 2842057035166272000, 68⟩,
  ⟨[(47, 4), (53, 2), (71, 1)], 1523162042529021531, 3009236860764288000, 72⟩,
  ⟨[(47, 4), (53, 2), (73, 1)], 1566068015558008053, 3092826773563296000, 74⟩,
  ⟨[(47, 4), (59, 1), (61, 1)], 27486400308174171, 54305706533760000, 62⟩,
  ⟨[(47, 4), (59, 1), (61, 2)], 1676670418798624431, 3313523997051840000, 62⟩,
  ⟨[(47, 4), (59, 1), (67, 1)], 30189980666355237, 59561097488640000, 68⟩,
  ⟨[(47, 4), (59, 1), (67, 2)], 2022728704645800879, 3991469430231360000, 68⟩,
  ⟨[(47, 4), (59, 2), (61, 1)], 1621697618182276089, 3204941780600736000, 62⟩,
  ⟨[(47, 4), (59, 2), (67, 1)], 1781208859314958983, 3515097436787904000, 68⟩,
  ⟨[(47, 4), (61, 1), (67, 1)], 31213369841485923, 61546467404928000, 68⟩,
  ⟨[(47, 4), (61, 1), (67, 2)], 2091295779379556841, 4124518411239072000, 68⟩,
  ⟨[(47, 4), (61, 2), (67, 1)], 1904015560330641303, 3755327196658752000, 68⟩]

set_option maxRecDepth 16384 in
theorem group_47_4_coverage : activeGroup (47, 4) = group_47_4 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_47_4_empty : group_47_4.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_47_5 : List FinalPrimePrefix := [⟨[(47, 5), (53, 1), (59, 1)], 1122436445371505901, 2223030383400960000, 60⟩,
  ⟨[(47, 5), (53, 1), (61, 1)], 1160485138434946779, 2297131396180992000, 62⟩,
  ⟨[(47, 5), (53, 1), (67, 1)], 1274631217625269413, 2519434434521088000, 68⟩,
  ⟨[(47, 5), (53, 1), (71, 1)], 1350728603752151169, 2667636460081152000, 72⟩,
  ⟨[(47, 5), (53, 1), (73, 1)], 1388777296815592047, 2741737472861184000, 74⟩,
  ⟨[(47, 5), (59, 1), (61, 1)], 1291860814484186037, 2552368217978880000, 62⟩,
  ⟨[(47, 5), (59, 1), (67, 1)], 1418929091318696139, 2799371593912320000, 68⟩,
  ⟨[(47, 5), (61, 1), (67, 1)], 1467028382549838381, 2892683980376064000, 68⟩]

set_option maxRecDepth 16384 in
theorem group_47_5_coverage : activeGroup (47, 5) = group_47_5 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_47_5_empty : group_47_5.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_53_3 : List FinalPrimePrefix := [⟨[(53, 3), (59, 1), (61, 1)], 838598428602207, 1652776358400000, 62⟩,
  ⟨[(53, 3), (59, 1), (61, 2)], 51154504144734627, 100846015545600000, 62⟩,
  ⟨[(53, 3), (59, 1), (61, 3)], 3120424752828812247, 6151633605964800000, 62⟩,
  ⟨[(53, 3), (59, 2), (61, 1)], 49477307287530213, 97541351418240000, 62⟩,
  ⟨[(53, 3), (59, 2), (61, 2)], 3018115744539342993, 5951595684116160000, 62⟩,
  ⟨[(53, 3), (59, 3), (61, 1)], 2919161129964282567, 5754967279948800000, 62⟩]

set_option maxRecDepth 16384 in
theorem group_53_3_coverage : activeGroup (53, 3) = group_53_3 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_53_3_empty : group_53_3.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_53_4 : List FinalPrimePrefix := [⟨[(53, 4), (59, 1), (61, 1)], 44445716715916971, 87597157887360000, 62⟩,
  ⟨[(53, 4), (59, 1), (61, 2)], 2711188719670935231, 5344839488514240000, 62⟩,
  ⟨[(53, 4), (59, 2), (61, 1)], 2622297286239101289, 5169692267985696000, 62⟩]

set_option maxRecDepth 16384 in
theorem group_53_4_coverage : activeGroup (53, 4) = group_53_4 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_53_4_empty : group_53_4.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_53_5 : List FinalPrimePrefix := [⟨[(53, 5), (59, 1), (61, 1)], 2355622985943599463, 4642649378922240000, 62⟩]

set_option maxRecDepth 16384 in
theorem group_53_5_coverage : activeGroup (53, 5) = group_53_5 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_53_5_empty : group_53_5.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_59_1 : List FinalPrimePrefix := []

set_option maxRecDepth 16384 in
theorem group_59_1_coverage : activeGroup (59, 1) = group_59_1 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_59_1_empty : group_59_1.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_59_2 : List FinalPrimePrefix := []

set_option maxRecDepth 16384 in
theorem group_59_2_coverage : activeGroup (59, 2) = group_59_2 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_59_2_empty : group_59_2.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_59_3 : List FinalPrimePrefix := []

set_option maxRecDepth 16384 in
theorem group_59_3_coverage : activeGroup (59, 3) = group_59_3 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_59_3_empty : group_59_3.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_59_4 : List FinalPrimePrefix := []

set_option maxRecDepth 16384 in
theorem group_59_4_coverage : activeGroup (59, 4) = group_59_4 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_59_4_empty : group_59_4.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


set_option maxRecDepth 16384 in
def group_59_5 : List FinalPrimePrefix := []

set_option maxRecDepth 16384 in
theorem group_59_5_coverage : activeGroup (59, 5) = group_59_5 := by decide +kernel


set_option maxRecDepth 16384 in
theorem group_59_5_empty : group_59_5.all (fun state => state.candidates.isEmpty) = true := by decide +kernel


end PrefixCoverage_47_4


namespace WitnessReplay_47_1

open Erdos470Audit

private theorem appendChecks (left right : List FinalPrimeWitnessCover)
    (leftChecked : left.all FinalPrimeWitnessCover.check = true)
    (rightChecked : right.all FinalPrimeWitnessCover.check = true) :
    (left ++ right).all FinalPrimeWitnessCover.check = true := by
  rw [List.all_append, leftChecked, rightChecked]
  rfl

set_option maxRecDepth 16384 in
def witnessBatch_0 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 1), (59, 1)], 230022504621, 455362560000, 60⟩, 1000, [[((79, 1), [76674168207, 8519352023, 254196957, 1322721, 29939, 27, 7, 1]), ((83, 1), [58029993567, 8519352023, 169330707, 591003, 5499, 91, 21, 3]), ((89, 1), [38553677799, 70242627, 628719, 28143, 27, 147]), ((97, 1), [1149460767, 15222501, 299439, 819])]]⟩,
  ⟨⟨[(47, 1), (53, 1), (59, 2)], 13571327772639, 26873980416000, 60⟩, 1000, [[((101, 2), [386222627511, 4780566037, 5416731, 55601, 1239, 3])]]⟩,
  ⟨⟨[(47, 1), (53, 1), (59, 3)], 800708338585701, 1585572433920000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (59, 4)], 47241791976556359, 93548781190656000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (59, 5)], 2787265726616825181, 5519378097838080000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (61, 1)], 237819877659, 470541312000, 62⟩, 1000, [[((79, 1), [57105684909, 10249738317, 389230569, 19105281, 521703, 8967, 53, 79]), ((83, 1), [46664420439, 693352413, 12611933, 130221, 1521, 63, 13, 3]), ((89, 1), [16679250679, 99966321, 635193, 4459, 39, 7])]]⟩,
  ⟨⟨[(47, 1), (53, 1), (61, 2)], 14507012537199, 28710609408000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (61, 3)], 884927764769139, 1751354763264000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_0_checked : witnessBatch_0.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_8 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 1), (61, 4)], 53980593650917479, 106832648148480000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (61, 5)], 3292816212705966219, 6516791544646656000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (67, 1)], 261211996773, 516077568000, 68⟩, 1000, [[((71, 1), [56370978027, 8972448849, 136688643, 1238027, 639, 49]), ((73, 1), [51397508799, 1382074057, 8910307, 9849, 117, 13]), ((79, 1), [14666487381, 42842709, 619281, 147, 159, 189])]]⟩,
  ⟨⟨[(47, 1), (53, 1), (67, 2)], 17501203783791, 34584786432000, 68⟩, 1000, [[((83, 2), [27407545548201, 722396405367, 115262847, 46163, 987, 27, 9, 1])]]⟩,
  ⟨⟨[(47, 1), (53, 1), (67, 3)], 1172580653513997, 2317188280320000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (67, 4)], 78562903785437799, 155251622370816000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (67, 5)], 5263714553624332533, 10401858706434048000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (71, 1)], 276806742849, 546435072000, 72⟩, 1000, [[((73, 1), [21892624299, 503523267, 14280903, 440271, 3087, 219])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_8_checked : witnessBatch_8.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_16 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 1), (71, 2)], 19653278742279, 38804479488000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (71, 3)], 1395382790701809, 2755125633024000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (71, 4)], 99072178139828439, 195613927534080000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (71, 5)], 7034124647927819169, 13888588862509056000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (73, 1)], 284604115887, 561613824000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (73, 2)], 20776100459751, 41005398528000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (73, 3)], 1516655333561823, 2993401681920000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 1), (73, 4)], 110715839350013079, 218518330369536000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_16_checked : witnessBatch_16.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_24 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 1), (73, 5)], 8082256272550954767, 15951838124565504000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (59, 1)], 12191192744913, 24142648320000, 60⟩, 1000, [[((101, 2), [16641557231481, 346945750137, 2748669651, 7561971, 30603, 303, 351, 477])]]⟩,
  ⟨⟨[(47, 1), (53, 2), (59, 2)], 719280371949867, 1424818628352000, 60⟩, 1000, [[((101, 1), [35146259103501, 1700426411229, 17923310457, 347010447, 2154503, 40651, 7, 9, 13, 49]), ((103, 1), [9327191024907, 52695994491, 836444357, 3435747, 35329, 531, 27, 9])]]⟩,
  ⟨⟨[(47, 1), (53, 2), (59, 3)], 42437541945042153, 84064701450240000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (59, 4)], 2503814974757487027, 4959817787941632000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (61, 1)], 12604453515927, 24947403264000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (61, 2)], 768871664471547, 1522193976576000, 62⟩, 1000, [[((97, 1), [13562566185441, 333856562949, 10316409243, 57388983, 420979, 273, 13, 1])]]⟩,
  ⟨⟨[(47, 1), (53, 2), (61, 3)], 46901171532764367, 92854234948608000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_24_checked : witnessBatch_24.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_32 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 2), (61, 4)], 2860971463498626387, 5664108734242560000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (67, 1)], 13844235828969, 27361668096000, 68⟩, 1000, [[((83, 1), [219749775063, 17084787811, 136688643, 1200927, 2613, 13, 27, 49])]]⟩,
  ⟨⟨[(47, 1), (53, 2), (67, 2)], 927563800540923, 1833634139904000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (67, 3)], 62146774636241841, 122853889751040000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (67, 4)], 4163833900628203347, 8231211015697152000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (71, 1)], 14670757370997, 28971177984000, 72⟩, 1000, [[((79, 2), [6328025209233, 92864101603, 1637909721, 4775247, 81291, 2303, 47, 1])]]⟩,
  ⟨⟨[(47, 1), (53, 2), (71, 2)], 1041623773340787, 2057356014336000, 72⟩, 1000, [[((79, 1), [11910302228097, 14570813901, 84362697, 1591749, 38493, 117, 159, 441])]]⟩,
  ⟨⟨[(47, 1), (53, 2), (71, 3)], 73955287907195877, 146072679395328000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_32_checked : witnessBatch_32.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_40 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 2), (71, 4)], 5250825441410907267, 10371160639445760000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (73, 1)], 15084018142011, 29775932928000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (73, 2)], 1101133324366803, 2174045481216000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (73, 3)], 80382732678776619, 158705722506240000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 2), (73, 4)], 5867939485550693187, 11585518145332992000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (59, 1)], 646133215480389, 1279568793600000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (59, 2)], 38121859713342951, 75515884968960000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (59, 3)], 2249189723087234109, 4455458539315200000, 60⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_40_checked : witnessBatch_40.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_48 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 3), (61, 1)], 668036036344131, 1322221086720000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (61, 2)], 40750198216991991, 80676812436480000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (61, 3)], 2485762091236511451, 4921306884771840000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (67, 1)], 733744498935357, 1450177966080000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (67, 2)], 49160881428668919, 97183249873920000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (67, 3)], 3293779055720817573, 6511299067699200000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (71, 1)], 777550140662841, 1535482552320000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (71, 2)], 55206059987061711, 109040587361280000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_48_checked : witnessBatch_48.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_56 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 3), (71, 3)], 3919630259081381481, 7741903028797440000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (73, 1)], 799452961526583, 1578134845440000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (73, 2)], 58360066191440559, 115225169863680000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 3), (73, 3)], 4260284831975160807, 8411458726195200000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 4), (59, 1)], 34245060420460617, 67817154493440000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 4), (59, 2)], 2020458564807176403, 4002342401021184000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 4), (61, 1)], 35405909926238943, 70077726309888000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 4), (61, 2)], 2159760505500575523, 4275871590811392000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_56_checked : witnessBatch_56.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_64 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 4), (67, 1)], 38888458443573921, 76859441759232000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 4), (67, 2)], 2605526715719452707, 5150712883776768000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 4), (71, 1)], 41210157455130573, 81380585392128000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 4), (71, 2)], 2925921179314270683, 5779151848749312000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 4), (73, 1)], 42371006960908899, 83641157208576000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 4), (73, 2)], 3093083508146349627, 6106934762134272000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 5), (59, 1)], 1814988202284412701, 3594309196584960000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 5), (61, 1)], 1876513226090663979, 3714119503137792000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_64_checked : witnessBatch_64.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_72 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (53, 5), (67, 1)], 2061088297509417813, 4073550422796288000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 5), (71, 1)], 2184138345121920369, 4313171035901952000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (53, 5), (73, 1)], 2245663368928171647, 4432981342454784000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 1), (61, 1)], 264742882677, 522823680000, 62⟩, 1000, [[((67, 1), [64973527983, 11134823063, 355046601, 557373, 6097, 39, 59, 67]), ((71, 1), [45512698959, 4215461913, 86825403, 630693, 2891, 7]), ((73, 1), [36395914191, 95471649, 62769, 549]), ((79, 2), [239353952019, 7890789627, 561151773, 13801221, 10797, 237, 9, 3])]]⟩,
  ⟨⟨[(47, 1), (59, 1), (61, 2)], 16149315843297, 31900677120000, 62⟩, 1000, [[((79, 1), [460077876531, 2097551673, 89409957, 1515423, 5369, 117, 3, 1])]]⟩,
  ⟨⟨[(47, 1), (59, 1), (61, 3)], 985108266441117, 1945949736960000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 1), (61, 4)], 60091604252908137, 118702942387200000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 1), (61, 5)], 3665587859427396357, 7240879494051840000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_72_checked : witnessBatch_72.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_80 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (59, 1), (67, 1)], 290783166219, 573419520000, 68⟩, 1000, [[((71, 2), [212347956093, 5571812259, 202592607, 1565109, 13419, 531, 21, 3])]]⟩,
  ⟨⟨[(47, 1), (59, 1), (67, 2)], 19482472136673, 38427540480000, 68⟩, 1000, [[((71, 1), [257637459807, 13846817439, 379117557, 7737093, 20237, 273, 27, 1])]]⟩,
  ⟨⟨[(47, 1), (59, 1), (67, 3)], 1305325633157091, 2574653644800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 1), (67, 4)], 87456817421525097, 172501802634240000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 1), (67, 5)], 5859606767242181499, 11557620784926720000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 2), (61, 1)], 15619830077943, 30855310848000, 62⟩, 1000, [[((79, 1), [444993355989, 45870658197, 848921913, 2558889, 29939, 79])]]⟩,
  ⟨⟨[(47, 1), (59, 2), (61, 2)], 952809634754523, 1882671628032000, 62⟩, 1000, [[((83, 2), [56840685958693, 1271822577389, 2063835753, 46888443, 55601, 1911, 273, 39, 3, 1])]]⟩,
  ⟨⟨[(47, 1), (59, 2), (61, 3)], 58121387720025903, 114843466976256000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_80_checked : witnessBatch_80.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_88 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (59, 2), (61, 4)], 3545404650921580083, 7005451983217920000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 2), (67, 1)], 17156206806921, 33841308672000, 68⟩, 1000, [[((71, 1), [386818254459, 5934350331, 104862303, 324441, 9447, 213, 21, 3])]]⟩,
  ⟨⟨[(47, 1), (59, 2), (67, 2)], 1149465856063707, 2267865347328000, 68⟩, 1000, [[((73, 1), [20673474507, 43446753, 48363, 1029, 117, 9])]]⟩,
  ⟨⟨[(47, 1), (59, 2), (67, 3)], 77014212356268369, 151947475937280000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 2), (67, 4)], 5159952227869980723, 10180481385464064000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 3), (61, 1)], 921569974598637, 1820472053760000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 3), (61, 2)], 56215768450516857, 111078157731840000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 3), (61, 3)], 3429161875481528277, 6775796984094720000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_88_checked : witnessBatch_88.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_96 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (59, 3), (67, 1)], 1012216201608339, 1996646768640000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 3), (67, 2)], 67818485507758713, 133804695951360000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 3), (67, 3)], 4543838529019833771, 8964943991193600000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 4), (61, 1)], 54372628501319583, 107407859885568000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 4), (61, 2)], 3316730338580494563, 6553611837856512000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 4), (67, 1)], 59720755894892001, 117802168906752000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 4), (67, 2)], 4001290644957764067, 7894477701589248000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (59, 5), (61, 1)], 3207985081577855397, 6337063741962240000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_96_checked : witnessBatch_96.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_104 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (59, 5), (67, 1)], 3523524597798628059, 6950327975055360000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 1), (67, 1)], 300640222701, 592533504000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 1), (67, 2)], 20142894920967, 39708458496000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 1), (67, 3)], 1349573959704789, 2660475432960000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 1), (67, 4)], 90421455300220863, 178251862722048000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 1), (67, 5)], 6058237505114797821, 11942874811090944000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 2), (67, 1)], 18339053584761, 36154100736000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 2), (67, 2)], 1228716590178987, 2422856427264000, 68⟩, 1000, [[((71, 2), [142780487565807, 1448982309411, 20940042851, 6293511, 73059, 427])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_104_checked : witnessBatch_104.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_112 : List FinalPrimeWitnessCover := [⟨⟨[(47, 1), (61, 2), (67, 3)], 82324011541992129, 162331912304640000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 2), (67, 4)], 5515708773313472643, 10876238656088832000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 3), (67, 1)], 1118682268670421, 2205409701888000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 3), (67, 2)], 74951712000918207, 147794882522112000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 3), (67, 3)], 5021764704061519869, 9902289561477120000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 4), (67, 1)], 68239618388895681, 134530001372160000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 4), (67, 2)], 4572054432056010627, 9015488474307840000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 1), (61, 5), (67, 1)], 4162616721722636541, 8206330093258752000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_112_checked : witnessBatch_112.all FinalPrimeWitnessCover.check = true := by decide +kernel

def covers : List FinalPrimeWitnessCover := witnessBatch_0 ++ witnessBatch_8 ++ witnessBatch_16 ++ witnessBatch_24 ++ witnessBatch_32 ++ witnessBatch_40 ++ witnessBatch_48 ++ witnessBatch_56 ++ witnessBatch_64 ++ witnessBatch_72 ++ witnessBatch_80 ++ witnessBatch_88 ++ witnessBatch_96 ++ witnessBatch_104 ++ witnessBatch_112

theorem checked : covers.all FinalPrimeWitnessCover.check = true :=
  appendChecks witnessBatch_0 _ witnessBatch_0_checked (appendChecks witnessBatch_8 _ witnessBatch_8_checked (appendChecks witnessBatch_16 _ witnessBatch_16_checked (appendChecks witnessBatch_24 _ witnessBatch_24_checked (appendChecks witnessBatch_32 _ witnessBatch_32_checked (appendChecks witnessBatch_40 _ witnessBatch_40_checked (appendChecks witnessBatch_48 _ witnessBatch_48_checked (appendChecks witnessBatch_56 _ witnessBatch_56_checked (appendChecks witnessBatch_64 _ witnessBatch_64_checked (appendChecks witnessBatch_72 _ witnessBatch_72_checked (appendChecks witnessBatch_80 _ witnessBatch_80_checked (appendChecks witnessBatch_88 _ witnessBatch_88_checked (appendChecks witnessBatch_96 _ witnessBatch_96_checked (appendChecks witnessBatch_104 _ witnessBatch_104_checked (witnessBatch_112_checked))))))))))))))

def expectedStates : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) (47, 1)).filter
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


end WitnessReplay_47_1


namespace WitnessReplay_47_2

open Erdos470Audit

private theorem appendChecks (left right : List FinalPrimeWitnessCover)
    (leftChecked : left.all FinalPrimeWitnessCover.check = true)
    (rightChecked : right.all FinalPrimeWitnessCover.check = true) :
    (left ++ right).all FinalPrimeWitnessCover.check = true := by
  rw [List.all_append, leftChecked, rightChecked]
  rfl

set_option maxRecDepth 16384 in
def witnessBatch_0 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (53, 1), (59, 1)], 10811057717187, 21411527040000, 60⟩, 1000, [[((101, 1), [140151049857, 1935024357, 12664197, 468637, 1113, 7, 9, 49])]]⟩,
  ⟨⟨[(47, 2), (53, 1), (59, 2)], 637852405314033, 1263636954144000, 60⟩, 1000, [[((103, 1), [19676189801541, 941283977067, 29628793467, 630399861, 3295593, 17437, 189, 47])]]⟩,
  ⟨⟨[(47, 2), (53, 1), (59, 3)], 37633291913527947, 74554937153280000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (59, 4)], 2220364222898148873, 4398741648902304000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (61, 1)], 11177534249973, 22125244608000, 62⟩, 1000, [[((97, 2), [5785214794983, 74934053649, 821321019, 2076867, 17437, 117, 13, 1])]]⟩,
  ⟨⟨[(47, 2), (53, 1), (61, 2)], 681829589248353, 1349996779872000, 62⟩, 1000, [[((97, 1), [23068528132923, 1648039424811, 27445541571, 99986991, 188307, 873, 39, 3])]]⟩,
  ⟨⟨[(47, 2), (53, 1), (61, 3)], 41591604944149533, 82350160430976000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (61, 4)], 2537087901593121513, 5023360143148320000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_0_checked : witnessBatch_0.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_8 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (53, 1), (67, 1)], 12276963848331, 24266397312000, 68⟩, 1000, [[((83, 1), [392371197309, 8824011287, 180081863, 92379, 2209, 7])]]⟩,
  ⟨⟨[(47, 2), (53, 1), (67, 2)], 822556577838177, 1626205478688000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (67, 3)], 55111290715157859, 108956123930880000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (67, 4)], 3692456477915576553, 7300060660227744000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (71, 1)], 13009916913903, 25693832448000, 72⟩, 1000, [[((79, 2), [19392140305629, 1491703100433, 47991523797, 149006403, 530583, 3871, 1, 7, 9, 21])]]⟩,
  ⟨⟨[(47, 2), (53, 1), (71, 2)], 923704100887113, 1824618962592000, 72⟩, 1000, [[((79, 1), [23684720535567, 560711094489, 23084720113, 545969907, 4775247, 100251, 553, 3, 7, 9])]]⟩,
  ⟨⟨[(47, 2), (53, 1), (71, 3)], 65582991162985023, 129548303202816000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (71, 4)], 4656392372571936633, 9197929884258720000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_8_checked : witnessBatch_8.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_16 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (53, 1), (73, 1)], 13376393446689, 26407550016000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (73, 2)], 976476721608297, 1928108009952000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (73, 3)], 71282800677405681, 140752241585280000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 1), (73, 4)], 5203644449450614713, 10274913992584224000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 2), (59, 1)], 572986059010911, 1135207442880000, 60⟩, 1000, [[((103, 1), [25648658877933, 791873821977, 5317988571, 51630957, 951139, 1593, 47, 117])]]⟩,
  ⟨⟨[(47, 2), (53, 2), (59, 2)], 33806177481643749, 66996159253968000, 60⟩, 1000, [[((107, 1), [1039144208714703, 23624163159779, 445738927543, 4216946643, 28959147, 73723, 169, 7]), ((109, 2), [48502740569908149, 53070922263177, 482125778771, 1885759239, 7792083, 22419, 423, 1])]]⟩,
  ⟨⟨[(47, 2), (53, 2), (59, 3)], 1994564471416981191, 3952792316108160000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 2), (61, 1)], 592409315248569, 1173047690976000, 62⟩, 1000, [[((97, 1), [30069965242863, 1188174918411, 8326005961, 89722269, 1522001, 13677, 159, 273])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_16_checked : witnessBatch_16.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_24 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (53, 2), (61, 2)], 36136968230162709, 71574829273584000, 62⟩, 1000, [[((101, 1), [949735568890563, 15189982442271, 77168564291, 688879893, 3887793, 35451, 507, 13]), ((103, 2), [26496447297933249, 449475634308267, 8165149132959, 12038912847, 188106737, 4626423, 11529, 427])]]⟩,
  ⟨⟨[(47, 2), (53, 2), (61, 3)], 2204355062039925249, 4366083505812672000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 2), (67, 1)], 650679083961543, 1286568435264000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 2), (67, 2)], 43595498625423381, 86219005286736000, 68⟩, 1000, [[((89, 2), [60233724858185697, 327723487402857, 676338313833, 3381340599, 19576529, 74571, 91, 21])]]⟩,
  ⟨⟨[(47, 2), (53, 2), (67, 3)], 2920898407903366527, 5776692274335360000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 2), (71, 1)], 689525596436859, 1362248931456000, 72⟩, 1000, [[((79, 1), [32834552211279, 2027186264691, 8536903609, 3950037, 122059, 4563, 39, 1])]]⟩,
  ⟨⟨[(47, 2), (53, 2), (71, 2)], 48956317347016989, 96738594257424000, 72⟩, 1000, [[((83, 2), [37966910976426887, 109776209757471, 660559088007, 2071044801, 1144591, 15687, 13, 21, 27, 53])]]⟩,
  ⟨⟨[(47, 2), (53, 2), (71, 3)], 3475898531638206219, 6868459112401152000, 72⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_24_checked : witnessBatch_24.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_32 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (53, 2), (73, 1)], 708948852674517, 1400089179552000, 74⟩, 1000, [[((79, 2), [804609890805903, 59366820828693, 147941525739, 211003653, 701757, 4977, 21, 63])]]⟩,
  ⟨⟨[(47, 2), (53, 2), (73, 2)], 51753266245239741, 102225430231344000, 74⟩, 1000, [[((79, 1), [976476721608297, 40782715717289, 1079100549849, 13108742787, 112727979, 291447, 3087, 47, 49, 91])]]⟩,
  ⟨⟨[(47, 2), (53, 2), (73, 3)], 3777988435902501093, 7462475327012160000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 3), (59, 1)], 30368261127578283, 60166390982400000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 3), (59, 2)], 1791727406527118697, 3550819841144640000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 3), (61, 1)], 31397693708174157, 62171937348480000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 3), (61, 2)], 1915259316198623577, 3793490951440320000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 3), (67, 1)], 34485991449961779, 68188576446720000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_32_checked : witnessBatch_32.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_40 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (53, 3), (67, 2)], 2310561427147439193, 4569637395113280000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 3), (71, 1)], 36544856611153527, 72199669178880000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 3), (71, 2)], 2594684819391900417, 5127179284883520000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 3), (73, 1)], 37574289191749401, 74205215544960000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 3), (73, 2)], 2742923110997706273, 5417983507965120000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 4), (59, 1)], 1609517839761648999, 3188819118576960000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 4), (61, 1)], 1664077766533230321, 3295113089196192000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 4), (67, 1)], 1827757546847974287, 3613995001053888000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_40_checked : witnessBatch_40.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_48 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (53, 4), (71, 1)], 1936877400391136931, 3826582942292352000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (53, 4), (73, 1)], 1991437327162718253, 3932876912911584000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 1), (61, 1)], 12442915485819, 24583605120000, 62⟩, 1000, [[((79, 1), [646278976581, 61028765343, 447019209, 7950191, 125847, 3087, 329, 1, 3, 7])]]⟩,
  ⟨⟨[(47, 2), (59, 1), (61, 2)], 759017844634959, 1499996422080000, 62⟩, 1000, [[((83, 1), [2643773599593, 92616086927, 851593197, 4014959, 21411, 637, 21, 61])]]⟩,
  ⟨⟨[(47, 2), (59, 1), (61, 3)], 46300088522732499, 91500178256640000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 1), (61, 4)], 2824305399886682439, 5581511270164800000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 1), (67, 1)], 13666808812293, 26962663680000, 68⟩, 1000, [[((71, 1), [609129582971, 15690940083, 111283263, 1771947, 36049, 71, 9, 1]), ((73, 2), [17254305652857, 1145438626059, 23432737419, 364521339, 83013, 511, 7, 1])]]⟩,
  ⟨⟨[(47, 2), (59, 1), (67, 2)], 915676190423631, 1806894976320000, 68⟩, 1000, [[((73, 1), [21227171133987, 268409212617, 8848655361, 16685613, 139503, 2773, 13, 7])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_48_checked : witnessBatch_48.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_56 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (59, 1), (67, 3)], 61350304758383277, 121062359923200000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 1), (67, 4)], 4110470418811679559, 8111178511364160000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 2), (61, 1)], 734132013663321, 1450842428832000, 62⟩, 1000, [[((83, 1), [4748886067653, 100180617453, 681500799, 5478837, 111813, 147, 9, 3])]]⟩,
  ⟨⟨[(47, 2), (59, 2), (61, 2)], 44782052833462581, 88524788843088000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 2), (61, 3)], 2731705222841217441, 5400035520112704000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 2), (67, 1)], 806341719925287, 1591246534848000, 68⟩, 1000, [[((73, 1), [25581462648651, 754102073543, 16804238577, 100582209, 116289, 819, 9, 1])]]⟩,
  ⟨⟨[(47, 2), (59, 2), (67, 2)], 54024895234994229, 106636918519152000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 2), (67, 3)], 3619667980744613343, 7144696941467520000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_56_checked : witnessBatch_56.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_64 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (59, 3), (61, 1)], 43313788806135939, 85600113027840000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 3), (61, 2)], 2642141117174292279, 5222987541682560000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 3), (67, 1)], 47574161475591933, 93883994933760000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 3), (67, 2)], 3187468818864659511, 6291608307546240000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 4), (61, 1)], 2555513539562020401, 5050407078369312000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (59, 4), (67, 1)], 2806875527059924047, 5539156150469568000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (61, 1), (67, 1)], 14130090466947, 27861419136000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (61, 1), (67, 2)], 946716061285449, 1867124808864000, 68⟩, 1000, [[((71, 2), [1723508726955561, 89823185427339, 4418447121387, 67004614089, 475210029, 2364229, 40937, 1521, 27, 63])]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_64_checked : witnessBatch_64.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_72 : List FinalPrimeWitnessCover := [⟨⟨[(47, 2), (61, 1), (67, 3)], 63429976106125083, 125097771920640000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (61, 1), (67, 4)], 4249808399110380561, 8381551128409632000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (61, 2), (67, 1)], 861935518483767, 1699995945024000, 68⟩, 1000, [[((71, 1), [4832774367239, 31409048657, 231375501, 2195817, 45227, 183, 189, 273])]]⟩,
  ⟨⟨[(47, 2), (61, 2), (67, 2)], 57749679738412389, 113924728256976000, 68⟩, 1000, [[((73, 2), [38744560408661667, 474583656524159, 972745444307, 3628696617, 2742779, 16497, 9, 3])]]⟩,
  ⟨⟨[(47, 2), (61, 2), (67, 3)], 3869228542473630063, 7632981793157760000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (61, 3), (67, 1)], 52578066627509787, 103700202024192000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (61, 3), (67, 2)], 3522730464043155729, 6949438538591808000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 2), (61, 4), (67, 1)], 3207262064278097007, 6325712772853440000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_72_checked : witnessBatch_72.all FinalPrimeWitnessCover.check = true := by decide +kernel

def covers : List FinalPrimeWitnessCover := witnessBatch_0 ++ witnessBatch_8 ++ witnessBatch_16 ++ witnessBatch_24 ++ witnessBatch_32 ++ witnessBatch_40 ++ witnessBatch_48 ++ witnessBatch_56 ++ witnessBatch_64 ++ witnessBatch_72

theorem checked : covers.all FinalPrimeWitnessCover.check = true :=
  appendChecks witnessBatch_0 _ witnessBatch_0_checked (appendChecks witnessBatch_8 _ witnessBatch_8_checked (appendChecks witnessBatch_16 _ witnessBatch_16_checked (appendChecks witnessBatch_24 _ witnessBatch_24_checked (appendChecks witnessBatch_32 _ witnessBatch_32_checked (appendChecks witnessBatch_40 _ witnessBatch_40_checked (appendChecks witnessBatch_48 _ witnessBatch_48_checked (appendChecks witnessBatch_56 _ witnessBatch_56_checked (appendChecks witnessBatch_64 _ witnessBatch_64_checked (witnessBatch_72_checked)))))))))

def expectedStates : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) (47, 2)).filter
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


end WitnessReplay_47_2


namespace WitnessReplay_47_3

open Erdos470Audit

private theorem appendChecks (left right : List FinalPrimeWitnessCover)
    (leftChecked : left.all FinalPrimeWitnessCover.check = true)
    (rightChecked : right.all FinalPrimeWitnessCover.check = true) :
    (left ++ right).all FinalPrimeWitnessCover.check = true := by
  rw [List.all_append, leftChecked, rightChecked]
  rfl

set_option maxRecDepth 16384 in
def witnessBatch_0 : List FinalPrimeWitnessCover := [⟨⟨[(47, 3), (53, 1), (59, 1)], 508119712707789, 1006351257600000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (59, 2)], 29979063049759551, 59391496719360000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (59, 3)], 1768764719935813509, 3504115078963200000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (61, 1)], 525344109748731, 1039896299520000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (61, 2)], 32045990694672591, 63450446791680000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (61, 3)], 1954805432375028051, 3870494026813440000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (67, 1)], 577017300871557, 1140531425280000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (67, 2)], 38660159158394319, 76432378014720000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_0_checked : witnessBatch_0.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_8 : List FinalPrimeWitnessCover := [⟨⟨[(47, 3), (53, 1), (67, 3)], 2590230663612419373, 5120986099507200000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (71, 1)], 611466094953441, 1207621509120000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (71, 2)], 43414092741694311, 85757899668480000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (71, 3)], 3082400584660296081, 6088827648983040000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (73, 1)], 628690491994383, 1241166551040000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (73, 2)], 45894405915589959, 90621930746880000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 1), (73, 3)], 3350291631838067007, 6615417717043200000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 2), (59, 1)], 26930344773512817, 53355252787200000, 60⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_8_checked : witnessBatch_8.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_16 : List FinalPrimeWitnessCover := [⟨⟨[(47, 3), (53, 2), (59, 2)], 1588890341637256203, 3148849168657920000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 2), (61, 1)], 27843237816682743, 55133761213440000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 2), (61, 2)], 1698437506817647323, 3364048688232960000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 2), (67, 1)], 30581916946192521, 60469286492160000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 2), (67, 2)], 2048988435394898907, 4052331449187840000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 2), (71, 1)], 32407703032532373, 64026303344640000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 2), (71, 2)], 2300946915309798483, 4546756791682560000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 2), (73, 1)], 33320596075702299, 65804811770880000, 74⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_16_checked : witnessBatch_16.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_24 : List FinalPrimeWitnessCover := [⟨⟨[(47, 3), (53, 2), (73, 2)], 2432403513526267827, 4804640513487360000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 3), (59, 1)], 1427308272996179301, 2827847033856000000, 60⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 3), (61, 1)], 1475691604284185379, 2922108601651200000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 3), (67, 1)], 1620841598148203613, 3204893305036800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 3), (71, 1)], 1717608260724215769, 3393416440627200000, 72⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (53, 3), (73, 1)], 1765991592012221847, 3487678008422400000, 74⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 1), (61, 1)], 584817027833493, 1155440332800000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 1), (61, 2)], 35673838697843073, 70500496435200000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_24_checked : witnessBatch_24.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_32 : List FinalPrimeWitnessCover := [⟨⟨[(47, 3), (59, 1), (61, 3)], 2176104160568427453, 4300548918681600000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 1), (67, 1)], 642340014177771, 1267257139200000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 1), (67, 2)], 43036780949910657, 84924864460800000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 1), (67, 3)], 2883464323644014019, 5689984555008000000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 2), (61, 1)], 34504204642176087, 68190236974080000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 2), (61, 2)], 2104756483172741307, 4160704297950720000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 2), (67, 1)], 37898060836488489, 74789292165120000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 2), (67, 2)], 2539170076044728763, 5011982417594880000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_32_checked : witnessBatch_32.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_40 : List FinalPrimeWitnessCover := [⟨⟨[(47, 3), (59, 3), (61, 1)], 2035748073888389133, 4023243238809600000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (59, 3), (67, 1)], 2235985589352820851, 4412589358694400000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (61, 1), (67, 1)], 664114251946509, 1309499043840000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (61, 1), (67, 2)], 44495654880416103, 87755693276160000, 68⟩, 1000, [[((71, 1), [26240657650441, 672861450807, 9290000307, 55050489, 278343, 2961, 1, 3, 9, 13])]]⟩,
  ⟨⟨[(47, 3), (61, 1), (67, 3)], 2981208876987878901, 5879650706841600000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (61, 2), (67, 1)], 40510969368737049, 79900562626560000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (61, 2), (67, 2)], 2714234947705382283, 5354512704253440000, 68⟩, 1000, [[]]⟩,
  ⟨⟨[(47, 3), (61, 3), (67, 1)], 2471169131492959989, 4873955441172480000, 68⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_40_checked : witnessBatch_40.all FinalPrimeWitnessCover.check = true := by decide +kernel

def covers : List FinalPrimeWitnessCover := witnessBatch_0 ++ witnessBatch_8 ++ witnessBatch_16 ++ witnessBatch_24 ++ witnessBatch_32 ++ witnessBatch_40

theorem checked : covers.all FinalPrimeWitnessCover.check = true :=
  appendChecks witnessBatch_0 _ witnessBatch_0_checked (appendChecks witnessBatch_8 _ witnessBatch_8_checked (appendChecks witnessBatch_16 _ witnessBatch_16_checked (appendChecks witnessBatch_24 _ witnessBatch_24_checked (appendChecks witnessBatch_32 _ witnessBatch_32_checked (witnessBatch_40_checked)))))

def expectedStates : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) (47, 3)).filter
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


end WitnessReplay_47_3


namespace WitnessReplay_53_1

open Erdos470Audit

private theorem appendChecks (left right : List FinalPrimeWitnessCover)
    (leftChecked : left.all FinalPrimeWitnessCover.check = true)
    (rightChecked : right.all FinalPrimeWitnessCover.check = true) :
    (left ++ right).all FinalPrimeWitnessCover.check = true := by
  rw [List.all_append, leftChecked, rightChecked]
  rfl

set_option maxRecDepth 16384 in
def witnessBatch_0 : List FinalPrimeWitnessCover := [⟨⟨[(53, 1), (59, 1), (61, 1)], 298539846423, 588176640000, 62⟩, 1000, [[((67, 2), [29030725269, 1162984459, 13417621, 164619, 2301, 27, 9, 1])]]⟩,
  ⟨⟨[(53, 1), (59, 1), (61, 2)], 18210930631803, 35888261760000, 62⟩, 1000, [[((67, 1), [136221095493, 870378561, 3535987, 8281, 67, 9])]]⟩,
  ⟨⟨[(53, 1), (59, 1), (61, 3)], 1110866768539983, 2189193454080000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 1), (61, 4)], 67762872880938963, 133540810185600000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 1), (61, 5)], 4133535245737276743, 8145989430808320000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 2), (61, 1)], 17613850938957, 34712224704000, 62⟩, 1000, [[((67, 1), [170958715473, 4239833633, 54671799, 815997, 14469, 371, 13, 7])]]⟩,
  ⟨⟨[(53, 1), (59, 2), (61, 2)], 1074444907276377, 2118005581536000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 2), (61, 3)], 65541139343858997, 129198900348288000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_0_checked : witnessBatch_0.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_8 : List FinalPrimeWitnessCover := [⟨⟨[(53, 1), (59, 2), (61, 4)], 3998009499975398817, 7881133481120160000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 3), (61, 1)], 1039217205398463, 2048031060480000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 3), (61, 2)], 63392249529306243, 124962927448320000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 3), (61, 3)], 3866927221287680823, 7622771607106560000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 4), (61, 1)], 61313815118509317, 120833842371264000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 4), (61, 2)], 3740142722229068337, 7372813317588576000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 1), (59, 5), (61, 1)], 3617515091992049703, 7129196709707520000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_8_checked : witnessBatch_8.all FinalPrimeWitnessCover.check = true := by decide +kernel

def covers : List FinalPrimeWitnessCover := witnessBatch_0 ++ witnessBatch_8

theorem checked : covers.all FinalPrimeWitnessCover.check = true :=
  appendChecks witnessBatch_0 _ witnessBatch_0_checked (witnessBatch_8_checked)

def expectedStates : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) (53, 1)).filter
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


end WitnessReplay_53_1


namespace WitnessReplay_53_2

open Erdos470Audit

private theorem appendChecks (left right : List FinalPrimeWitnessCover)
    (leftChecked : left.all FinalPrimeWitnessCover.check = true)
    (rightChecked : right.all FinalPrimeWitnessCover.check = true) :
    (left ++ right).all FinalPrimeWitnessCover.check = true := by
  rw [List.all_append, leftChecked, rightChecked]
  rfl

set_option maxRecDepth 16384 in
def witnessBatch_0 : List FinalPrimeWitnessCover := [⟨⟨[(53, 2), (59, 1), (61, 1)], 15822611860419, 31184254080000, 62⟩, 1000, [[((67, 1), [298708085277, 562538767, 17357977, 159393, 2379, 61])]]⟩,
  ⟨⟨[(53, 2), (59, 1), (61, 2)], 965179323485559, 1902742470720000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 2), (59, 1), (61, 3)], 58875938732619099, 116067793685760000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 2), (59, 1), (61, 4)], 3591432262689765039, 7080135917803200000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 2), (59, 2), (61, 1)], 933534099764721, 1840390728288000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 2), (59, 2), (61, 2)], 56945580085647981, 112293518146992000, 62⟩, 1000, [[((71, 2), [30996940849989361, 422020033800911, 889330610679, 11597178411, 255481359, 89739, 1029, 9, 21, 39])]]⟩,
  ⟨⟨[(53, 2), (59, 2), (61, 3)], 3473680385224526841, 6849934290687936000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 2), (59, 3), (61, 1)], 55078511886118539, 108583572706560000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_0_checked : witnessBatch_0.all FinalPrimeWitnessCover.check = true := by decide +kernel

set_option maxRecDepth 16384 in
def witnessBatch_8 : List FinalPrimeWitnessCover := [⟨⟨[(53, 2), (59, 3), (61, 2)], 3359789225053230879, 6625349283047040000, 62⟩, 1000, [[]]⟩,
  ⟨⟨[(53, 2), (59, 4), (61, 1)], 3249632201280993801, 6406431309424608000, 62⟩, 1000, [[]]⟩]

set_option maxRecDepth 16384 in
theorem witnessBatch_8_checked : witnessBatch_8.all FinalPrimeWitnessCover.check = true := by decide +kernel

def covers : List FinalPrimeWitnessCover := witnessBatch_0 ++ witnessBatch_8

theorem checked : covers.all FinalPrimeWitnessCover.check = true :=
  appendChecks witnessBatch_0 _ witnessBatch_0_checked (witnessBatch_8_checked)

def expectedStates : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) (53, 2)).filter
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


end WitnessReplay_53_2


namespace Erdos470Audit

private theorem largePrefixes (factor : ℕ × ℕ)
    (choice : factor ∈ prefixPrimePowers (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) 31)
    (large : 47 ≤ factor.1)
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
      (40 * 400 * 183) 31).filter (fun pair => 47 ≤ pair.1) :=
    List.mem_filter.mpr ⟨choice, decide_eq_true large⟩
  have choices : (prefixPrimePowers (10 ^ 21) 2 (27 * 343 * 169)
      (40 * 400 * 183) 31).filter (fun pair => 47 ≤ pair.1) = [(47, 1), (47, 2), (47, 3), (47, 4), (47, 5), (53, 1), (53, 2), (53, 3), (53, 4), (53, 5), (59, 1), (59, 2), (59, 3), (59, 4), (59, 5)] := by decide +kernel
  rw [choices] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact WitnessReplay_47_1.groupPseudoperfect state
      (List.mem_filter.mpr ⟨found, active⟩) last member deficient primes ordered
  · exact WitnessReplay_47_2.groupPseudoperfect state
      (List.mem_filter.mpr ⟨found, active⟩) last member deficient primes ordered
  · exact WitnessReplay_47_3.groupPseudoperfect state
      (List.mem_filter.mpr ⟨found, active⟩) last member deficient primes ordered
  · have inBatch : state ∈ PrefixCoverage_47_4.group_47_4 :=
      PrefixCoverage_47_4.group_47_4_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_47_4_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_47_4.group_47_5 :=
      PrefixCoverage_47_4.group_47_5_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_47_5_empty
      inBatch member deficient).elim
  · exact WitnessReplay_53_1.groupPseudoperfect state
      (List.mem_filter.mpr ⟨found, active⟩) last member deficient primes ordered
  · exact WitnessReplay_53_2.groupPseudoperfect state
      (List.mem_filter.mpr ⟨found, active⟩) last member deficient primes ordered
  · have inBatch : state ∈ PrefixCoverage_47_4.group_53_3 :=
      PrefixCoverage_47_4.group_53_3_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_53_3_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_47_4.group_53_4 :=
      PrefixCoverage_47_4.group_53_4_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_53_4_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_47_4.group_53_5 :=
      PrefixCoverage_47_4.group_53_5_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_53_5_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_47_4.group_59_1 :=
      PrefixCoverage_47_4.group_59_1_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_59_1_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_47_4.group_59_2 :=
      PrefixCoverage_47_4.group_59_2_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_59_2_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_47_4.group_59_3 :=
      PrefixCoverage_47_4.group_59_3_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_59_3_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_47_4.group_59_4 :=
      PrefixCoverage_47_4.group_59_4_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_59_4_empty
      inBatch member deficient).elim
  · have inBatch : state ∈ PrefixCoverage_47_4.group_59_5 :=
      PrefixCoverage_47_4.group_59_5_coverage ▸ List.mem_filter.mpr ⟨found, active⟩
    exact (FinalPrimePrefix.no_candidate_of_empty_batch _ PrefixCoverage_47_4.group_59_5_empty
      inBatch member deficient).elim

private theorem largeBranch (tail : List (ℕ × ℕ)) (length : tail.length = 4)
    (large : 47 ≤ (tail.head?.map Prod.fst).getD 0)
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
  have largeFactor : 47 ≤ factor.1 := by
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro xs ys specs order first large n within weird primitive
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
  exact Erdos470Audit.largeBranch ys length large (fun x hx => (bound x hx).1) (fun x hx => (bound x hx).2)
    order.1 order.2 within primitive weird
