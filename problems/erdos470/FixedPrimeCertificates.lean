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

set_option maxRecDepth 2048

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

#print axioms first_candidate_witness
#print axioms checkExcessWitness_sound
#print axioms pseudoperfect_of_witness_batch
#print axioms FinalPrimeWitnessCover.sound
#print axioms FinalPrimeWitnessCover.check_of_intervals
#print axioms first_enumerated_replay
#print axioms fixedPrimeBranch_not_weird
#print axioms mem_fixedPrimeCandidates
#print axioms maximalDivisorSums_spec
#print axioms checkMaximalDeficiency_of_primitive
#print axioms mem_enumerateSuffix
#print axioms mem_finalInterval_cover
#print axioms mem_enumerateFinalPrefixes
#print axioms fixedActivePrefixes_covered
#print axioms FinalPrimePrefix.no_candidate_of_empty_batch
#print axioms FinalPrimePrefix.no_candidate_of_empty_intervals
#print axioms FinalPrimePrefix.no_candidate_of_checked_divisor
#print axioms FinalPrimePrefix.active_of_member
#print axioms fixedPrimeBranch_not_weird_of_prefixes
#print axioms primitive_prefix_deficient
#print axioms mem_scanExponentCandidates
#print axioms mem_scanPrimeCandidates
#print axioms first_candidate_pseudoperfect
#print axioms checkFactoredCandidate_sound
#print axioms pseudoperfect_of_checkExcess
#print axioms checkExcess_sound
#print axioms subsetSumBits_sound
#print axioms pseudoperfect_of_excess_bit
#print axioms not_abundant_of_cutoff
#print axioms sigma_of_prime_powers
#print axioms primePowerProduct_bound
#print axioms primePowerSum_bound
#print axioms pseudoperfect_of_excess
#print axioms proper_divisors_deficient_iff
#print axioms exceptional_case_1
#print axioms exceptional_case_2
#print axioms exceptional_case_3
#print axioms exceptional_case_4

end Erdos470Audit
