import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Floor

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
theorem primePower_log_test {x : ℕ} (h : IsPrimePow x) :
    x.minFac ^ Nat.log x.minFac x = x := by
  have hp := Nat.minFac_prime (show x ≠ 1 by have := h.two_le; omega)
  have he := h.minFac_pow_factorization_eq
  have hlog : Nat.log x.minFac x = x.factorization x.minFac :=
    (congrArg (Nat.log x.minFac) he.symm).trans (Nat.log_pow hp.one_lt _)
  rw [hlog, he]

def search : ℕ → ℚ → ℕ → List ℕ → List (List ℕ)
  | 0, prefixRatio, _, _ => if prefixRatio = 2 then [[]] else []
  | slots + 1, prefixRatio, minimum, used =>
      if prefixRatio = 2 then [[]]
      else if 2 < prefixRatio then []
      else if slots = 0 then
        let x := Nat.floor (prefixRatio / (2 - prefixRatio))
        if minimum ≤ x ∧ prefixRatio * ratio x = 2 ∧
            x.minFac ^ Nat.log x.minFac x = x ∧ x.minFac ∉ used then [[x]]
        else []
      else
        (List.range' minimum (cutoffCeiling prefixRatio (slots + 1) + 1 - minimum)).flatMap fun x =>
          if minimum ≤ x ∧ 2 ≤ prefixRatio * ratio x ^ (slots + 1) ∧
              x.minFac ^ Nat.log x.minFac x = x ∧ x.minFac ∉ used then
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
          obtain ⟨hbounds, htest⟩ := Finset.mem_filter.mp hnext
          have hcap := (Finset.mem_Icc.mp hbounds).2
          have hchoice := primePower_log_test (hpowers x (by simp))
          have hfresh := hused x (by simp)
          have hrec : xs ∈ search slots (prefixRatio * ratio x) (x + 1) (x.minFac :: used) :=
            ih (mul_pos hprefix (by linarith)) (by omega) (by simpa using hlen)
              (fun y hy => by have := hlater y hy; omega) (List.pairwise_cons.mp hincr).2
              (fun y hy => hpowers y (by simp [hy])) (List.pairwise_cons.mp hbases).2
              (fun y hy => by
                have hne := (List.pairwise_cons.mp hbases).1 y hy
                simpa [List.mem_cons, Ne.symm hne] using hused y (by simp [hy])) hbalance'
          by_cases hzero : slots = 0
          · have hnil : xs = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
            subst xs
            have heq : prefixRatio * ratio x = 2 := by simpa using hbalance
            have hfloor : Nat.floor (prefixRatio / (2 - prefixRatio)) = x := by
              rw [← final_power_eq hp xpos heq, Nat.floor_natCast]
            simp [search, hp.ne, not_lt_of_ge hp.le, hzero, hfloor, hx, heq, hchoice, hfresh]
          · simp only [search, if_neg hp.ne, if_neg (not_lt_of_ge hp.le), if_neg hzero, List.mem_flatMap]
            refine ⟨x, List.mem_range'_1.mpr ?_, ?_⟩
            · exact ⟨hx, by omega⟩
            · simpa [hx, htest, hchoice, hfresh] using hrec

/-- Convert the integer unitary-divisor balance into the search's rational balance. -/
theorem ratio_balance_of_factorization {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    (∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p)) = 2 := by
  have hnum :
      (∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1)) =
        2 * (n : ℚ) := by
    exact_mod_cast hbalance
  have hden :
      (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have heq : ∀ p ∈ n.primeFactors, ratio (p ^ n.factorization p) =
      (((p ^ n.factorization p : ℕ) : ℚ) + 1) /
        ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hp' := (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hpow : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast pow_ne_zero (n.factorization p) hp'
    unfold ratio
    field_simp
  rw [Finset.prod_congr rfl heq, Finset.prod_div_distrib, hnum, hden]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hn)

/-- The smallest prime divisor of a positive power of a prime is its base. -/
theorem minFac_prime_power {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    (p ^ e).minFac = p := by
  have hpone : p ^ e ≠ 1 := (one_lt_pow₀ hp.one_lt he).ne'
  exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime hpone) hp).mp
    ((Nat.minFac_prime hpone).dvd_of_dvd_pow (Nat.minFac_dvd _))

private theorem exactPowerBase {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (p ^ n.factorization p).minFac = p :=
  minFac_prime_power (Nat.prime_of_mem_primeFactors hp)
    (((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)).ne')

private theorem exactPowerInjective {n : ℕ} (hn : n ≠ 0) :
    Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
  intro p hp q hq he
  simpa [exactPowerBase hn hp, exactPowerBase hn hq] using congrArg Nat.minFac he

/-- The sorted exact prime powers, in the order used by the search. -/
def sortedPowers (n : ℕ) : List ℕ :=
  (n.primeFactors.image fun p => p ^ n.factorization p).sort

private theorem sortedPowerSubset_apply {n slots minimum : ℕ} (hn : n ≠ 0)
    {primes : Finset ℕ} (hsubset : primes ⊆ n.primeFactors)
    (hminimum : ∀ p ∈ primes, minimum ≤ p ^ n.factorization p)
    {used : List ℕ} (hused : ∀ p ∈ primes, p ∉ used)
    {prefixRatio : ℚ}
    (hslots : primes.card ≤ slots)
    (hbalance : prefixRatio * (∏ p ∈ primes, ratio (p ^ n.factorization p)) = 2)
    {conclusion : List ℕ → Prop}
    (solve : ∀ xs : List ℕ, xs.length ≤ slots → (∀ x ∈ xs, minimum ≤ x) →
      xs.Pairwise (· < ·) → (∀ x ∈ xs, IsPrimePow x) →
      (xs.Pairwise fun x y => x.minFac ≠ y.minFac) →
      (∀ x ∈ xs, x.minFac ∉ used) → prefixRatio * (xs.map ratio).prod = 2 →
      conclusion xs) :
    conclusion (primes.image fun p => p ^ n.factorization p).sort := by
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  have hbase (p : ℕ) (hp : p ∈ primes) : (power p).minFac = p :=
    exactPowerBase hn (hsubset hp)
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsubset
  have hpowers : ∀ x ∈ powers.sort, IsPrimePow x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
    exact ⟨p, n.factorization p, (Nat.prime_of_mem_primeFactors (hsubset hp)).prime,
      (Nat.prime_of_mem_primeFactors (hsubset hp)).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors (hsubset hp)), rfl⟩
  have hnodup : (powers.sort.map Nat.minFac).Nodup := by
    apply List.Nodup.map_on _ (Finset.sort_nodup powers _)
    intro x hx y hy he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hy)
    simpa [hbase p hp, hbase q hq] using congrArg power (by simpa [hbase p hp, hbase q hq] using he : p = q)
  have heq : prefixRatio * ((powers.sort).map ratio).prod = 2 := by
    rw [← List.prod_toFinset ratio (Finset.sort_nodup powers _), Finset.sort_toFinset,
      Finset.prod_image hinj]
    exact hbalance
  change conclusion powers.sort
  refine solve _ ?_ ?_ powers.sortedLT_sort.pairwise hpowers ?_ ?_ heq
  · simpa [powers, Finset.length_sort, Finset.card_image_of_injOn hinj] using hslots
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
    exact hminimum p hp
  · exact List.pairwise_map.mp hnodup
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
    rw [hbase p hp]
    exact hused p hp

private theorem sortedPowerSubset_mem_search {n slots minimum : ℕ} (hn : n ≠ 0)
    {primes : Finset ℕ} (hsubset : primes ⊆ n.primeFactors)
    (hmin : 2 ≤ minimum) (hminimum : ∀ p ∈ primes, minimum ≤ p)
    {used : List ℕ} (hused : ∀ p ∈ primes, p ∉ used)
    {prefixRatio : ℚ} (hpos : 0 < prefixRatio)
    (hslots : primes.card ≤ slots)
    (hbalance : prefixRatio * (∏ p ∈ primes, ratio (p ^ n.factorization p)) = 2) :
    (primes.image fun p => p ^ n.factorization p).sort ∈
      search slots prefixRatio minimum used := by
  apply sortedPowerSubset_apply hn hsubset (fun p hp => (hminimum p hp).trans
    (Nat.le_self_pow ((Nat.prime_of_mem_primeFactors (hsubset hp)).factorization_pos_of_dvd
      hn (Nat.dvd_of_mem_primeFactors (hsubset hp))).ne' p)) hused hslots hbalance
  intro xs hlen hmin' hincr hpow hbases hused' hbalance'
  exact search_complete slots hpos hmin hlen hmin' hincr hpow hbases hused' hbalance'

theorem sortedPowers_mem_search {n slots : ℕ} (hn : n ≠ 0)
    (hslots : n.primeFactors.card ≤ slots)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    sortedPowers n ∈ search slots 1 2 [] := by
  apply sortedPowerSubset_mem_search hn (fun _ hp => hp) (by decide)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    (by simp) (by norm_num) hslots
  simpa using ratio_balance_of_factorization hn hbalance

theorem sortedPowers_prod {n : ℕ} (hn : n ≠ 0) : (sortedPowers n).prod = n := by
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := n.primeFactors.image power
  have hinj : Set.InjOn power n.primeFactors := exactPowerInjective hn
  change powers.sort.prod = n
  calc
    powers.sort.prod = ∏ x ∈ powers.sort.toFinset, x := by
      simpa using (List.prod_toFinset id (Finset.sort_nodup powers (· ≤ ·))).symm
    _ = n := by
      rw [Finset.sort_toFinset, Finset.prod_image hinj]
      exact (Nat.prod_primeFactors_pow_factorization hn).symm

/-- A fixed cutoff for the first prime power in a sorted completion. -/
theorem first_lt_of_cutoff {threshold slots x : ℕ} (ht : 0 < threshold)
    (hcut : ratio threshold ^ slots < 2) {xs : List ℕ}
    (hlen : (x :: xs).length ≤ slots) (horder : (x :: xs).Pairwise (· < ·))
    (hbalance : ((x :: xs).map ratio).prod = 2) : x < threshold := by
  by_contra! hge
  have hall : ∀ y ∈ x :: xs, threshold ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hge
    · exact hge.trans ((List.pairwise_cons.mp horder).1 y hy).le
  have h := cutoff_test (prefixRatio := 1) (by norm_num)
    ht (xs := x :: xs) hall hlen (by simpa using hbalance)
  simp only [one_mul] at h
  exact (not_lt_of_ge h) hcut

theorem six_slot_first {x : ℕ} {xs : List ℕ} (hx : IsPrimePow x)
    (hlen : (x :: xs).length ≤ 6) (horder : (x :: xs).Pairwise (· < ·))
    (hbalance : ((x :: xs).map ratio).prod = 2) :
    x ∈ ({2, 3, 4, 5, 7, 8} : Finset ℕ) := by
  have hsmall := first_lt_of_cutoff (threshold := 9) (by decide)
    (by norm_num [ratio]) hlen horder hbalance
  have hlarge := hx.two_le
  interval_cases x <;> try decide
  exact False.elim ((by decide : ¬ (6 : ℕ).minFac ^ Nat.log (6 : ℕ).minFac 6 = 6)
    (primePower_log_test hx))

def evenBranch (first slots : ℕ) : List (List ℕ) :=
  ((search slots (ratio first) (first + 1) [first.minFac]).map (first :: ·)).filter
    (fun xs => xs.any fun x => x % 2 == 0)

section SixSlotCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem six_slot_branch_four : evenBranch 4 5 = [] := by decide +kernel
theorem six_slot_branch_five : evenBranch 5 5 = [] := by decide +kernel
theorem six_slot_branch_seven : evenBranch 7 5 = [] := by decide +kernel
theorem six_slot_branch_eight : evenBranch 8 5 = [] := by decide +kernel

end SixSlotCertificates

/-- The arithmetic and fresh-base checks for a six-slot search's second power. -/
def secondPowers (first : ℕ) : Finset ℕ :=
  (nextPowers (ratio first) (first + 1) 5).filter fun x =>
    x.minFac ^ Nat.log x.minFac x = x ∧ x.minFac ≠ first.minFac

theorem mem_secondPowers_of_balance {first second : ℕ} (hfirst : 2 ≤ first)
    (hsecond : IsPrimePow second) {tail : List ℕ}
    (hlen : (first :: second :: tail).length ≤ 6)
    (horder : (first :: second :: tail).Pairwise (· < ·))
    (hfresh : first.minFac ≠ second.minFac)
    (hbalance : (((first :: second :: tail).map ratio).prod) = 2) :
    second ∈ secondPowers first := by
  have hpos : 0 < ratio first := by unfold ratio; positivity
  have hlt : ratio first < 2 := by
    have h := ratio_le_of_le (x := 2) (by decide) hfirst
    exact h.trans_lt (by norm_num [ratio])
  have hj := (List.pairwise_cons.mp horder).1 second (by simp)
  have ht := (List.pairwise_cons.mp (List.pairwise_cons.mp horder).2).1
  refine Finset.mem_filter.mpr ⟨?_, primePower_log_test hsecond, hfresh.symm⟩
  apply mem_nextPowers_of_balance hpos.le hlt (by omega) (by omega : first + 1 ≤ second)
    (xs := second :: tail)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · exact (ht y hy).le
  · simp only [List.length_cons] at hlen ⊢
    omega
  · exact hbalance

theorem secondPowers_two : secondPowers 2 = {3, 5, 7, 9, 11, 13} := by decide +kernel

theorem secondPowers_three : secondPowers 3 = {4, 5, 7, 8, 11} := by decide +kernel

/-- Each distinct odd prime uses at least one unit of the two-adic balance. -/
theorem odd_support_card_le {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  let oddPrimes := n.primeFactors.erase 2
  have hd : 2 ^ oddPrimes.card ∣ ∏ p ∈ oddPrimes, (p ^ n.factorization p + 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hodd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hmem.2).odd_of_ne_two hmem.1).pow
    exact even_iff_two_dvd.mp (by simpa using hodd.add_odd odd_one)
  have hd' := hd.trans (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset 2 n.primeFactors))
  rw [hbalance] at hd'
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hd'
  simpa [oddPrimes, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn,
    Nat.prime_two.factorization_self, Nat.add_comm] using hv

set_option maxHeartbeats 0 in
theorem three_slot_even_search :
    (search 3 1 2 []).filter (fun xs => xs.any fun x => x % 2 == 0) =
      [[2,3], [2,5,9], [3,4,5]] := by decide +kernel

theorem eq_six_or_ninety_of_valuation_one {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 1)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n = 6 ∨ n = 90 := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  have hcard := odd_support_card_le hn hbalance
  rw [Finset.card_erase_of_mem h2, hval] at hcard
  have hmem := sortedPowers_mem_search hn (slots := 3) (by omega) hbalance
  have hpow : 2 ∈ sortedPowers n := by
    unfold sortedPowers
    apply (Finset.mem_sort (· ≤ ·)).mpr
    exact Finset.mem_image.mpr ⟨2, h2, by simp [hval]⟩
  have hall : sortedPowers n ∈
      (search 3 1 2 []).filter (fun xs => xs.any fun x => x % 2 == 0) := by
    exact List.mem_filter.mpr ⟨hmem, List.any_eq_true.mpr ⟨2, hpow, by decide⟩⟩
  rw [three_slot_even_search] at hall
  have hprod := sortedPowers_prod hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hall
  rcases hall with h | h | h
  · left
    simpa [h] using hprod.symm
  · right
    simpa [h] using hprod.symm
  · have hn60 : n = 60 := by simpa [h] using hprod.symm
    subst n
    have hh := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (60 : ℕ) ≠ 0)).mp
      (show (2 : ℕ)^2 ∣ 60 by decide)
    omega

set_option maxHeartbeats 0 in
theorem four_slot_even_search :
    (search 4 1 2 []).filter (fun xs => xs.any fun x => x % 2 == 0) =
      [[2,3], [2,5,9], [3,4,5]] := by decide +kernel

theorem eq_sixty_of_valuation_two {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 2)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n = 60 := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  have hcard := odd_support_card_le hn hbalance
  rw [Finset.card_erase_of_mem h2, hval] at hcard
  have hmem := sortedPowers_mem_search hn (slots := 4) (by omega) hbalance
  have hpow : 4 ∈ sortedPowers n := by
    unfold sortedPowers
    apply (Finset.mem_sort (· ≤ ·)).mpr
    exact Finset.mem_image.mpr ⟨2, h2, by norm_num [hval]⟩
  have hall : sortedPowers n ∈
      (search 4 1 2 []).filter (fun xs => xs.any fun x => x % 2 == 0) := by
    exact List.mem_filter.mpr ⟨hmem, List.any_eq_true.mpr ⟨4, hpow, by decide⟩⟩
  rw [four_slot_even_search] at hall
  have hprod := sortedPowers_prod hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hall
  rcases hall with h | h | h
  · rw [h] at hpow
    contradiction
  · rw [h] at hpow
    contradiction
  · simpa [h] using hprod.symm

set_option maxHeartbeats 0 in
theorem five_slot_even_search :
    (search 5 1 2 []).filter (fun xs => xs.any fun x => x % 2 == 0) =
      [[2,3], [2,5,9], [3,4,5], [3,5,7,13,64]] := by decide +kernel

theorem not_valuation_three {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 2 ≠ 3 := by
  intro hval
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  have hcard := odd_support_card_le hn hbalance
  rw [Finset.card_erase_of_mem h2, hval] at hcard
  have hmem := sortedPowers_mem_search hn (slots := 5) (by omega) hbalance
  have hpow : 8 ∈ sortedPowers n := by
    unfold sortedPowers
    apply (Finset.mem_sort (· ≤ ·)).mpr
    exact Finset.mem_image.mpr ⟨2, h2, by norm_num [hval]⟩
  have hall : sortedPowers n ∈
      (search 5 1 2 []).filter (fun xs => xs.any fun x => x % 2 == 0) := by
    exact List.mem_filter.mpr ⟨hmem, List.any_eq_true.mpr ⟨8, hpow, by decide⟩⟩
  rw [five_slot_even_search] at hall
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hall
  rcases hall with h | h | h | h <;> (rw [h] at hpow; contradiction)

/-- Preselect the exact power of two and search only for odd prime powers. -/
theorem oddPowers_mem_search {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∈ n.primeFactors)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    ((n.primeFactors.erase 2).image fun p => p ^ n.factorization p).sort ∈
      search (n.factorization 2 + 1) (ratio (2 ^ n.factorization 2)) 3 [2] := by
  apply sortedPowerSubset_mem_search hn (Finset.erase_subset _ _) (by decide)
  · intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  · intro p hp
    simpa using (Finset.mem_erase.mp hp).1
  · unfold ratio
    positivity
  · exact odd_support_card_le hn hbalance
  · rw [Finset.mul_prod_erase _ (fun p => ratio (p ^ n.factorization p)) h2]
    exact ratio_balance_of_factorization hn hbalance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_four_odd_search : search 5 (ratio 16) 3 [2] = [] := by decide +kernel

theorem not_valuation_four {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 2 ≠ 4 := by
  intro hval
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  have hmem := oddPowers_mem_search hn h2 hbalance
  rw [hval, show (2 : ℕ) ^ 4 = 16 by decide, show 4 + 1 = 5 by decide,
    valuation_four_odd_search] at hmem
  exact List.not_mem_nil hmem

/-- If one odd factor contributes four, it consumes two valuation units. -/
theorem odd_support_card_le_of_four_dvd {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors.erase 2) (hfour : 4 ∣ p ^ n.factorization p + 1)
    (hbalance : (∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1)) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 := by
  let oddPrimes := n.primeFactors.erase 2
  let other := oddPrimes.erase p
  have hd : 2 ^ other.card ∣ ∏ q ∈ other, (q ^ n.factorization q + 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have hmem := Finset.mem_erase.mp (Finset.mem_erase.mp hq).2
    have hodd : Odd (q ^ n.factorization q) :=
      ((Nat.prime_of_mem_primeFactors hmem.2).odd_of_ne_two hmem.1).pow
    exact even_iff_two_dvd.mp (by simpa using hodd.add_odd odd_one)
  have hd' := mul_dvd_mul hfour hd
  change 2 ^ 2 * 2 ^ other.card ∣
    (p ^ n.factorization p + 1) * (∏ q ∈ oddPrimes.erase p, (q ^ n.factorization q + 1)) at hd'
  rw [← pow_add, Finset.mul_prod_erase _ (fun q => q ^ n.factorization q + 1) hp] at hd'
  have hfull := hd'.trans (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset 2 n.primeFactors))
  rw [hbalance] at hfull
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hfull
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hv
  change 2 + (oddPrimes.erase p).card ≤ _ at hv
  rw [Finset.card_erase_of_mem hp] at hv
  have hpos : 0 < oddPrimes.card := Finset.card_pos.mpr ⟨p, hp⟩
  change 2 + (oddPrimes.card - 1) ≤ 1 + n.factorization 2 at hv
  change oddPrimes.card ≤ n.factorization 2
  omega

section ValuationFiveCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem valuation_five_after_three :
    search 4 (ratio 32 * ratio 3) 4 [3,2] = [] := by decide +kernel
theorem valuation_five_after_five :
    search 5 (ratio 32 * ratio 5) 6 [5,2] = [] := by decide +kernel
theorem valuation_five_after_seven :
    search 5 (ratio 32 * ratio 7) 8 [7,2] = [] := by decide +kernel

end ValuationFiveCertificates

private theorem valuation_five_three_impossible {n : ℕ} (hn : n ≠ 0)
    (h2 : 2 ∈ n.primeFactors) (h3 : 3 ∈ n.primeFactors.erase 2)
    (hval : n.factorization 2 = 5) (hval3 : n.factorization 3 = 1)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    False := by
  let primes := (n.primeFactors.erase 2).erase 3
  have hcard := odd_support_card_le_of_four_dvd hn h3
    (by norm_num [hval3]) hbalance
  have hslots : primes.card ≤ 4 := by
    dsimp [primes]
    rw [Finset.card_erase_of_mem h3]
    omega
  have hmin : ∀ p ∈ primes, 4 ≤ p := by
    intro p hp
    have ⟨hne3, hp'⟩ := Finset.mem_erase.mp hp
    have ⟨hne2, hmem⟩ := Finset.mem_erase.mp hp'
    have := (Nat.prime_of_mem_primeFactors hmem).two_le
    omega
  have hused : ∀ p ∈ primes, p ∉ ([3,2] : List ℕ) := by
    intro p hp
    have ⟨hne3, hp'⟩ := Finset.mem_erase.mp hp
    have ⟨hne2, _⟩ := Finset.mem_erase.mp hp'
    simp [hne2, hne3]
  have hseed : (ratio 32 * ratio 3) * ∏ p ∈ primes, ratio (p ^ n.factorization p) = 2 := by
    have he := ratio_balance_of_factorization hn hbalance
    rw [← Finset.mul_prod_erase _ (fun p => ratio (p ^ n.factorization p)) h2,
      ← Finset.mul_prod_erase _ (fun p => ratio (p ^ n.factorization p)) h3] at he
    simpa [primes, hval, hval3, mul_assoc] using he
  have hmem := sortedPowerSubset_mem_search hn
    ((Finset.erase_subset 3 _).trans (Finset.erase_subset 2 _))
    (by decide : 2 ≤ 4) hmin hused (by norm_num [ratio]) hslots hseed
  rw [valuation_five_after_three] at hmem
  exact List.not_mem_nil hmem

theorem not_valuation_five {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 2 ≠ 5 := by
  intro hval
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  let xs := ((n.primeFactors.erase 2).image fun p => p ^ n.factorization p).sort
  have hmem : xs ∈ search 6 (ratio 32) 3 [2] := by
    simpa [xs, hval] using oddPowers_mem_search hn h2 hbalance
  rw [show 6 = 5 + 1 by rfl, search] at hmem
  simp only [if_neg (show ratio 32 ≠ 2 by norm_num [ratio]),
    if_neg (show ¬ 2 < ratio 32 by norm_num [ratio]), if_neg (by decide : (5 : ℕ) ≠ 0),
    List.mem_flatMap] at hmem
  obtain ⟨x, _, hchoice⟩ := hmem
  split_ifs at hchoice with htest
  · obtain ⟨hmin, hratio, hpower, hused⟩ := htest
    have hsmall : x < 9 := by
      by_contra! hge
      have hh := ratio_le_of_le (x := 9) (by decide) hge
      have hp := pow_le_pow_left₀ (show 0 ≤ ratio x by unfold ratio; positivity) hh 6
      have hbad := hratio.trans (mul_le_mul_of_nonneg_left hp (by unfold ratio; positivity))
      norm_num [ratio] at hbad
    interval_cases x
    · obtain ⟨tail, _, he⟩ := List.mem_map.mp hchoice
      have hthree : 3 ∈ xs := by rw [← he]; simp
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hthree)
      have hp3 : p = 3 := by
        simpa [exactPowerBase hn (Finset.mem_erase.mp hp).2, Nat.prime_three.minFac_eq] using congrArg Nat.minFac heq
      subst p
      have hval3 : n.factorization 3 = 1 := Nat.pow_right_injective (by decide : 2 ≤ 3) (by simpa using heq)
      exact valuation_five_three_impossible hn h2 hp hval hval3 hbalance
    · exact hused (by decide)
    · simp [(show Nat.Prime 5 by norm_num).minFac_eq, valuation_five_after_five] at hchoice
    · exact (by decide : ¬ (6 : ℕ).minFac ^ Nat.log (6 : ℕ).minFac 6 = 6) hpower
    · simp [(show Nat.Prime 7 by norm_num).minFac_eq, valuation_five_after_seven] at hchoice
    · exact hused (by decide)
  · simp at hchoice

/-- The factor from the exact power of two must divide the odd part. -/
theorem two_power_succ_dvd_odd_part {n : ℕ} (hn : n ≠ 0)
    (hval : 0 < n.factorization 2)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  let a := n.factorization 2
  let m := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hval.ne'
  have hn_eq : n = 2 ^ a * m := by
    rw [Nat.prod_primeFactors_pow_factorization hn,
      ← Finset.mul_prod_erase _ (fun p => p ^ n.factorization p) h2]
  have hd : 2 ^ a + 1 ∣ 2 * n := by
    rw [← hbalance, ← Finset.mul_prod_erase _ (fun p => p ^ n.factorization p + 1) h2]
    exact dvd_mul_right _ _
  have hcop : Nat.Coprime (2 ^ a + 1) 2 := by
    apply Nat.Coprime.symm
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.even_iff]
    have he : 2 ^ a % 2 = 0 :=
      Nat.even_iff.mp ((show Even (2 : ℕ) by decide).pow_of_ne_zero hval.ne')
    omega
  have hm : 2 ^ a + 1 ∣ m := by
    apply (hcop.mul_right (hcop.pow_right a)).dvd_of_dvd_mul_right
    simpa [hn_eq, mul_assoc, mul_comm, mul_left_comm] using hd
  change 2 ^ a + 1 ∣ n / 2 ^ a
  rw [hn_eq, Nat.mul_div_cancel_left _ (by positivity)]
  exact hm

/-- At valuation six the odd part must contain both prime factors of 65. -/
theorem valuation_six_forced_primes {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 6)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    5 ∈ n.primeFactors.erase 2 ∧ 13 ∈ n.primeFactors.erase 2 := by
  have hd := two_power_succ_dvd_odd_part hn (by omega) hbalance
  rw [hval, show (2 : ℕ)^6 + 1 = 65 by decide] at hd
  have he : 65 ∣ n := hd.trans (Nat.div_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)))
  exact ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, (by decide : 5 ∣ 65).trans he, hn⟩⟩,
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, (by decide : 13 ∣ 65).trans he, hn⟩⟩⟩

private def spacedProduct (minimum : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => ratio minimum * spacedProduct (minimum + 4) k

private theorem spacedProduct_nonneg (minimum k : ℕ) : 0 ≤ spacedProduct minimum k := by
  induction k generalizing minimum with
  | zero => simp [spacedProduct]
  | succ k ih => exact mul_nonneg (by unfold ratio; positivity) (ih _)

private theorem modFour_product_le (xs : List ℕ) {minimum : ℕ} (hm : 0 < minimum)
    (hm4 : minimum % 4 = 1) (hmin : ∀ x ∈ xs, minimum ≤ x)
    (hmod : ∀ x ∈ xs, x % 4 = 1) (hs : xs.Pairwise (· < ·)) :
    (xs.map ratio).prod ≤ spacedProduct minimum xs.length := by
  induction xs generalizing minimum with
  | nil => simp [spacedProduct]
  | cons x xs ih =>
      have hx := hmin x (by simp)
      have hx4 := hmod x (by simp)
      have htmin : ∀ y ∈ xs, minimum + 4 ≤ y := by
        intro y hy
        have hxy := (List.pairwise_cons.mp hs).1 y hy
        have hy4 := hmod y (by simp [hy])
        omega
      have htail := ih (minimum := minimum + 4) (by omega) (by omega) htmin
        (fun y hy => hmod y (by simp [hy])) (List.pairwise_cons.mp hs).2
      have hfirst := ratio_le_of_le hm hx
      simp only [List.map_cons, List.prod_cons, List.length_cons, spacedProduct]
      exact (mul_le_mul_of_nonneg_left htail (by unfold ratio; positivity)).trans
        (mul_le_mul_of_nonneg_right hfirst (spacedProduct_nonneg _ _))

/-- At valuations six through twelve, some odd prime power consumes two valuation units. -/
theorem odd_support_card_le_of_valuation_six_to_twelve {n : ℕ} (hn : n ≠ 0)
    (hlow : 6 ≤ n.factorization 2) (hhigh : n.factorization 2 ≤ 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 := by
  let primes := n.primeFactors.erase 2
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  let xs := powers.sort
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  by_cases hex : ∃ p ∈ primes, 4 ∣ power p + 1
  · obtain ⟨p, hp, hd⟩ := hex
    exact odd_support_card_le_of_four_dvd hn hp hd hbalance
  push Not at hex
  have hmod : ∀ x ∈ xs, x % 4 = 1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
    have hmem := Finset.mem_erase.mp hp
    have hodd : Odd (power p) :=
      ((Nat.prime_of_mem_primeFactors hmem.2).odd_of_ne_two hmem.1).pow
    have hm := Nat.odd_iff.mp hodd
    have hnot := hex p hp
    omega
  have hmin : ∀ x ∈ xs, 5 ≤ x := by
    intro x hx
    have hm := hmod x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
    have hmem := Finset.mem_erase.mp hp
    have hp2 := (Nat.prime_of_mem_primeFactors hmem.2).two_le
    have he := (Nat.prime_of_mem_primeFactors hmem.2).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hmem.2)
    have hle : p ≤ power p := Nat.le_self_pow he.ne' p
    omega
  have hinj : Set.InjOn power primes :=
    (exactPowerInjective hn).mono (Finset.erase_subset _ _)
  have hlenOf (k : ℕ) (hk : n.factorization 2 + 1 ≤ k) : xs.length ≤ k := by
    simpa [xs, powers, primes, Finset.length_sort, Finset.card_image_of_injOn hinj]
      using (odd_support_card_le hn hbalance).trans hk
  have hub := modFour_product_le xs (minimum := 5) (by decide) (by decide) hmin hmod
    powers.sortedLT_sort.pairwise
  have hr := ratio_balance_of_factorization hn hbalance
  rw [← Finset.mul_prod_erase _ (fun p => ratio (p ^ n.factorization p)) h2] at hr
  have hxbal : ratio (2 ^ n.factorization 2) * (xs.map ratio).prod = 2 := by
    change ratio (2 ^ n.factorization 2) * (powers.sort.map ratio).prod = 2
    rw [← List.prod_toFinset ratio (Finset.sort_nodup powers _), Finset.sort_toFinset,
      Finset.prod_image hinj]
    exact hr
  have hprod : 0 ≤ (xs.map ratio).prod := by
    apply List.prod_nonneg
    simp only [List.mem_map]
    rintro _ ⟨x, _, rfl⟩
    unfold ratio
    positivity
  have cutoff (cap : ℕ) (hc : 0 < cap) (hle : cap ≤ 2 ^ n.factorization 2)
      (hstrict : ratio cap * spacedProduct 5 xs.length < 2) : False := by
    have hmul := ratio_le_of_le hc hle
    have hge := mul_le_mul_of_nonneg_right hmul hprod
    rw [hxbal] at hge
    exact (not_lt_of_ge (hge.trans (mul_le_mul_of_nonneg_left hub (by unfold ratio; positivity))))
      hstrict
  exfalso
  by_cases hv : n.factorization 2 = 12
  · apply cutoff 4096 (by decide)
    · norm_num [hv]
    · have hlen := hlenOf 13 (by omega)
      generalize xs.length = k at hlen ⊢
      interval_cases k <;> norm_num [spacedProduct, ratio]
  · apply cutoff 64 (by decide) (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hlow)
    have hlen := hlenOf 12 (by omega)
    generalize xs.length = k at hlen ⊢
    interval_cases k <;> norm_num [spacedProduct, ratio]

theorem valuation_six_odd_card_le {n : ℕ} (hn : n ≠ 0) (hval : n.factorization 2 = 6)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ 6 := by
  simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
    (by omega) (by omega) hbalance

theorem valuation_seven_odd_card_le {n : ℕ} (hn : n ≠ 0) (hval : n.factorization 2 = 7)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ 7 := by
  simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
    (by omega) (by omega) hbalance

theorem valuation_eight_odd_card_le {n : ℕ} (hn : n ≠ 0) (hval : n.factorization 2 = 8)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ 8 := by
  simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
    (by omega) (by omega) hbalance

theorem valuation_nine_odd_card_le {n : ℕ} (hn : n ≠ 0) (hval : n.factorization 2 = 9)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ 9 := by
  simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
    (by omega) (by omega) hbalance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_six_odd_search : search 6 (ratio 64) 3 [2] = [[3,5,7,13]] := by
  decide +kernel

theorem eq_87360_of_valuation_six {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 6)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n = 87360 := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  let primes := n.primeFactors.erase 2
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  have hinj : Set.InjOn power primes :=
    (exactPowerInjective hn).mono (Finset.erase_subset _ _)
  have heq : ratio 64 * ∏ p ∈ primes, ratio (power p) = 2 := by
    have hr := ratio_balance_of_factorization hn hbalance
    rw [← Finset.mul_prod_erase _ (fun p => ratio (p ^ n.factorization p)) h2] at hr
    simpa [power, primes, hval] using hr
  have hmem : powers.sort ∈ search 6 (ratio 64) 3 [2] := by
    apply sortedPowerSubset_mem_search hn (Finset.erase_subset _ _) (by decide)
    · intro p hp
      obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have he := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)
      have hle : p ≤ power p := Nat.le_self_pow he.ne' p
      omega
    · intro p hp
      simpa using (Finset.mem_erase.mp hp).1
    · norm_num [ratio]
    · exact valuation_six_odd_card_le hn hval hbalance
    · exact heq
  rw [valuation_six_odd_search] at hmem
  have hlist : powers.sort = [3,5,7,13] := by simpa using hmem
  have hproduct : powers.sort.prod = ∏ p ∈ primes, power p := by
    calc
      powers.sort.prod = ∏ x ∈ powers.sort.toFinset, x := by
        simpa using (List.prod_toFinset id (Finset.sort_nodup powers (· ≤ ·))).symm
      _ = ∏ p ∈ primes, power p := by
        rw [Finset.sort_toFinset, Finset.prod_image hinj]
  have hn_eq := Nat.prod_primeFactors_pow_factorization hn
  rw [← Finset.mul_prod_erase _ (fun p => p ^ n.factorization p) h2, hval] at hn_eq
  change n = 2 ^ 6 * ∏ p ∈ primes, power p at hn_eq
  rw [← hproduct, hlist] at hn_eq
  norm_num at hn_eq
  exact hn_eq

theorem valuation_seven_forced_primes {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 7)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    3 ∈ n.primeFactors.erase 2 ∧ 43 ∈ n.primeFactors.erase 2 := by
  have hd := two_power_succ_dvd_odd_part hn (by omega) hbalance
  rw [hval, show (2 : ℕ)^7 + 1 = 129 by decide] at hd
  have he : 129 ∣ n := hd.trans (Nat.div_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)))
  exact ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, (by decide : 3 ∣ 129).trans he, hn⟩⟩,
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, (by decide : 43 ∣ 129).trans he, hn⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valuation_seven_seeded_search :
    search 4 (ratio 128 * ratio 3 * ratio 43) 5 [43,3,2] = [] := by decide +kernel

/-- At valuation seven, at least one of the forced odd primes must repeat. -/
theorem valuation_seven_one_repeats {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 7)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    2 ≤ n.factorization 3 ∨ 2 ≤ n.factorization 43 := by
  obtain ⟨h3, h43⟩ := valuation_seven_forced_primes hn hval hbalance
  have h3p := (Finset.mem_erase.mp h3).2
  have h43p := (Finset.mem_erase.mp h43).2
  have h3pos := Nat.prime_three.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors h3p)
  have h43pos := (show Nat.Prime 43 by norm_num).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors h43p)
  by_contra! h
  have h3v : n.factorization 3 = 1 := by omega
  have h43v : n.factorization 43 = 1 := by omega
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  have h43' : 43 ∈ (n.primeFactors.erase 2).erase 3 := Finset.mem_erase.mpr ⟨by decide, h43⟩
  let primes := ((n.primeFactors.erase 2).erase 3).erase 43
  have hsub : primes ⊆ n.primeFactors :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hd : 2 ^ primes.card ∣ ∏ p ∈ primes, (p ^ n.factorization p + 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hmem := Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hodd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hmem.2).odd_of_ne_two hmem.1).pow
    exact even_iff_two_dvd.mp (by simpa using hodd.add_odd odd_one)
  have hd3 : (2 : ℕ)^2 ∣ 3 ^ n.factorization 3 + 1 := by norm_num [h3v]
  have hd43 : (2 : ℕ)^2 ∣ 43 ^ n.factorization 43 + 1 := by norm_num [h43v]
  have hd' := mul_dvd_mul hd3 (mul_dvd_mul hd43 hd)
  rw [← pow_add, ← pow_add] at hd'
  change 2 ^ (2 + (2 + primes.card)) ∣ (3 ^ n.factorization 3 + 1) *
    ((43 ^ n.factorization 43 + 1) * (∏ p ∈ ((n.primeFactors.erase 2).erase 3).erase 43,
      (p ^ n.factorization p + 1))) at hd'
  let summand := fun p : ℕ => p ^ n.factorization p + 1
  rw [Finset.mul_prod_erase _ summand h43', Finset.mul_prod_erase _ summand h3] at hd'
  have hfull := hd'.trans (Finset.prod_dvd_prod_of_subset _ _ summand (Finset.erase_subset _ _))
  rw [hbalance] at hfull
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2*n ≠ 0)).mp hfull
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn, Finsupp.add_apply,
    Nat.prime_two.factorization_self, hval] at hv
  have hslots : primes.card ≤ 4 := by omega
  have hmin : ∀ p ∈ primes, 5 ≤ p := by
    intro p hp
    have hs := Finset.mem_erase.mp hp
    have ht := Finset.mem_erase.mp hs.2
    have hu := Finset.mem_erase.mp ht.2
    have hprime := Nat.prime_of_mem_primeFactors hu.2
    have := hprime.two_le
    by_contra! hb
    have he : p = 4 := by omega
    subst p
    norm_num at hprime
  have hused : ∀ p ∈ primes, p ∉ ([43,3,2] : List ℕ) := by
    intro p hp
    have hs := Finset.mem_erase.mp hp
    have ht := Finset.mem_erase.mp hs.2
    have hu := Finset.mem_erase.mp ht.2
    simp [hs.1, ht.1, hu.1]
  have hseed : (ratio 128 * ratio 3 * ratio 43) *
      ∏ p ∈ primes, ratio (p ^ n.factorization p) = 2 := by
    have he := ratio_balance_of_factorization hn hbalance
    let f := fun p : ℕ => ratio (p ^ n.factorization p)
    rw [← Finset.mul_prod_erase _ f h2, ← Finset.mul_prod_erase _ f h3,
        ← Finset.mul_prod_erase _ f h43'] at he
    simpa [f, primes, hval, h3v, h43v, mul_assoc] using he
  have hmem := sortedPowerSubset_mem_search hn hsub (by decide : 2 ≤ 5)
    hmin hused (by norm_num [ratio]) hslots hseed
  rw [valuation_seven_seeded_search] at hmem
  exact List.not_mem_nil hmem

section ValuationSevenBranches
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem valuation_seven_after_five :
    search 6 (ratio 128 * ratio 5) 6 [5,2] = [] := by decide +kernel
private theorem valuation_seven_after_seven :
    search 6 (ratio 128 * ratio 7) 8 [7,2] = [] := by decide +kernel
private theorem valuation_seven_after_nine :
    search 6 (ratio 128 * ratio 9) 10 [3,2] = [] := by decide +kernel
end ValuationSevenBranches

/-- At valuation seven the exact power of 3 is 3. -/
theorem valuation_seven_three_exponent_one {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 7)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 3 = 1 := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  let primes := n.primeFactors.erase 2
  let xs := (primes.image fun p => p ^ n.factorization p).sort
  have hseed : ratio 128 * ∏ p ∈ primes, ratio (p ^ n.factorization p) = 2 := by
    have hr := ratio_balance_of_factorization hn hbalance
    rw [← Finset.mul_prod_erase _ (fun p => ratio (p ^ n.factorization p)) h2] at hr
    simpa [primes, hval] using hr
  have hmem : xs ∈ search 7 (ratio 128) 3 [2] := by
    apply sortedPowerSubset_mem_search hn (Finset.erase_subset _ _) (by decide)
    · intro p hp
      obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    · intro p hp
      simpa using (Finset.mem_erase.mp hp).1
    · norm_num [ratio]
    · exact valuation_seven_odd_card_le hn hval hbalance
    · exact hseed
  rw [show 7 = 6 + 1 by rfl, search] at hmem
  simp only [if_neg (show ratio 128 ≠ 2 by norm_num [ratio]),
    if_neg (show ¬ 2 < ratio 128 by norm_num [ratio]), if_neg (by decide : (6 : ℕ) ≠ 0),
    List.mem_flatMap] at hmem
  obtain ⟨x, _, hchoice⟩ := hmem
  split_ifs at hchoice with htest
  · obtain ⟨hmin, hratio, hpower, hused⟩ := htest
    have hsmall : x < 11 := by
      by_contra! hge
      have hh := ratio_le_of_le (x := 11) (by decide) hge
      have hp := pow_le_pow_left₀ (show 0 ≤ ratio x by unfold ratio; positivity) hh 7
      have hbad := hratio.trans (mul_le_mul_of_nonneg_left hp (by unfold ratio; positivity))
      norm_num [ratio] at hbad
    interval_cases x
    · obtain ⟨tail, _, he⟩ := List.mem_map.mp hchoice
      have hthree : 3 ∈ xs := by rw [← he]; simp
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hthree)
      have hp3 : p = 3 := by
        simpa [exactPowerBase hn (Finset.mem_erase.mp hp).2, Nat.prime_three.minFac_eq]
          using congrArg Nat.minFac heq
      subst p
      exact Nat.pow_right_injective (by decide : 2 ≤ 3) (by simpa using heq)
    · exact False.elim (hused (by decide))
    · simp [(show Nat.Prime 5 by norm_num).minFac_eq, valuation_seven_after_five] at hchoice
    · exact False.elim ((by decide : ¬ (6 : ℕ).minFac ^ Nat.log (6 : ℕ).minFac 6 = 6) hpower)
    · simp [(show Nat.Prime 7 by norm_num).minFac_eq, valuation_seven_after_seven] at hchoice
    · exact False.elim (hused (by decide))
    · have h9 : (9 : ℕ).minFac = 3 := by simpa using minFac_prime_power Nat.prime_three (by decide : 2 ≠ 0)
      simp [h9, valuation_seven_after_nine] at hchoice
    · exact False.elim (hused (by decide))
  · simp at hchoice

theorem valuation_seven_fortythree_repeats {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 7)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    2 ≤ n.factorization 43 := by
  have h3 := valuation_seven_three_exponent_one hn hval hbalance
  exact (valuation_seven_one_repeats hn hval hbalance).resolve_left (by omega)

/-- A mandatory large prime power tightens the upper bound for a completion. -/
theorem reserved_cutoff_test {prefixRatio : ℚ} (hprefix : 0 ≤ prefixRatio)
    {xs : List ℕ} {minimum reserved lower slots : ℕ} (hmin : 0 < minimum)
    (hxs : ∀ x ∈ xs, minimum ≤ x) (hreserved : reserved ∈ xs)
    (hlower : lower ≤ reserved) (hslots : xs.length ≤ slots)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2) :
    2 ≤ prefixRatio * (ratio (max minimum lower) * ratio minimum ^ (slots - 1)) := by
  have hp := List.perm_cons_erase hreserved
  have hprod := (hp.map ratio).prod_eq
  simp only [List.map_cons, List.prod_cons] at hprod
  have hrest : ∀ x ∈ xs.erase reserved, minimum ≤ x :=
    fun x hx => hxs x (List.mem_of_mem_erase hx)
  have hlen : (xs.erase reserved).length ≤ slots - 1 := by
    have := List.length_erase_add_one hreserved
    omega
  have hratio : 1 ≤ ratio minimum := by unfold ratio; linarith [show 0 ≤ 1 / (minimum : ℚ) by positivity]
  have hremaining := (product_le_pow hmin _ hrest).trans
    (pow_le_pow_right₀ hratio hlen)
  have hlarge := ratio_le_of_le
    (hmin.trans_le (le_max_left minimum lower))
    (max_le (hxs reserved hreserved) hlower)
  rw [← hbalance, hprod]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hremaining (by unfold ratio; positivity)).trans
      (mul_le_mul_of_nonneg_right hlarge (by unfold ratio; positivity))) hprefix

/-- The ceiling improves when the reserved power alone cannot close the balance. -/
def reservedCeiling (prefixRatio : ℚ) (lower slots : ℕ) : ℕ :=
  let adjusted := prefixRatio * ratio lower
  if adjusted < 2 then
    min (cutoffCeiling prefixRatio (slots + 1)) (cutoffCeiling adjusted slots)
  else cutoffCeiling prefixRatio (slots + 1)

theorem reserved_test_le_ceiling {prefixRatio : ℚ} (hprefix : 0 ≤ prefixRatio)
    (hlt : prefixRatio < 2) {x lower slots : ℕ} (hx : 0 < x) (hlower : 0 < lower)
    (hordinary : 2 ≤ prefixRatio * ratio x ^ (slots + 1))
    (hreserved : 2 ≤ prefixRatio * (ratio (max x lower) * ratio x ^ slots)) :
    x ≤ reservedCeiling prefixRatio lower slots := by
  have hc := cutoff_le_ceiling hprefix hlt hx hordinary
  dsimp only [reservedCeiling]
  split_ifs with h
  · have hh := ratio_le_of_le hlower (le_max_right x lower)
    have hpow : 0 ≤ ratio x ^ slots := by unfold ratio; positivity
    have he := hreserved.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh hpow) hprefix)
    exact le_min hc (cutoff_le_ceiling (by unfold ratio; positivity) h hx
      (by simpa [mul_assoc] using he))
  · exact hc

/-- Truncate the two-adic cost at three for inexpensive kernel pruning. -/
def oddCost (x : ℕ) : ℕ := if x % 8 = 7 then 3 else if x % 4 = 3 then 2 else 1

theorem two_pow_oddCost_dvd {x : ℕ} (hx : Odd x) : 2 ^ oddCost x ∣ x + 1 := by
  have hm := Nat.odd_iff.mp hx
  unfold oddCost
  split_ifs with h8 h4 <;> norm_num <;> omega

private theorem length_le_oddCost (xs : List ℕ) : xs.length ≤ (xs.map oddCost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : 1 ≤ oddCost x := by unfold oddCost; split_ifs <;> decide
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Round the lower bound imposed by the remaining ratio up to a power of the required base. -/
def reservedMinimum (base lower : ℕ) (prefixRatio : ℚ) : ℕ :=
  max lower (base ^ Nat.clog base (Nat.ceil (prefixRatio / (2 - prefixRatio))))

theorem reservedMinimum_le {base lower reserved : ℕ} (hbasePos : 1 < base)
    {prefixRatio : ℚ} (hprefix : 0 ≤ prefixRatio) (hlt : prefixRatio < 2)
    {xs : List ℕ} (hr : reserved ∈ xs) (hpow : IsPrimePow reserved)
    (hbase : reserved.minFac = base) (hlower : lower ≤ reserved)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2) :
    reservedMinimum base lower prefixRatio ≤ reserved := by
  have he := ((List.perm_cons_erase hr).map ratio).prod_eq
  simp only [List.map_cons, List.prod_cons] at he
  have htail : 1 ≤ ((xs.erase reserved).map ratio).prod := by
    apply List.one_le_prod
    simp only [List.mem_map]
    rintro _ ⟨y, _, rfl⟩
    unfold ratio
    linarith [show 0 ≤ 1 / (y : ℚ) by positivity]
  have hprod : prefixRatio * ratio reserved ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left htail
      (show 0 ≤ prefixRatio * ratio reserved by unfold ratio; positivity)
    rw [mul_one, mul_assoc, ← he, hbalance] at hh
    exact hh
  have hpos : (0 : ℚ) < reserved := by exact_mod_cast hpow.two_le.trans_lt' (by decide : 0 < 2)
  have hc : prefixRatio / (2 - prefixRatio) ≤ (reserved : ℚ) := by
    apply (div_le_iff₀ (sub_pos.mpr hlt)).2
    have hm := mul_le_mul_of_nonneg_right hprod hpos.le
    have heq : ratio reserved * reserved = (reserved : ℚ) + 1 := by
      unfold ratio
      field_simp
    rw [mul_assoc, heq] at hm
    nlinarith only [hm]
  have hceil : Nat.ceil (prefixRatio / (2 - prefixRatio)) ≤ reserved := Nat.ceil_le.mpr hc
  have hpower : base ^ reserved.factorization base = reserved := by
    simpa [hbase] using hpow.minFac_pow_factorization_eq
  have hexp : Nat.clog base (Nat.ceil (prefixRatio / (2 - prefixRatio))) ≤
      reserved.factorization base :=
    (Nat.clog_le_iff_le_pow hbasePos).mpr (by rwa [hpower])
  exact max_le hlower ((pow_le_pow_right₀ (by omega : 1 ≤ base) hexp).trans hpower.le)

/-- Search while a power of the designated base still has to appear. -/
def searchReservedWhere (allowed : ℕ → Bool) (base lower : ℕ) : ℕ → ℚ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | slots + 1, prefixRatio, minimum, used, budget =>
      if prefixRatio < 2 then
        if slots = 0 then
          let x := Nat.floor (prefixRatio / (2 - prefixRatio))
          decide (minimum ≤ x ∧ lower ≤ x ∧ prefixRatio * ratio x = 2 ∧
            x.minFac ^ Nat.log x.minFac x = x ∧ x.minFac = base ∧ x.minFac ∉ used ∧
            oddCost x ≤ budget ∧ allowed x = true)
        else
          let bound := reservedMinimum base lower prefixRatio
          let remaining := min slots (budget - 1)
          (List.range' minimum (reservedCeiling prefixRatio bound remaining + 1 - minimum)).any fun x =>
          if allowed x = true ∧ x.minFac ∉ used ∧ x.minFac ^ Nat.log x.minFac x = x ∧
              oddCost x ≤ budget ∧
              2 ≤ prefixRatio * (ratio (max x bound) * ratio x ^ remaining) then
            if x.minFac = base then
              decide (lower ≤ x) &&
                !(search (min slots (budget - oddCost x)) (prefixRatio * ratio x)
                  (x + 1) (x.minFac :: used)).isEmpty
            else
              searchReservedWhere allowed base lower slots (prefixRatio * ratio x) (x + 1) (x.minFac :: used)
                (budget - oddCost x)
          else false
      else false

theorem searchReservedWhere_complete {allowed : ℕ → Bool} {base lower : ℕ} (hbasePos : 1 < base)
    (hlowerPos : 0 < lower) (slots : ℕ)
    {prefixRatio : ℚ} (hprefix : 0 < prefixRatio)
    {minimum : ℕ} (hminimum : 2 ≤ minimum) {used xs : List ℕ}
    (hlen : xs.length ≤ slots) (hmin : ∀ x ∈ xs, minimum ≤ x)
    (hincr : xs.Pairwise (· < ·)) (hpowers : ∀ x ∈ xs, IsPrimePow x)
    (hbases : xs.Pairwise fun x y => x.minFac ≠ y.minFac)
    (hused : ∀ x ∈ xs, x.minFac ∉ used)
    (hallowed : ∀ x ∈ xs, allowed x = true)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2)
    {budget : ℕ} (hbudget : (xs.map oddCost).sum ≤ budget)
    {reserved : ℕ} (hreserved : reserved ∈ xs)
    (hbase : reserved.minFac = base) (hlower : lower ≤ reserved) :
    searchReservedWhere allowed base lower slots prefixRatio minimum used budget = true := by
  induction slots generalizing prefixRatio minimum used xs budget with
  | zero =>
      have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
      simp [hnil] at hreserved
  | succ slots ih =>
      cases xs with
      | nil => simp at hreserved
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
          have hall : ∀ y ∈ x :: xs, x ≤ y := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact le_rfl
            · exact (hlater y hy).le
          let bound := reservedMinimum base lower prefixRatio
          have hbound : bound ≤ reserved :=
            reservedMinimum_le hbasePos hprefix.le hp hreserved (hpowers reserved hreserved)
              hbase hlower hbalance
          have hboundPos : 0 < bound := hlowerPos.trans_le (le_max_left _ _)
          let remaining := min slots (budget - 1)
          have hlenEff : (x :: xs).length ≤ remaining + 1 := by
            have he := (length_le_oddCost (x :: xs)).trans hbudget
            simp only [List.length_cons] at he hlen ⊢
            dsimp [remaining]
            omega
          have htest := reserved_cutoff_test hprefix.le xpos hall hreserved hbound hlenEff hbalance
          have hcap := reserved_test_le_ceiling hprefix.le hp xpos hboundPos
            (cutoff_test hprefix.le xpos hall hlenEff hbalance) (by simpa using htest)
          have hchoice := primePower_log_test (hpowers x (by simp))
          have hfresh := hused x (by simp)
          have hprefix' : 0 < prefixRatio * ratio x := mul_pos hprefix (by linarith)
          have hlen' : xs.length ≤ slots := by simp at hlen; omega
          have hmin' : ∀ y ∈ xs, x + 1 ≤ y := fun y hy => by have := hlater y hy; omega
          have hpow' : ∀ y ∈ xs, IsPrimePow y := fun y hy => hpowers y (by simp [hy])
          have hused' : ∀ y ∈ xs, y.minFac ∉ x.minFac :: used := fun y hy => by
            have hne := (List.pairwise_cons.mp hbases).1 y hy
            simpa [List.mem_cons, Ne.symm hne] using hused y (by simp [hy])
          simp only [List.map_cons, List.sum_cons] at hbudget
          have hcost : oddCost x ≤ budget := by omega
          have hrestBudget : (xs.map oddCost).sum ≤ budget - oddCost x := by omega
          by_cases hzero : slots = 0
          · have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
            subst xs
            have heq : prefixRatio * ratio x = 2 := by simpa using hbalance
            have hfloor : Nat.floor (prefixRatio / (2 - prefixRatio)) = x := by
              rw [← final_power_eq hp xpos heq, Nat.floor_natCast]
            have hxres : reserved = x := by simpa using hreserved
            subst reserved
            subst base
            simp [searchReservedWhere, hp, hzero, hfloor, hx, hlower, heq, hchoice, hfresh, hcost, hallowed x (by simp)]
          · simp only [searchReservedWhere, if_pos hp, if_neg hzero, List.any_eq_true]
            dsimp [remaining, bound] at hcap
            refine ⟨x, List.mem_range'_1.mpr ⟨hx, by omega⟩, ?_⟩
            have htest' : allowed x = true ∧ x.minFac ∉ used ∧ x.minFac ^ Nat.log x.minFac x = x ∧
                oddCost x ≤ budget ∧
                2 ≤ prefixRatio * (ratio (max x bound) * ratio x ^ remaining) :=
              ⟨hallowed x (by simp), hfresh, hchoice, hcost, by simpa using htest⟩
            rw [if_pos htest']
            rcases List.mem_cons.mp hreserved with he | hmem
            · subst reserved
              rw [if_pos hbase]
              have hlenBudget : xs.length ≤ min slots (budget - oddCost x) :=
                le_min hlen' ((length_le_oddCost xs).trans hrestBudget)
              have hrec := search_complete _ hprefix' (by omega) hlenBudget hmin'
                (List.pairwise_cons.mp hincr).2 hpow' (List.pairwise_cons.mp hbases).2 hused' hbalance'
              have hnempty : (search (min slots (budget - oddCost x))
                  (prefixRatio * ratio x) (x + 1) (x.minFac :: used)).isEmpty = false := by
                simpa [List.isEmpty_iff] using List.ne_nil_of_mem hrec
              simp [hlower, hnempty]
            · have hne : x.minFac ≠ base := hbase ▸ (List.pairwise_cons.mp hbases).1 reserved hmem
              rw [if_neg hne]
              exact ih hprefix' (by omega) hlen' hmin' (List.pairwise_cons.mp hincr).2
                hpow' (List.pairwise_cons.mp hbases).2 hused'
                (fun y hy => hallowed y (by simp [hy])) hbalance' hrestBudget hmem

def searchReserved := searchReservedWhere (fun _ => true)

theorem searchReserved_complete {base lower : ℕ} (hbasePos : 1 < base)
    (hlowerPos : 0 < lower) (slots : ℕ)
    {prefixRatio : ℚ} (hprefix : 0 < prefixRatio)
    {minimum : ℕ} (hminimum : 2 ≤ minimum) {used xs : List ℕ}
    (hlen : xs.length ≤ slots) (hmin : ∀ x ∈ xs, minimum ≤ x)
    (hincr : xs.Pairwise (· < ·)) (hpowers : ∀ x ∈ xs, IsPrimePow x)
    (hbases : xs.Pairwise fun x y => x.minFac ≠ y.minFac)
    (hused : ∀ x ∈ xs, x.minFac ∉ used)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2)
    {budget : ℕ} (hbudget : (xs.map oddCost).sum ≤ budget)
    {reserved : ℕ} (hreserved : reserved ∈ xs)
    (hbase : reserved.minFac = base) (hlower : lower ≤ reserved) :
    searchReserved base lower slots prefixRatio minimum used budget = true := by
  exact searchReservedWhere_complete hbasePos hlowerPos slots hprefix hminimum
    hlen hmin hincr hpowers hbases hused (fun _ _ => rfl) hbalance hbudget hreserved hbase hlower

private theorem remaining_cost_after_three_le {n : ℕ} (hn : n ≠ 0)
    (h3 : 3 ∈ n.primeFactors.erase 2) (h3val : n.factorization 3 = 1)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    (∑ p ∈ (n.primeFactors.erase 2).erase 3, oddCost (p ^ n.factorization p)) ≤ n.factorization 2 - 1 := by
  let primes := (n.primeFactors.erase 2).erase 3
  let power := fun p : ℕ => p ^ n.factorization p
  let summand := fun p : ℕ => power p + 1
  have hdiv : 2 ^ (∑ p ∈ primes, oddCost (power p)) ∣ ∏ p ∈ primes, summand p := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hmem := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
    exact two_pow_oddCost_dvd ((Nat.prime_of_mem_primeFactors hmem.2).odd_of_ne_two hmem.1).pow
  have hfour : (2 : ℕ)^2 ∣ summand 3 := by norm_num [summand, power, h3val]
  have hdiv' := mul_dvd_mul hfour hdiv
  rw [← pow_add] at hdiv'
  change 2 ^ (2 + ∑ p ∈ primes, oddCost (power p)) ∣
    summand 3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, summand p at hdiv'
  rw [Finset.mul_prod_erase _ summand h3] at hdiv'
  have hfull := hdiv'.trans (Finset.prod_dvd_prod_of_subset _ _ summand (Finset.erase_subset _ _))
  change 2 ^ (2 + ∑ p ∈ primes, oddCost (power p)) ∣
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) at hfull
  rw [hbalance] at hfull
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2*n ≠ 0)).mp hfull
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hv
  change (∑ p ∈ primes, oddCost (power p)) ≤ n.factorization 2 - 1
  omega

theorem valuation_seven_remaining_cost_le {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 7)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    (∑ p ∈ (n.primeFactors.erase 2).erase 3, oddCost (p ^ n.factorization p)) ≤ 6 := by
  simpa [hval] using remaining_cost_after_three_le hn
    (valuation_seven_forced_primes hn hval hbalance).1
    (valuation_seven_three_exponent_one hn hval hbalance) hbalance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_seven_reserved_search :
    searchReserved 43 1849 6 (ratio 128 * ratio 3) 5 [3,2] 6 = false := by
  decide +kernel

theorem not_valuation_seven {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 2 ≠ 7 := by
  intro hval
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  obtain ⟨h3, h43⟩ := valuation_seven_forced_primes hn hval hbalance
  have hval3 := valuation_seven_three_exponent_one hn hval hbalance
  have hval43 := valuation_seven_fortythree_repeats hn hval hbalance
  let primes := (n.primeFactors.erase 2).erase 3
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  let xs := powers.sort
  have hsub : primes ⊆ n.primeFactors :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hpowMem {x : ℕ} (hx : x ∈ xs) : ∃ p ∈ primes, power p = x :=
    Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsub
  have hmin : ∀ x ∈ xs, 5 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hpowMem hx
    obtain ⟨hne3, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne2, hmem⟩ := Finset.mem_erase.mp hp'
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hp2 := hprime.two_le
    have hp5 : 5 ≤ p := by
      by_contra! h
      have : p = 4 := by omega
      subst p
      norm_num at hprime
    exact hp5.trans (Nat.le_self_pow
      (hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)).ne' _)
  have hpowers : ∀ x ∈ xs, IsPrimePow x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hpowMem hx
    have hp' := Nat.prime_of_mem_primeFactors (hsub hp)
    exact ⟨p, n.factorization p, hp'.prime,
      hp'.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (hsub hp)), rfl⟩
  have hbases : xs.Pairwise (fun x y => x.minFac ≠ y.minFac) := by
    apply List.pairwise_map.mp
    apply List.Nodup.map_on _ (Finset.sort_nodup powers _)
    intro x hx y hy he
    obtain ⟨p, hp, rfl⟩ := hpowMem hx
    obtain ⟨q, hq, rfl⟩ := hpowMem hy
    change (power p).minFac = (power q).minFac at he
    have hpq : p = q := by
      simpa [power, exactPowerBase hn (hsub hp), exactPowerBase hn (hsub hq)] using he
    exact congrArg power hpq
  have hused : ∀ x ∈ xs, x.minFac ∉ ([3,2] : List ℕ) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hpowMem hx
    obtain ⟨hne3, hp'⟩ := Finset.mem_erase.mp hp
    have hne2 := (Finset.mem_erase.mp hp').1
    simp [power, exactPowerBase hn (hsub hp), hne2, hne3]
  have hslots : xs.length ≤ 6 := by
    have hc := valuation_seven_odd_card_le hn hval hbalance
    have he := Finset.card_erase_of_mem h3
    have hxp : xs.length = primes.card := by
      simp [xs, powers, Finset.length_sort, Finset.card_image_of_injOn hinj]
    rw [hxp]
    change ((n.primeFactors.erase 2).erase 3).card ≤ 6
    omega
  have hseed : (ratio 128 * ratio 3) * (xs.map ratio).prod = 2 := by
    change (ratio 128 * ratio 3) * (powers.sort.map ratio).prod = 2
    rw [← List.prod_toFinset ratio (Finset.sort_nodup powers _),
      Finset.sort_toFinset, Finset.prod_image hinj]
    have he := ratio_balance_of_factorization hn hbalance
    let f := fun p : ℕ => ratio (p ^ n.factorization p)
    rw [← Finset.mul_prod_erase _ f h2, ← Finset.mul_prod_erase _ f h3] at he
    simpa [f, power, primes, hval, hval3, mul_assoc] using he
  have hbudget : (xs.map oddCost).sum ≤ 6 := by
    change (powers.sort.map oddCost).sum ≤ 6
    rw [← List.sum_toFinset oddCost (Finset.sort_nodup powers _),
      Finset.sort_toFinset, Finset.sum_image hinj]
    exact valuation_seven_remaining_cost_le hn hval hbalance
  have h43' : 43 ∈ primes := Finset.mem_erase.mpr ⟨by decide, h43⟩
  have hr : power 43 ∈ xs :=
    (powers.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨43, h43', rfl⟩)
  have hlow : 1849 ≤ power 43 :=
    pow_le_pow_right₀ (by decide : 1 ≤ (43 : ℕ)) hval43
  have hfound := searchReserved_complete (base := 43) (lower := 1849)
    (by decide) (by decide) 6 (by norm_num [ratio]) (by decide : 2 ≤ 5) hslots hmin
    powers.sortedLT_sort.pairwise hpowers hbases hused hseed hbudget hr
    (exactPowerBase hn (hsub h43')) hlow
  rw [valuation_seven_reserved_search] at hfound
  contradiction

/-- Classification under the integer unitary balance through valuation seven. -/
theorem classify_through_valuation_seven {n : ℕ} (hn : n ≠ 0)
    (hval : 0 < n.factorization 2) (hmax : n.factorization 2 ≤ 7)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  have hc : n.factorization 2 = 1 ∨ n.factorization 2 = 2 ∨ n.factorization 2 = 3 ∨
      n.factorization 2 = 4 ∨ n.factorization 2 = 5 ∨ n.factorization 2 = 6 ∨
      n.factorization 2 = 7 := by omega
  rcases hc with h | h | h | h | h | h | h
  · rcases eq_six_or_ninety_of_valuation_one hn h hbalance with h6 | h90
    · exact Or.inl h6
    · exact Or.inr (Or.inr (Or.inl h90))
  · exact Or.inr (Or.inl (eq_sixty_of_valuation_two hn h hbalance))
  · exact False.elim (not_valuation_three hn hbalance h)
  · exact False.elim (not_valuation_four hn hbalance h)
  · exact False.elim (not_valuation_five hn hbalance h)
  · exact Or.inr (Or.inr (Or.inr (eq_87360_of_valuation_six hn h hbalance)))
  · exact False.elim (not_valuation_seven hn hbalance h)

theorem valuation_eight_forced_prime {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 8)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    257 ∈ n.primeFactors.erase 2 := by
  have hd := two_power_succ_dvd_odd_part hn (by omega) hbalance
  rw [hval, show (2 : ℕ)^8 + 1 = 257 by decide] at hd
  have he : 257 ∣ n := hd.trans (Nat.div_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)))
  exact Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, he, hn⟩⟩

theorem valuation_eight_first_options {x reserved : ℕ} {xs : List ℕ}
    (hmin : 3 ≤ x) (hodd : Odd x)
    (hlen : (x :: xs).length ≤ 8) (hs : (x :: xs).Pairwise (· < ·))
    (hr : reserved ∈ x :: xs) (hlower : 257 ≤ reserved)
    (hbalance : ratio 256 * ((x :: xs).map ratio).prod = 2) :
    x ∈ ({3,5,7,9} : Finset ℕ) := by
  have hsmall : x < 11 := by
    by_contra! hge
    have hall : ∀ y ∈ x :: xs, 11 ≤ y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hge
      · exact hge.trans ((List.pairwise_cons.mp hs).1 y hy).le
    have ht := reserved_cutoff_test (prefixRatio := ratio 256) (by unfold ratio; positivity)
      (by decide : 0 < 11) hall hr hlower hlen hbalance
    norm_num [ratio] at ht
  have hparity := Nat.odd_iff.mp hodd
  interval_cases x <;> first | decide | omega

section ValuationEightCertificates
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem valuation_eight_after_nine :
    searchReserved 257 257 7 (ratio 256 * ratio 9) 10 [3,2] 8 = false := by decide +kernel
theorem valuation_eight_after_seven :
    searchReserved 257 257 7 (ratio 256 * ratio 7) 8 [7,2] 6 = false := by decide +kernel
theorem valuation_eight_after_five :
    searchReserved 257 257 7 (ratio 256 * ratio 5) 6 [5,2] 8 = false := by decide +kernel
end ValuationEightCertificates

theorem valuation_eight_after_three_options {x reserved : ℕ} {xs : List ℕ}
    (hmin : 4 ≤ x) (hodd : Odd x) (hfresh : x.minFac ≠ 3)
    (hlen : (x :: xs).length ≤ 7) (hs : (x :: xs).Pairwise (· < ·))
    (hr : reserved ∈ x :: xs) (hlower : 257 ≤ reserved)
    (hbalance : (ratio 256 * ratio 3) * ((x :: xs).map ratio).prod = 2) :
    x ∈ ({5,7,11,13} : Finset ℕ) := by
  have hsmall : x < 15 := by
    by_contra! hge
    have hall : ∀ y ∈ x :: xs, 15 ≤ y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hge
      · exact hge.trans ((List.pairwise_cons.mp hs).1 y hy).le
    have ht := reserved_cutoff_test (prefixRatio := ratio 256 * ratio 3)
      (by unfold ratio; positivity) (by decide : 0 < 15) hall hr hlower hlen hbalance
    norm_num [ratio] at ht
  have hparity := Nat.odd_iff.mp hodd
  interval_cases x <;> norm_num at hparity
  all_goals first
    | decide
    | exact False.elim (hfresh (by simpa using minFac_prime_power Nat.prime_three (by decide : 2 ≠ 0)))

section ValuationEightAfterThreeCertificates
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem valuation_eight_after_three_seven :
    searchReserved 257 257 6 (ratio 256 * ratio 3 * ratio 7) 8 [7,3,2] 4 = false := by
  decide +kernel
theorem valuation_eight_after_three_eleven :
    searchReserved 257 257 6 (ratio 256 * ratio 3 * ratio 11) 12 [11,3,2] 5 = false := by
  decide +kernel
theorem valuation_eight_after_three_thirteen :
    searchReserved 257 257 6 (ratio 256 * ratio 3 * ratio 13) 14 [13,3,2] 6 = false := by
  decide +kernel
end ValuationEightAfterThreeCertificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_eight_reserved_search :
    searchReserved 257 257 8 (ratio 256) 3 [2] 9 = false := by decide +kernel

private theorem oddPowers_reserved_search {n slots minimum base lower : ℕ} (hn : n ≠ 0)
    (hval : 0 < n.factorization 2) (hminimum : 2 ≤ minimum)
    (hmin : ∀ p ∈ n.primeFactors.erase 2, minimum ≤ p ^ n.factorization p)
    (hslots : (n.primeFactors.erase 2).card ≤ slots)
    (hbase : base ∈ n.primeFactors.erase 2) (hlower : 0 < lower)
    (hlow : lower ≤ base ^ n.factorization base)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    searchReserved base lower slots (ratio (2 ^ n.factorization 2)) minimum
      [2] (n.factorization 2 + 1) = true := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hval.ne'
  let primes := n.primeFactors.erase 2
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  let xs := powers.sort
  have hsub : primes ⊆ n.primeFactors := Finset.erase_subset _ _
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsub
  have hbasePos : 1 < base :=
    (Nat.prime_of_mem_primeFactors (hsub hbase)).one_lt
  have hpowMem : power base ∈ xs :=
    (powers.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨base,hbase,rfl⟩)
  have hused : ∀ p ∈ primes, p ∉ ([2] : List ℕ) := by
    intro p hp
    simpa using (Finset.mem_erase.mp hp).1
  have hseed : ratio (2 ^ n.factorization 2) * ∏ p ∈ primes, ratio (power p) = 2 := by
    have hr := ratio_balance_of_factorization hn hbalance
    rw [← Finset.mul_prod_erase _ (fun p => ratio (p ^ n.factorization p)) h2] at hr
    exact hr
  have hcost : (∑ p ∈ primes, oddCost (power p)) ≤ n.factorization 2 + 1 := by
    have hd : 2 ^ (∑ p ∈ primes, oddCost (power p)) ∣
        ∏ p ∈ primes, (p ^ n.factorization p + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have h := Finset.mem_erase.mp hp
      exact two_pow_oddCost_dvd ((Nat.prime_of_mem_primeFactors h.2).odd_of_ne_two h.1).pow
    have hf := hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    rw [hbalance] at hf
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2*n ≠ 0)).mp hf
    simpa [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn,
      Nat.prime_two.factorization_self, Nat.add_comm] using hv
  have hbudget : (xs.map oddCost).sum ≤ n.factorization 2 + 1 := by
    change (powers.sort.map oddCost).sum ≤ n.factorization 2 + 1
    rw [← List.sum_toFinset oddCost (Finset.sort_nodup powers _),
      Finset.sort_toFinset, Finset.sum_image hinj]
    exact hcost
  refine sortedPowerSubset_apply hn hsub hmin hused hslots hseed
    (conclusion := fun ys => ys = xs →
      searchReserved base lower slots (ratio (2 ^ n.factorization 2)) minimum
        [2] (n.factorization 2 + 1) = true) ?_ rfl
  intro ys hlen hmin' hincr hpowers hbases hused' hbalance' he
  subst ys
  exact searchReserved_complete hbasePos hlower slots
    (by unfold ratio; positivity) hminimum hlen hmin' hincr hpowers hbases hused'
    hbalance' hbudget hpowMem (exactPowerBase hn (hsub hbase)) hlow

theorem not_valuation_eight {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 2 ≠ 8 := by
  intro hval
  have hmin : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have he := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
    exact (show 3 ≤ p by omega).trans (Nat.le_self_pow he.ne' p)
  have hbase := valuation_eight_forced_prime hn hval hbalance
  have hc := (show Nat.Prime 257 by norm_num).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hbase).2)
  have hfound := oddPowers_reserved_search hn (by omega) (by decide : 2 ≤ 3) hmin
    (valuation_eight_odd_card_le hn hval hbalance) hbase (by decide : 0 < 257)
    (Nat.le_self_pow hc.ne' _) hbalance
  have hh : searchReserved 257 257 8 (ratio 256) 3 [2] 9 = true := by
    simpa [hval] using hfound
  exact Bool.noConfusion (valuation_eight_reserved_search.symm.trans hh)

theorem valuation_nine_forced_factors {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 9)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    3 ≤ n.factorization 3 ∧ 19 ∈ n.primeFactors.erase 2 := by
  have hd := two_power_succ_dvd_odd_part hn (by omega) hbalance
  rw [hval, show (2 : ℕ)^9 + 1 = 513 by decide] at hd
  have he : 513 ∣ n := hd.trans (Nat.div_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)))
  exact ⟨(Nat.prime_three.pow_dvd_iff_le_factorization hn).mp
      ((by decide : (3 : ℕ)^3 ∣ 513).trans he),
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, (by decide : 19 ∣ 513).trans he, hn⟩⟩⟩

private def spacedOddProduct (minimum : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => ratio minimum * spacedOddProduct (minimum + 2) k

private theorem spacedOddProduct_nonneg (minimum k : ℕ) : 0 ≤ spacedOddProduct minimum k := by
  induction k generalizing minimum with
  | zero => simp [spacedOddProduct]
  | succ k ih => exact mul_nonneg (by unfold ratio; positivity) (ih _)

private theorem odd_product_le (xs : List ℕ) {minimum : ℕ} (hm : 0 < minimum)
    (hm2 : Odd minimum) (hmin : ∀ x ∈ xs, minimum ≤ x)
    (hodd : ∀ x ∈ xs, Odd x) (hs : xs.Pairwise (· < ·)) :
    (xs.map ratio).prod ≤ spacedOddProduct minimum xs.length := by
  induction xs generalizing minimum with
  | nil => simp [spacedOddProduct]
  | cons x xs ih =>
      have hx := hmin x (by simp)
      have hx2 := Nat.odd_iff.mp (hodd x (by simp))
      have htmin : ∀ y ∈ xs, minimum + 2 ≤ y := by
        intro y hy
        have hxy := (List.pairwise_cons.mp hs).1 y hy
        have hy2 := Nat.odd_iff.mp (hodd y (by simp [hy]))
        have hm2' := Nat.odd_iff.mp hm2
        omega
      have hm' : Odd (minimum + 2) := Nat.odd_iff.mpr (by
        have := Nat.odd_iff.mp hm2
        omega)
      have htail := ih (minimum := minimum + 2) (by omega) hm' htmin
        (fun y hy => hodd y (by simp [hy])) (List.pairwise_cons.mp hs).2
      have hfirst := ratio_le_of_le hm hx
      simp only [List.map_cons, List.prod_cons, List.length_cons, spacedOddProduct]
      exact (mul_le_mul_of_nonneg_left htail (by unfold ratio; positivity)).trans
        (mul_le_mul_of_nonneg_right hfirst (spacedOddProduct_nonneg _ _))

/-- The ratios of a subset of odd prime powers are bounded by an odd arithmetic progression. -/
theorem odd_subset_ratio_le {n minimum : ℕ} (hn : n ≠ 0)
    {primes : Finset ℕ} (hsub : primes ⊆ n.primeFactors.erase 2)
    (hm : 0 < minimum) (hodd : Odd minimum)
    (hmin : ∀ p ∈ primes, minimum ≤ p ^ n.factorization p) :
    (∏ p ∈ primes, ratio (p ^ n.factorization p)) ≤ spacedOddProduct minimum primes.card := by
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  have hsub' : primes ⊆ n.primeFactors := hsub.trans (Finset.erase_subset _ _)
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsub'
  have hl : powers.sort.length = primes.card := by
    simp [powers, Finset.length_sort, Finset.card_image_of_injOn hinj]
  have hb : (powers.sort.map ratio).prod ≤ spacedOddProduct minimum powers.sort.length := by
    apply odd_product_le _ hm hodd _ _ powers.sortedLT_sort.pairwise
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
      exact hmin p hp
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
      have h := Finset.mem_erase.mp (hsub hp)
      exact ((Nat.prime_of_mem_primeFactors h.2).odd_of_ne_two h.1).pow
  rw [← List.prod_toFinset ratio (Finset.sort_nodup powers _), Finset.sort_toFinset,
    Finset.prod_image hinj, hl] at hb
  exact hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_nine_reserved_search :
    searchReserved 3 27 9 (ratio 512) 5 [2] 10 = false := by decide +kernel

theorem not_valuation_nine {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 2 ≠ 9 := by
  intro hval
  have h3 := (valuation_nine_forced_factors hn hval hbalance).1
  have hd3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr h3
  have hbase : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three, (by decide : (3 : ℕ) ∣ 3^3).trans hd3, hn⟩⟩
  have hlow : 27 ≤ (3 : ℕ) ^ n.factorization 3 :=
    pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) h3
  have hmin : ∀ p ∈ n.primeFactors.erase 2, 5 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hne2, hp⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have he := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    by_cases h : p = 3
    · subst p
      exact (by decide : 5 ≤ 27).trans hlow
    · have hp5 : 5 ≤ p := by
        have := hprime.two_le
        by_contra! hsmall
        have hp4 : p = 4 := by omega
        subst p
        norm_num at hprime
      exact hp5.trans (Nat.le_self_pow he.ne' p)
  have hfound := oddPowers_reserved_search hn (by omega) (by decide : 2 ≤ 5) hmin
    (valuation_nine_odd_card_le hn hval hbalance) hbase (by decide : 0 < 27) hlow hbalance
  have hh : searchReserved 3 27 9 (ratio 512) 5 [2] 10 = true := by
    simpa [hval] using hfound
  exact Bool.noConfusion (valuation_nine_reserved_search.symm.trans hh)

theorem valuation_ten_forced_factors {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 10)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    2 ≤ n.factorization 5 ∧ 41 ∈ n.primeFactors.erase 2 := by
  have hd := two_power_succ_dvd_odd_part hn (by omega) hbalance
  rw [hval, show (2 : ℕ)^10 + 1 = 1025 by decide] at hd
  have he : 1025 ∣ n := hd.trans (Nat.div_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)))
  exact ⟨((show Nat.Prime 5 by norm_num).pow_dvd_iff_le_factorization hn).mp
      ((by decide : (5 : ℕ)^2 ∣ 1025).trans he),
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, (by decide : 41 ∣ 1025).trans he, hn⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_ten_reserved_search :
    searchReserved 5 25 10 (ratio 1024) 3 [2] 11 = false := by decide +kernel

theorem not_valuation_ten {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 2 ≠ 10 := by
  intro hval
  have h5 := (valuation_ten_forced_factors hn hval hbalance).1
  have hp5 : Nat.Prime 5 := by norm_num
  have hd5 := (hp5.pow_dvd_iff_le_factorization hn).mpr h5
  have hbase : 5 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨hp5, (by decide : (5 : ℕ) ∣ 5^2).trans hd5, hn⟩⟩
  have hlow : 25 ≤ (5 : ℕ) ^ n.factorization 5 :=
    pow_le_pow_right₀ (by decide : 1 ≤ (5 : ℕ)) h5
  have hmin : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 := hprime.two_le
    have he := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    exact (show 3 ≤ p by omega).trans (Nat.le_self_pow he.ne' p)
  have hslots : (n.primeFactors.erase 2).card ≤ 10 := by
    simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
      (by omega) (by omega) hbalance
  have hfound := oddPowers_reserved_search hn (by omega) (by decide : 2 ≤ 3) hmin
    hslots hbase (by decide : 0 < 25) hlow hbalance
  have hh : searchReserved 5 25 10 (ratio 1024) 3 [2] 11 = true := by
    simpa [hval] using hfound
  exact Bool.noConfusion (valuation_ten_reserved_search.symm.trans hh)

theorem classify_through_valuation_ten {n : ℕ} (hn : n ≠ 0)
    (hval : 0 < n.factorization 2) (hmax : n.factorization 2 ≤ 10)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  have hc : n.factorization 2 ≤ 7 ∨ n.factorization 2 = 8 ∨
      n.factorization 2 = 9 ∨ n.factorization 2 = 10 := by omega
  rcases hc with h | h | h | h
  · exact classify_through_valuation_seven hn hval h hbalance
  · exact False.elim (not_valuation_eight hn hbalance h)
  · exact False.elim (not_valuation_nine hn hbalance h)
  · exact False.elim (not_valuation_ten hn hbalance h)

theorem valuation_eleven_forced_primes {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 11)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    3 ∈ n.primeFactors.erase 2 ∧ 683 ∈ n.primeFactors.erase 2 := by
  have hd := two_power_succ_dvd_odd_part hn (by omega) hbalance
  rw [hval, show (2 : ℕ)^11 + 1 = 2049 by decide] at hd
  have he : 2049 ∣ n := hd.trans (Nat.div_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)))
  exact ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three, (by decide : 3 ∣ 2049).trans he, hn⟩⟩,
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, (by decide : 683 ∣ 2049).trans he, hn⟩⟩⟩

private theorem valuation_eleven_enters_reserved_search_at_minimum {n minimum : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 11)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
    (hminimum : 2 ≤ minimum)
    (hmin : ∀ p ∈ n.primeFactors.erase 2, minimum ≤ p ^ n.factorization p) :
    searchReserved 683 683 11 (ratio 2048) minimum [2] 12 = true := by
  have hbase := (valuation_eleven_forced_primes hn hval hbalance).2
  have h683 := (show Nat.Prime 683 by norm_num).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hbase).2)
  have hslots : (n.primeFactors.erase 2).card ≤ 11 := by
    simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
      (by omega) (by omega) hbalance
  have hfound := oddPowers_reserved_search hn (by omega) hminimum hmin
    hslots hbase (by decide : 0 < 683) (Nat.le_self_pow h683.ne' _) hbalance
  simpa [hval] using hfound

theorem valuation_eleven_enters_reserved_search {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 11)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    searchReserved 683 683 11 (ratio 2048) 3 [2] 12 = true := by
  have hmin : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 := hprime.two_le
    have he := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    exact (show 3 ≤ p by omega).trans (Nat.le_self_pow he.ne' p)
  exact valuation_eleven_enters_reserved_search_at_minimum hn hval hbalance (by decide) hmin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_eleven_first_at_least_five :
    searchReserved 683 683 11 (ratio 2048) 5 [2] 12 = false := by decide +kernel

theorem valuation_eleven_three_exponent_one {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 11)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 3 = 1 := by
  have h3 := (Finset.mem_erase.mp (valuation_eleven_forced_primes hn hval hbalance).1).2
  have hpos := Nat.prime_three.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors h3)
  by_contra hne
  have hmin : ∀ p ∈ n.primeFactors.erase 2, 5 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hne2, hp⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hexp := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    by_cases h : p = 3
    · subst p
      exact (by decide : 5 ≤ 3^2).trans
        (pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) (by omega))
    · have hsmall : 5 ≤ p := by
        have := hprime.two_le
        by_contra! hlt
        have hp4 : p = 4 := by omega
        subst p
        norm_num at hprime
      exact hsmall.trans (Nat.le_self_pow hexp.ne' p)
  have he := valuation_eleven_enters_reserved_search_at_minimum hn hval hbalance
    (by decide : 2 ≤ 5) hmin
  exact Bool.noConfusion (valuation_eleven_first_at_least_five.symm.trans he)

theorem valuation_eleven_five_exponent_ne_one {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 11)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 5 ≠ 1 := by
  intro h5val
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  have h5 : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [h5val]
  have hsub : ({2,5} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl
    · exact h2
    · exact h5
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p + 1) hsub
  rw [hbalance] at hd
  norm_num [Finset.prod_insert, hval, h5val] at hd
  have hv := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp
    ((by decide : (3 : ℕ)^2 ∣ 12294).trans hd)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn, Finsupp.add_apply,
    show (2 : ℕ).factorization 3 = 0 by decide +kernel,
    valuation_eleven_three_exponent_one hn hval hbalance] at hv
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_eleven_after_three_no_five :
    searchReserved 683 683 10 (ratio 2048 * ratio 3) 6 [3,2] 10 = false := by decide +kernel

theorem not_valuation_eleven {n : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 2 ≠ 11 := by
  intro hval
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  obtain ⟨h3, h683⟩ := valuation_eleven_forced_primes hn hval hbalance
  have hval3 := valuation_eleven_three_exponent_one hn hval hbalance
  let primes := (n.primeFactors.erase 2).erase 3
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  let xs := powers.sort
  have hsub : primes ⊆ n.primeFactors :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hpowMem {x : ℕ} (hx : x ∈ xs) : ∃ p ∈ primes, power p = x :=
    Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsub
  have hmin : ∀ x ∈ xs, 6 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hpowMem hx
    obtain ⟨hne3, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne2, hmem⟩ := Finset.mem_erase.mp hp'
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hp2 := hprime.two_le
    have hp5 : 5 ≤ p := by
      by_contra! h
      have : p = 4 := by omega
      subst p
      norm_num at hprime
    have hp5pow := hp5.trans (Nat.le_self_pow
      (hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)).ne' _)
    change 5 ≤ power p at hp5pow
    have hne5 : power p ≠ 5 := by
      intro hpow
      have hb := exactPowerBase hn hmem
      change (power p).minFac = p at hb
      rw [hpow, show (5 : ℕ).minFac = 5 by decide +kernel] at hb
      subst p
      have he := Nat.pow_right_injective (by decide : 2 ≤ 5)
        (show (5 : ℕ)^n.factorization 5 = 5^1 from hpow)
      exact valuation_eleven_five_exponent_ne_one hn hval hbalance he
    omega
  have hpowers : ∀ x ∈ xs, IsPrimePow x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hpowMem hx
    have hp' := Nat.prime_of_mem_primeFactors (hsub hp)
    exact ⟨p, n.factorization p, hp'.prime,
      hp'.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (hsub hp)), rfl⟩
  have hbases : xs.Pairwise (fun x y => x.minFac ≠ y.minFac) := by
    apply List.pairwise_map.mp
    apply List.Nodup.map_on _ (Finset.sort_nodup powers _)
    intro x hx y hy he
    obtain ⟨p, hp, rfl⟩ := hpowMem hx
    obtain ⟨q, hq, rfl⟩ := hpowMem hy
    change (power p).minFac = (power q).minFac at he
    have hpq : p = q := by
      simpa [power, exactPowerBase hn (hsub hp), exactPowerBase hn (hsub hq)] using he
    exact congrArg power hpq
  have hused : ∀ x ∈ xs, x.minFac ∉ ([3,2] : List ℕ) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hpowMem hx
    obtain ⟨hne3, hp'⟩ := Finset.mem_erase.mp hp
    have hne2 := (Finset.mem_erase.mp hp').1
    simp [power, exactPowerBase hn (hsub hp), hne2, hne3]
  have hslots : xs.length ≤ 10 := by
    have hc : (n.primeFactors.erase 2).card ≤ 11 := by
      simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
        (by omega) (by omega) hbalance
    have he := Finset.card_erase_of_mem h3
    have hxp : xs.length = primes.card := by
      simp [xs, powers, Finset.length_sort, Finset.card_image_of_injOn hinj]
    rw [hxp]
    change ((n.primeFactors.erase 2).erase 3).card ≤ 10
    omega
  have hseed : (ratio 2048 * ratio 3) * (xs.map ratio).prod = 2 := by
    change (ratio 2048 * ratio 3) * (powers.sort.map ratio).prod = 2
    rw [← List.prod_toFinset ratio (Finset.sort_nodup powers _),
      Finset.sort_toFinset, Finset.prod_image hinj]
    have he := ratio_balance_of_factorization hn hbalance
    let f := fun p : ℕ => ratio (p ^ n.factorization p)
    rw [← Finset.mul_prod_erase _ f h2, ← Finset.mul_prod_erase _ f h3] at he
    simpa [f, power, primes, hval, hval3, mul_assoc] using he
  have hbudget : (xs.map oddCost).sum ≤ 10 := by
    change (powers.sort.map oddCost).sum ≤ 10
    rw [← List.sum_toFinset oddCost (Finset.sort_nodup powers _),
      Finset.sort_toFinset, Finset.sum_image hinj]
    simpa [hval] using remaining_cost_after_three_le hn h3 hval3 hbalance
  have h683' : 683 ∈ primes := Finset.mem_erase.mpr ⟨by decide, h683⟩
  have hr : power 683 ∈ xs :=
    (powers.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨683, h683', rfl⟩)
  have hlow : 683 ≤ power 683 :=
    Nat.le_self_pow ((Nat.prime_of_mem_primeFactors (hsub h683')).factorization_pos_of_dvd
      hn (Nat.dvd_of_mem_primeFactors (hsub h683'))).ne' _
  have hfound := searchReserved_complete (base := 683) (lower := 683)
    (by decide) (by decide) 10 (by norm_num [ratio]) (by decide : 2 ≤ 6) hslots hmin
    powers.sortedLT_sort.pairwise hpowers hbases hused hseed hbudget hr
    (exactPowerBase hn (hsub h683')) hlow
  exact Bool.noConfusion (valuation_eleven_after_three_no_five.symm.trans hfound)

theorem valuation_twelve_forced_primes {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    17 ∈ n.primeFactors.erase 2 ∧ 241 ∈ n.primeFactors.erase 2 := by
  have hd := two_power_succ_dvd_odd_part hn (by omega) hbalance
  rw [hval, show (2 : ℕ)^12 + 1 = 4097 by decide] at hd
  have he : 4097 ∣ n := hd.trans (Nat.div_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)))
  exact ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, (by decide : 17 ∣ 4097).trans he, hn⟩⟩,
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, (by decide : 241 ∣ 4097).trans he, hn⟩⟩⟩

private theorem valuation_twelve_enters_reserved_search_at_minimum {n minimum : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
    (hminimum : 2 ≤ minimum)
    (hmin : ∀ p ∈ n.primeFactors.erase 2, minimum ≤ p ^ n.factorization p) :
    searchReserved 241 241 12 (ratio 4096) minimum [2] 13 = true := by
  have hbase := (valuation_twelve_forced_primes hn hval hbalance).2
  have h241 := (show Nat.Prime 241 by norm_num).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hbase).2)
  have hslots : (n.primeFactors.erase 2).card ≤ 12 := by
    simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
      (by omega) (by omega) hbalance
  have hfound := oddPowers_reserved_search hn (by omega) hminimum hmin
    hslots hbase (by decide : 0 < 241) (Nat.le_self_pow h241.ne' _) hbalance
  simpa [hval] using hfound

theorem valuation_twelve_enters_reserved_search {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    searchReserved 241 241 12 (ratio 4096) 3 [2] 13 = true := by
  have hmin : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 := hprime.two_le
    have he := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    exact (show 3 ≤ p by omega).trans (Nat.le_self_pow he.ne' p)
  exact valuation_twelve_enters_reserved_search_at_minimum hn hval hbalance (by decide) hmin

theorem valuation_twelve_seventeen_or_three_repeats {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    2 ≤ n.factorization 17 ∨ 2 ≤ n.factorization 3 := by
  by_cases h17 : 2 ≤ n.factorization 17
  · exact Or.inl h17
  right
  have hp := (Finset.mem_erase.mp (valuation_twelve_forced_primes hn hval hbalance).1).2
  have hpos := (show Nat.Prime 17 by norm_num).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hp)
  have he : n.factorization 17 = 1 := by omega
  have hd := Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p + 1) hp
  rw [hbalance, he] at hd
  have hv := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp
    ((by decide : (3 : ℕ)^2 ∣ 17^1 + 1).trans hd)
  simpa [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn,
    show (2 : ℕ).factorization 3 = 0 by decide +kernel] using hv

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_twelve_first_at_least_five :
    searchReserved 241 241 12 (ratio 4096) 5 [2] 13 = false := by decide +kernel

theorem valuation_twelve_three_exponent_one {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 3 = 1 := by
  by_contra hne
  have hmin : ∀ p ∈ n.primeFactors.erase 2, 5 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hne2, hp⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hexp := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    by_cases h : p = 3
    · subst p
      exact (by decide : 5 ≤ 3^2).trans
        (pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) (by omega))
    · have hsmall : 5 ≤ p := by
        have := hprime.two_le
        by_contra! hlt
        have hp4 : p = 4 := by omega
        subst p
        norm_num at hprime
      exact hsmall.trans (Nat.le_self_pow hexp.ne' p)
  have he := valuation_twelve_enters_reserved_search_at_minimum hn hval hbalance
    (by decide : 2 ≤ 5) hmin
  exact Bool.noConfusion (valuation_twelve_first_at_least_five.symm.trans he)

theorem valuation_twelve_seventeen_repeats {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    2 ≤ n.factorization 17 := by
  have h3 := valuation_twelve_three_exponent_one hn hval hbalance
  exact (valuation_twelve_seventeen_or_three_repeats hn hval hbalance).resolve_right (by omega)

private theorem valuation_twelve_enters_seeded_search_at_minimum {n minimum : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
    (hminimum : 2 ≤ minimum)
    (hmin : ∀ p ∈ (n.primeFactors.erase 2).erase 3, minimum ≤ p ^ n.factorization p) :
    searchReserved 17 289 11 (ratio 4096 * ratio 3) minimum [3,2] 11 = true := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  have h17 := (valuation_twelve_forced_primes hn hval hbalance).1
  have hval3 := valuation_twelve_three_exponent_one hn hval hbalance
  have h3 : 3 ∈ n.primeFactors.erase 2 := by
    refine Finset.mem_erase.mpr ⟨by decide, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval3]
  let primes := (n.primeFactors.erase 2).erase 3
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  let xs := powers.sort
  have hsub : primes ⊆ n.primeFactors :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsub
  have hused : ∀ p ∈ primes, p ∉ ([3,2] : List ℕ) := by
    intro p hp
    obtain ⟨hne3, hp'⟩ := Finset.mem_erase.mp hp
    have hne2 := (Finset.mem_erase.mp hp').1
    simp [hne2, hne3]
  have hslots : primes.card ≤ 11 := by
    have hc : (n.primeFactors.erase 2).card ≤ 12 := by
      simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
        (by omega) (by omega) hbalance
    have he := Finset.card_erase_of_mem h3
    change ((n.primeFactors.erase 2).erase 3).card ≤ 11
    omega
  have hseed : (ratio 4096 * ratio 3) * (∏ p ∈ primes, ratio (power p)) = 2 := by
    have he := ratio_balance_of_factorization hn hbalance
    let f := fun p : ℕ => ratio (p ^ n.factorization p)
    rw [← Finset.mul_prod_erase _ f h2, ← Finset.mul_prod_erase _ f h3] at he
    simpa [f, power, primes, hval, hval3, mul_assoc] using he
  have hbudget : (xs.map oddCost).sum ≤ 11 := by
    change (powers.sort.map oddCost).sum ≤ 11
    rw [← List.sum_toFinset oddCost (Finset.sort_nodup powers _),
      Finset.sort_toFinset, Finset.sum_image hinj]
    simpa [hval] using remaining_cost_after_three_le hn h3 hval3 hbalance
  have h17' : 17 ∈ primes := Finset.mem_erase.mpr ⟨by decide, h17⟩
  have hr : power 17 ∈ xs :=
    (powers.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨17, h17', rfl⟩)
  have hlow : 289 ≤ power 17 :=
    pow_le_pow_right₀ (by decide : 1 ≤ (17 : ℕ)) (valuation_twelve_seventeen_repeats hn hval hbalance)
  refine sortedPowerSubset_apply hn hsub hmin hused hslots hseed
    (conclusion := fun ys => ys = xs →
      searchReserved 17 289 11 (ratio 4096 * ratio 3) minimum [3,2] 11 = true) ?_ rfl
  intro ys hlen hmin' hincr hpowers hbases hused' hbalance' he
  subst ys
  exact searchReserved_complete (by decide : 1 < 17) (by decide : 0 < 289) 11
    (by norm_num [ratio]) hminimum hlen hmin' hincr hpowers hbases hused'
    hbalance' hbudget hr (exactPowerBase hn (hsub h17')) hlow

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_twelve_after_three_no_five :
    searchReserved 17 289 11 (ratio 4096 * ratio 3) 6 [3,2] 11 = false := by decide +kernel

theorem valuation_twelve_five_exponent_one {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 5 = 1 := by
  by_contra hne
  have hmin : ∀ p ∈ (n.primeFactors.erase 2).erase 3, 6 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hne3, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne2, hmem⟩ := Finset.mem_erase.mp hp'
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hp2 := hprime.two_le
    have hexp := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)
    by_cases h : p = 5
    · subst p
      exact (by decide : 6 ≤ 5^2).trans
        (pow_le_pow_right₀ (by decide : 1 ≤ (5 : ℕ)) (by omega))
    · have hp6 : 6 ≤ p := by
        by_contra! hsmall
        have hp4 : p = 4 := by omega
        subst p
        norm_num at hprime
      exact hp6.trans (Nat.le_self_pow hexp.ne' p)
  have he := valuation_twelve_enters_seeded_search_at_minimum hn hval hbalance
    (by decide : 2 ≤ 6) hmin
  exact Bool.noConfusion (valuation_twelve_after_three_no_five.symm.trans he)

theorem valuation_twelve_remaining_power_mod_three {n p : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1)) = 2 * n)
    (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) (hp5 : p ≠ 5) :
    p ^ n.factorization p % 3 = 1 := by
  have h5val := valuation_twelve_five_exponent_one hn hval hbalance
  have h5 : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [h5val]
  have h3val := valuation_twelve_three_exponent_one hn hval hbalance
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hn3 : ¬ 3 ∣ p := by
    intro hd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp hd).symm
  have hpow3 : ¬ 3 ∣ p ^ n.factorization p :=
    fun hd => hn3 (Nat.prime_three.dvd_of_dvd_pow hd)
  by_contra hmod
  have hd : 3 ∣ p ^ n.factorization p + 1 := by omega
  have hsub : ({5,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact h5
    · exact hp
  let f := fun q : ℕ => q ^ n.factorization q + 1
  have hf : 3 ∣ f 5 := by norm_num [f, h5val]
  have hd' := mul_dvd_mul hf hd
  change 3^2 ∣ f 5 * f p at hd'
  rw [← Finset.prod_pair hp5.symm] at hd'
  have hfull := hd'.trans (Finset.prod_dvd_prod_of_subset _ _ f hsub)
  change 3^2 ∣ ∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1) at hfull
  rw [hbalance] at hfull
  have hv := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hfull
  norm_num [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn, h3val,
    show (2 : ℕ).factorization 3 = 0 by decide +kernel] at hv

private theorem valuation_twelve_enters_mod_three_search_at_minimum {n minimum : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
    (hminimum : 2 ≤ minimum)
    (hmin : ∀ p ∈ ((n.primeFactors.erase 2).erase 3).erase 5,
      minimum ≤ p ^ n.factorization p) :
    searchReservedWhere (fun x => x % 3 == 1) 17 289 10
      (ratio 4096 * ratio 3 * ratio 5) minimum [5,3,2] 10 = true := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  have h17 := (valuation_twelve_forced_primes hn hval hbalance).1
  have hval3 := valuation_twelve_three_exponent_one hn hval hbalance
  have h3 : 3 ∈ n.primeFactors.erase 2 := by
    refine Finset.mem_erase.mpr ⟨by decide, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval3]
  have hval5 := valuation_twelve_five_exponent_one hn hval hbalance
  have h5 : 5 ∈ ((n.primeFactors.erase 2).erase 3) := by
    refine Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, ?_⟩⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval5]
  let primes := ((n.primeFactors.erase 2).erase 3).erase 5
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  let xs := powers.sort
  have hsub : primes ⊆ n.primeFactors :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsub
  have hused : ∀ p ∈ primes, p ∉ ([5,3,2] : List ℕ) := by
    intro p hp
    obtain ⟨hne5, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne3, hp''⟩ := Finset.mem_erase.mp hp'
    have hne2 := (Finset.mem_erase.mp hp'').1
    simp [hne2, hne3, hne5]
  have hslots : primes.card ≤ 10 := by
    have hc : (n.primeFactors.erase 2).card ≤ 12 := by
      simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
        (by omega) (by omega) hbalance
    have he := Finset.card_erase_of_mem h3
    have he5 := Finset.card_erase_of_mem h5
    change (((n.primeFactors.erase 2).erase 3).erase 5).card ≤ 10
    omega
  have hseed : (ratio 4096 * ratio 3 * ratio 5) * (∏ p ∈ primes, ratio (power p)) = 2 := by
    have he := ratio_balance_of_factorization hn hbalance
    let f := fun p : ℕ => ratio (p ^ n.factorization p)
    rw [← Finset.mul_prod_erase _ f h2, ← Finset.mul_prod_erase _ f h3, ← Finset.mul_prod_erase _ f h5] at he
    simpa [f, power, primes, hval, hval3, hval5, mul_assoc] using he
  have hbudget : (xs.map oddCost).sum ≤ 10 := by
    change (powers.sort.map oddCost).sum ≤ 10
    rw [← List.sum_toFinset oddCost (Finset.sort_nodup powers _),
      Finset.sort_toFinset, Finset.sum_image hinj]
    have hc := remaining_cost_after_three_le hn h3 hval3 hbalance
    rw [← Finset.add_sum_erase _ _ h5] at hc
    norm_num [hval, hval5, oddCost] at hc
    change 1 + (∑ p ∈ primes, oddCost (power p)) ≤ 11 at hc
    omega
  have h17' : 17 ∈ primes := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17⟩⟩
  have hr : power 17 ∈ xs :=
    (powers.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨17, h17', rfl⟩)
  have hlow : 289 ≤ power 17 :=
    pow_le_pow_right₀ (by decide : 1 ≤ (17 : ℕ)) (valuation_twelve_seventeen_repeats hn hval hbalance)
  refine sortedPowerSubset_apply hn hsub hmin hused hslots hseed
    (conclusion := fun ys => ys = xs →
      searchReservedWhere (fun x => x % 3 == 1) 17 289 10
        (ratio 4096 * ratio 3 * ratio 5) minimum [5,3,2] 10 = true) ?_ rfl
  intro ys hlen hmin' hincr hpowers hbases hused' hbalance' he
  subst ys
  refine searchReservedWhere_complete (by decide : 1 < 17) (by decide : 0 < 289) 10
    (by norm_num [ratio]) hminimum hlen hmin' hincr hpowers hbases hused'
    ?_ hbalance' hbudget hr (exactPowerBase hn (hsub h17')) hlow
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
  obtain ⟨hne5, hp'⟩ := Finset.mem_erase.mp hp
  have hne3 := (Finset.mem_erase.mp hp').1
  simp [power, valuation_twelve_remaining_power_mod_three hn hval hbalance (hsub hp) hne3 hne5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valuation_twelve_after_three_five_no_seven :
    searchReservedWhere (fun x => x % 3 == 1) 17 289 10
      (ratio 4096 * ratio 3 * ratio 5) 8 [5,3,2] 10 = false := by decide +kernel

theorem valuation_twelve_seven_exponent_one {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 7 = 1 := by
  by_contra hne
  have hmin : ∀ p ∈ ((n.primeFactors.erase 2).erase 3).erase 5,
      8 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hne5, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne3, hp''⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne2, hmem⟩ := Finset.mem_erase.mp hp''
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hexp := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)
    have hp2 := hprime.two_le
    by_cases h : p = 7
    · subst p
      exact (by decide : 8 ≤ 7^2).trans
        (pow_le_pow_right₀ (by decide : 1 ≤ (7 : ℕ)) (by omega))
    · have hp8 : 8 ≤ p := by
        by_contra! hsmall
        have hbad : p = 4 ∨ p = 6 := by omega
        rcases hbad with rfl | rfl <;> norm_num at hprime
      exact hp8.trans (Nat.le_self_pow hexp.ne' p)
  have he := valuation_twelve_enters_mod_three_search_at_minimum hn hval hbalance
    (by decide : 2 ≤ 8) hmin
  exact Bool.noConfusion (valuation_twelve_after_three_five_no_seven.symm.trans he)

private theorem valuation_twelve_enters_final_search_where {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
    {allowed : ℕ → Bool}
    (hallowed : ∀ p ∈ (((n.primeFactors.erase 2).erase 3).erase 5).erase 7,
      allowed (p ^ n.factorization p) = true) :
    searchReservedWhere allowed 17 289 9
      (ratio 4096 * ratio 3 * ratio 5 * ratio 7) 8 [7,5,3,2] 7 = true := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval]
  have h17 := (valuation_twelve_forced_primes hn hval hbalance).1
  have hval3 := valuation_twelve_three_exponent_one hn hval hbalance
  have h3 : 3 ∈ n.primeFactors.erase 2 := by
    refine Finset.mem_erase.mpr ⟨by decide, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval3]
  have hval5 := valuation_twelve_five_exponent_one hn hval hbalance
  have h5 : 5 ∈ ((n.primeFactors.erase 2).erase 3) := by
    refine Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, ?_⟩⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval5]
  have hval7 := valuation_twelve_seven_exponent_one hn hval hbalance
  have h7 : 7 ∈ (((n.primeFactors.erase 2).erase 3).erase 5) := by
    refine Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
      ⟨by decide, Finset.mem_erase.mpr ⟨by decide, ?_⟩⟩⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hval7]
  let primes := (((n.primeFactors.erase 2).erase 3).erase 5).erase 7
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  let xs := powers.sort
  have hsub : primes ⊆ n.primeFactors :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsub
  have hmin : ∀ p ∈ primes, 8 ≤ power p := by
    intro p hp
    obtain ⟨hne7, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne5, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne3, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne2, hp⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 := hprime.two_le
    have hp8 : 8 ≤ p := by
      by_contra! hsmall
      have hbad : p = 4 ∨ p = 6 := by omega
      rcases hbad with rfl | rfl <;> norm_num at hprime
    exact hp8.trans (Nat.le_self_pow
      (hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).ne' _)
  have hused : ∀ p ∈ primes, p ∉ ([7,5,3,2] : List ℕ) := by
    intro p hp
    obtain ⟨hne7, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne5, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hne3, hp⟩ := Finset.mem_erase.mp hp
    have hne2 := (Finset.mem_erase.mp hp).1
    simp [hne2, hne3, hne5, hne7]
  have hslots : primes.card ≤ 9 := by
    have hc : (n.primeFactors.erase 2).card ≤ 12 := by
      simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn
        (by omega) (by omega) hbalance
    have he := Finset.card_erase_of_mem h3
    have he5 := Finset.card_erase_of_mem h5
    have he7 := Finset.card_erase_of_mem h7
    change ((((n.primeFactors.erase 2).erase 3).erase 5).erase 7).card ≤ 9
    omega
  have hseed : (ratio 4096 * ratio 3 * ratio 5 * ratio 7) * (∏ p ∈ primes, ratio (power p)) = 2 := by
    have he := ratio_balance_of_factorization hn hbalance
    let f := fun p : ℕ => ratio (p ^ n.factorization p)
    rw [← Finset.mul_prod_erase _ f h2, ← Finset.mul_prod_erase _ f h3, ← Finset.mul_prod_erase _ f h5,
      ← Finset.mul_prod_erase _ f h7] at he
    simpa [f, power, primes, hval, hval3, hval5, hval7, mul_assoc] using he
  have hbudget : (xs.map oddCost).sum ≤ 7 := by
    change (powers.sort.map oddCost).sum ≤ 7
    rw [← List.sum_toFinset oddCost (Finset.sort_nodup powers _),
      Finset.sort_toFinset, Finset.sum_image hinj]
    have hc := remaining_cost_after_three_le hn h3 hval3 hbalance
    rw [← Finset.add_sum_erase _ _ h5, ← Finset.add_sum_erase _ _ h7] at hc
    norm_num [hval, hval5, hval7, oddCost] at hc
    change 1 + (3 + ∑ p ∈ primes, oddCost (power p)) ≤ 11 at hc
    omega
  have h17' : 17 ∈ primes := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
      ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17⟩⟩⟩
  have hr : power 17 ∈ xs :=
    (powers.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨17, h17', rfl⟩)
  have hlow : 289 ≤ power 17 :=
    pow_le_pow_right₀ (by decide : 1 ≤ (17 : ℕ)) (valuation_twelve_seventeen_repeats hn hval hbalance)
  refine sortedPowerSubset_apply hn hsub hmin hused hslots hseed
    (conclusion := fun ys => ys = xs →
      searchReservedWhere allowed 17 289 9
        (ratio 4096 * ratio 3 * ratio 5 * ratio 7) 8 [7,5,3,2] 7 = true) ?_ rfl
  intro ys hlen hmin' hincr hpowers hbases hused' hbalance' he
  subst ys
  refine searchReservedWhere_complete (by decide : 1 < 17) (by decide : 0 < 289) 9
    (by norm_num [ratio]) (by decide : 2 ≤ 8) hlen hmin' hincr hpowers hbases hused'
    ?_ hbalance' hbudget hr (exactPowerBase hn (hsub h17')) hlow
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
  exact hallowed p hp

theorem valuation_twelve_enters_final_search {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    searchReservedWhere (fun x => x % 3 == 1) 17 289 9
      (ratio 4096 * ratio 3 * ratio 5 * ratio 7) 8 [7,5,3,2] 7 = true := by
  refine valuation_twelve_enters_final_search_where hn hval hbalance ?_
  intro p hp
  obtain ⟨_, hp⟩ := Finset.mem_erase.mp hp
  obtain ⟨hne5, hp⟩ := Finset.mem_erase.mp hp
  obtain ⟨hne3, hp⟩ := Finset.mem_erase.mp hp
  have hpmem := (Finset.mem_erase.mp hp).2
  simp [valuation_twelve_remaining_power_mod_three hn hval hbalance hpmem hne3 hne5]

theorem valuation_twelve_fourth_below_seventy_one {x reserved : ℕ} {xs : List ℕ}
    (hincr : (x :: xs).Pairwise (· < ·))
    (hbudget : ((x :: xs).map oddCost).sum ≤ 7)
    (hreserved : reserved ∈ x :: xs) (hlower : 289 ≤ reserved)
    (hbalance : (ratio 4096 * ratio 3 * ratio 5 * ratio 7) *
      ((x :: xs).map ratio).prod = 2) :
    x < 71 := by
  by_contra! hge
  have hmin : ∀ y ∈ x :: xs, 71 ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hge
    · exact hge.trans ((List.pairwise_cons.mp hincr).1 y hy).le
  have hlen := (length_le_oddCost (x :: xs)).trans hbudget
  have htest := reserved_cutoff_test (by unfold ratio; positivity)
    (by decide : 0 < 71) hmin hreserved hlower hlen hbalance
  norm_num [ratio] at htest

private theorem prime_dvd_other_contribution {n r : ℕ} (hr : Nat.Prime r)
    (hd : r ∣ n)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
    (excluded : Finset ℕ)
    (hexcluded : ∀ p ∈ excluded, ¬r ∣ p ^ n.factorization p + 1) :
    ∃ p ∈ n.primeFactors, p ∉ excluded ∧ r ∣ p ^ n.factorization p + 1 := by
  have hfull : r ∣ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
    rw [hbalance]
    exact hd.trans (dvd_mul_left n 2)
  let f := fun p : ℕ => p ^ n.factorization p + 1
  have hex (s : Finset ℕ) (hs : r ∣ ∏ p ∈ s, f p) : ∃ p ∈ s, r ∣ f p := by
    induction s using Finset.induction_on with
    | empty => exact False.elim (hr.not_dvd_one (by simpa using hs))
    | @insert p s hp ih =>
        rw [Finset.prod_insert hp] at hs
        rcases hr.dvd_mul.mp hs with hd | hd
        · exact ⟨p, Finset.mem_insert_self _ _, hd⟩
        · obtain ⟨q, hq, hd⟩ := ih hd
          exact ⟨q, Finset.mem_insert_of_mem hq, hd⟩
  obtain ⟨p, hp, hpd⟩ := hex n.primeFactors hfull
  exact ⟨p, hp, fun he => hexcluded p he hpd, hpd⟩

theorem valuation_twelve_thirteen_companion {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12) (h13 : n.factorization 13 = 1)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    ∃ p ∈ n.primeFactors, 103 ≤ p ^ n.factorization p ∧
      13 ∣ p ^ n.factorization p + 1 := by
  have hp13 : Nat.Prime 13 := by norm_num
  have hd13 : 13 ∣ n := by
    simpa using (hp13.pow_dvd_iff_le_factorization hn).mpr (show 1 ≤ n.factorization 13 by omega)
  have he : ∀ p ∈ ({2,3,5,7,13} : Finset ℕ), ¬13 ∣ p ^ n.factorization p + 1 := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [hval, h13, valuation_twelve_three_exponent_one hn hval hbalance,
        valuation_twelve_five_exponent_one hn hval hbalance,
        valuation_twelve_seven_exponent_one hn hval hbalance]
  obtain ⟨p, hp, hne, hpd⟩ := prime_dvd_other_contribution hp13 hd13 hbalance _ he
  simp at hne
  have hm := valuation_twelve_remaining_power_mod_three hn hval hbalance hp hne.2.1 hne.2.2.1
  have hodd : Odd (p ^ n.factorization p) := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hne.1).pow
  have hparity := Nat.odd_iff.mp hodd
  have hne25 : p ^ n.factorization p ≠ 25 := by
    intro hpow
    have hb := exactPowerBase hn hp
    rw [hpow, show (25 : ℕ).minFac = 5 by decide +kernel] at hb
    exact hne.2.2.1 hb.symm
  exact ⟨p, hp, by omega, hpd⟩

theorem valuation_twelve_nineteen_seven_companion {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12) (h19 : n.factorization 19 = 1)
    (hno13 : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≠ 13)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    ∃ p ∈ n.primeFactors, 97 ≤ p ^ n.factorization p ∧
      7 ∣ p ^ n.factorization p + 1 := by
  have h7 := valuation_twelve_seven_exponent_one hn hval hbalance
  have hp7 : Nat.Prime 7 := by norm_num
  have hd7 : 7 ∣ n := by
    simpa using (hp7.pow_dvd_iff_le_factorization hn).mpr (show 1 ≤ n.factorization 7 by omega)
  have he : ∀ p ∈ ({2,3,5,7,19} : Finset ℕ), ¬7 ∣ p ^ n.factorization p + 1 := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [hval, h19, h7, valuation_twelve_three_exponent_one hn hval hbalance,
        valuation_twelve_five_exponent_one hn hval hbalance]
  obtain ⟨p, hp, hne, hpd⟩ := prime_dvd_other_contribution hp7 hd7 hbalance _ he
  simp at hne
  have hm := valuation_twelve_remaining_power_mod_three hn hval hbalance hp hne.2.1 hne.2.2.1
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hodd : Odd (p ^ n.factorization p) := (hprime.odd_of_ne_two hne.1).pow
  have hparity := Nat.odd_iff.mp hodd
  have hne55 : p ^ n.factorization p ≠ 55 := by
    intro hpow
    have hpp : IsPrimePow 55 := ⟨p, n.factorization p, hprime.prime,
      hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp), hpow⟩
    exact (by decide +kernel : (55 : ℕ).minFac ^ Nat.log (55 : ℕ).minFac 55 ≠ 55)
      (primePower_log_test hpp)
  exact ⟨p, hp, by have := hno13 p hp; omega, hpd⟩

def searchRequired (allowed : ℕ → Bool) : ℕ → ℚ → ℕ → List ℕ → ℕ →
    List (ℕ × (ℕ → Bool)) → Bool
  | 0, prefixRatio, _, _, _, needs => decide (prefixRatio = 2) && needs.isEmpty
  | slots + 1, prefixRatio, minimum, used, budget, needs =>
      if prefixRatio = 2 then needs.isEmpty
      else if 2 < prefixRatio ∨ budget = 0 then false
      else if slots = 0 ∨ budget = 1 then
        let x := Nat.floor (prefixRatio / (2 - prefixRatio))
        allowed x && decide (minimum ≤ x ∧ x.minFac ∉ used ∧
          x.minFac ^ Nat.log x.minFac x = x ∧ oddCost x ≤ budget ∧ prefixRatio * ratio x = 2) &&
          needs.all (fun ⟨lower, test⟩ => decide (lower ≤ x) && test x)
      else
        let lower := (needs.head?.map Prod.fst).getD minimum
        let count := min slots (budget - 1)
        let ceiling := reservedCeiling prefixRatio lower count
        let start := max minimum (Nat.ceil (prefixRatio / (2 - prefixRatio)))
        (List.range' start (ceiling + 1 - start)).any fun x =>
          if allowed x = true ∧ x.minFac ∉ used ∧ x.minFac ^ Nat.log x.minFac x = x ∧
              oddCost x ≤ budget ∧
              2 ≤ prefixRatio * (ratio (max x lower) * ratio x ^ count) then
            searchRequired allowed slots (prefixRatio * ratio x) (x + 1) (x.minFac :: used)
              (budget - oddCost x) (needs.filter fun ⟨bound, test⟩ =>
                !(decide (bound ≤ x) && test x))
          else false

theorem searchRequired_complete {allowed : ℕ → Bool} (slots : ℕ)
    {prefixRatio : ℚ} (hprefix : 0 < prefixRatio)
    {minimum : ℕ} (hminimum : 2 ≤ minimum) {used xs : List ℕ}
    (hlen : xs.length ≤ slots) (hmin : ∀ x ∈ xs, minimum ≤ x)
    (hincr : xs.Pairwise (· < ·)) (hpowers : ∀ x ∈ xs, IsPrimePow x)
    (hbases : xs.Pairwise fun x y => x.minFac ≠ y.minFac)
    (hused : ∀ x ∈ xs, x.minFac ∉ used)
    (hallowed : ∀ x ∈ xs, allowed x = true)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2)
    {budget : ℕ} (hbudget : (xs.map oddCost).sum ≤ budget)
    {needs : List (ℕ × (ℕ → Bool))} (hpos : ∀ need ∈ needs, 0 < need.1)
    (hneeds : ∀ need ∈ needs, ∃ x ∈ xs, need.1 ≤ x ∧ need.2 x = true) :
    searchRequired allowed slots prefixRatio minimum used budget needs = true := by
  induction slots generalizing prefixRatio minimum used xs budget needs with
  | zero =>
      have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      have hn : needs = [] := by
        cases needs with
        | nil => rfl
        | cons need needs =>
            obtain ⟨x, hx, _⟩ := hneeds need (by simp)
            simp at hx
      simpa [searchRequired, hn] using hbalance
  | succ slots ih =>
      cases xs with
      | nil =>
          have hn : needs = [] := by
            cases needs with
            | nil => rfl
            | cons need needs =>
                obtain ⟨x, hx, _⟩ := hneeds need (by simp)
                simp at hx
          have he : prefixRatio = 2 := by simpa using hbalance
          simp [searchRequired, he, hn]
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
          have hall : ∀ y ∈ x :: xs, x ≤ y := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact le_rfl
            · exact (hlater y hy).le
          let lower := (needs.head?.map Prod.fst).getD minimum
          have hlower : 0 < lower := by
            cases needs with
            | nil => exact by simpa [lower] using (show 0 < minimum by omega)
            | cons need needs => exact hpos need (by simp)
          have hreserved : ∃ y ∈ x :: xs, lower ≤ y := by
            cases needs with
            | nil => exact ⟨x, by simp, hx⟩
            | cons need needs =>
                obtain ⟨y, hy, hle, _⟩ := hneeds need (by simp)
                exact ⟨y, hy, hle⟩
          obtain ⟨y, hy, hbound⟩ := hreserved
          let remaining := min slots (budget - 1)
          have hlenEff : (x :: xs).length ≤ remaining + 1 := by
            have he := (length_le_oddCost (x :: xs)).trans hbudget
            simp only [List.length_cons] at he hlen ⊢
            dsimp [remaining]
            omega
          have htest := reserved_cutoff_test hprefix.le xpos hall hy hbound hlenEff hbalance
          have hcap := reserved_test_le_ceiling hprefix.le hp xpos hlower
            (cutoff_test hprefix.le xpos hall hlenEff hbalance) (by simpa using htest)
          have hchoice := primePower_log_test (hpowers x (by simp))
          have hfresh := hused x (by simp)
          have hprefix' : 0 < prefixRatio * ratio x := mul_pos hprefix (by linarith)
          have hlen' : xs.length ≤ slots := by simp at hlen; omega
          have hmin' : ∀ y ∈ xs, x + 1 ≤ y := fun y hy => by have := hlater y hy; omega
          have hpow' : ∀ y ∈ xs, IsPrimePow y := fun y hy => hpowers y (by simp [hy])
          have hused' : ∀ y ∈ xs, y.minFac ∉ x.minFac :: used := fun y hy => by
            have hne := (List.pairwise_cons.mp hbases).1 y hy
            simpa [List.mem_cons, Ne.symm hne] using hused y (by simp [hy])
          have hbudgetPos : 0 < budget := by
            have he := (length_le_oddCost (x :: xs)).trans hbudget
            simp only [List.length_cons] at he
            omega
          have hno : ¬(2 < prefixRatio ∨ budget = 0) := by
            push Not
            exact ⟨hp.le, hbudgetPos.ne'⟩
          simp only [List.map_cons, List.sum_cons] at hbudget
          have hcost : oddCost x ≤ budget := by omega
          have hrestBudget : (xs.map oddCost).sum ≤ budget - oddCost x := by omega
          by_cases hlast : slots = 0 ∨ budget = 1
          · have hnil : xs = [] := List.length_eq_zero_iff.mp (by
              have hc := length_le_oddCost xs
              have hx := length_le_oddCost [x]
              simp at hx
              omega)
            subst xs
            have heq : prefixRatio * ratio x = 2 := by simpa using hbalance
            have hfloor : Nat.floor (prefixRatio / (2 - prefixRatio)) = x := by
              rw [← final_power_eq hp xpos heq, Nat.floor_natCast]
            have hallNeeds : needs.all (fun ⟨bound, test⟩ => decide (bound ≤ x) && test x) = true := by
              rw [List.all_eq_true]
              intro need hm
              obtain ⟨v, hv, hl, ht⟩ := hneeds need hm
              have hvx : v = x := by simpa using hv
              subst v
              rcases need with ⟨bound, test⟩
              simp_all
            simp [searchRequired, hp.ne, hno, hlast, hfloor, hx, hfresh, hchoice, hcost,
              heq, hallowed x (by simp), hallNeeds]
          · have hnotOver : prefixRatio * ratio x ≤ 2 := by
              have hh := mul_le_mul_of_nonneg_left htailRatio
                (show 0 ≤ prefixRatio * ratio x by positivity)
              rwa [mul_one, hbalance'] at hh
            have hxq : (0 : ℚ) < x := by exact_mod_cast xpos
            have hdiv : prefixRatio / x ≤ 2 - prefixRatio := by
              unfold ratio at hnotOver
              rw [mul_add, mul_one, mul_one_div] at hnotOver
              linarith
            have hstart : max minimum (Nat.ceil (prefixRatio / (2 - prefixRatio))) ≤ x :=
              max_le hx (Nat.ceil_le.mpr ((div_le_iff₀ (sub_pos.mpr hp)).mpr
                (by simpa [mul_comm] using (div_le_iff₀ hxq).mp hdiv)))
            simp only [searchRequired, if_neg hp.ne, if_neg hno, if_neg hlast, List.any_eq_true]
            dsimp [remaining, lower] at hcap
            refine ⟨x, List.mem_range'_1.mpr ⟨hstart, by omega⟩, ?_⟩
            have htest' : allowed x = true ∧ x.minFac ∉ used ∧ x.minFac ^ Nat.log x.minFac x = x ∧
                oddCost x ≤ budget ∧
                2 ≤ prefixRatio * (ratio (max x lower) * ratio x ^ remaining) :=
              ⟨hallowed x (by simp), hfresh, hchoice, hcost, by simpa using htest⟩
            rw [if_pos htest']
            refine ih hprefix' (by omega) hlen' hmin' (List.pairwise_cons.mp hincr).2
              hpow' (List.pairwise_cons.mp hbases).2 hused' (fun y hy => hallowed y (by simp [hy]))
              hbalance' hrestBudget (fun need hm => hpos need (List.mem_filter.mp hm).1) ?_
            intro need hm
            obtain ⟨v, hv, hl, ht⟩ := hneeds need (List.mem_filter.mp hm).1
            rcases List.mem_cons.mp hv with rfl | hv
            · rcases need with ⟨bound, test⟩
              have hbad := (List.mem_filter.mp hm).2
              change (!(decide (bound ≤ v) && test v)) = true at hbad
              change test v = true at ht
              simp [hl, ht] at hbad
            · exact ⟨v, hv, hl, ht⟩

set_option maxHeartbeats 1000000 in
theorem valuation_twelve_nineteen_thirty_seven_companion {n : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (h19 : n.factorization 19 = 1) (h37 : n.factorization 37 = 1)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    ∃ p ∈ n.primeFactors, 739 ≤ p ^ n.factorization p ∧
      37 ∣ p ^ n.factorization p + 1 := by
  have h3 := valuation_twelve_three_exponent_one hn hval hbalance
  have h5 := valuation_twelve_five_exponent_one hn hval hbalance
  have h7 := valuation_twelve_seven_exponent_one hn hval hbalance
  have hp37 : Nat.Prime 37 := by norm_num
  have hd37 : 37 ∣ n := by
    simpa using (hp37.pow_dvd_iff_le_factorization hn).mpr (show 1 ≤ n.factorization 37 by omega)
  have he : ∀ p ∈ ({2,3,5,7,19,37} : Finset ℕ), ¬37 ∣ p ^ n.factorization p + 1 := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [hval, h3, h5, h7, h19, h37]
  obtain ⟨p, hp, hne, hpd⟩ := prime_dvd_other_contribution hp37 hd37 hbalance _ he
  simp at hne
  have hm := valuation_twelve_remaining_power_mod_three hn hval hbalance hp hne.2.1 hne.2.2.1
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hodd : Odd (p ^ n.factorization p) := (hpprime.odd_of_ne_two hne.1).pow
  have hparity := Nat.odd_iff.mp hodd
  have hpow : IsPrimePow (p ^ n.factorization p) :=
    ⟨p, n.factorization p, hpprime.prime,
      hpprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp), rfl⟩
  have hne295 : p ^ n.factorization p ≠ 295 := by
    intro h
    exact (by decide +kernel : (295 : ℕ).minFac ^ Nat.log (295 : ℕ).minFac 295 ≠ 295)
      (primePower_log_test (h ▸ hpow))
  have hne517 : p ^ n.factorization p ≠ 517 := by
    intro h
    exact (by decide +kernel : (517 : ℕ).minFac ^ Nat.log (517 : ℕ).minFac 517 ≠ 517)
      (primePower_log_test (h ▸ hpow))
  have hne73 : p ^ n.factorization p ≠ 73 := by
    intro h
    have hb := exactPowerBase hn hp
    rw [h, show (73 : ℕ).minFac = 73 by decide +kernel] at hb
    subst p
    have hmem {q : ℕ} (hq : n.factorization q ≠ 0) : q ∈ n.primeFactors := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    have hsub : ({2,3,5,7,19,37,73} : Finset ℕ) ⊆ n.primeFactors := by
      intro q hq
      simp at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem (by omega)
      · exact hmem (by omega)
      · exact hmem (by omega)
      · exact hmem (by omega)
      · exact hmem (by omega)
      · exact hmem (by omega)
      · exact hp
    have hle : (∏ q ∈ ({2,3,5,7,19,37,73} : Finset ℕ), ratio (q ^ n.factorization q)) ≤
        ∏ q ∈ n.primeFactors, ratio (q ^ n.factorization q) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q _ => show 0 ≤ ratio (q ^ n.factorization q) by unfold ratio; positivity)
      (fun q _ _ => show 1 ≤ ratio (q ^ n.factorization q) by
        unfold ratio
        linarith [show 0 ≤ 1 / ((q ^ n.factorization q : ℕ) : ℚ) by positivity])
    rw [ratio_balance_of_factorization hn hbalance] at hle
    simp only [Finset.prod_insert (by decide : 2 ∉ ({3,5,7,19,37,73} : Finset ℕ)),
      Finset.prod_insert (by decide : 3 ∉ ({5,7,19,37,73} : Finset ℕ)),
      Finset.prod_insert (by decide : 5 ∉ ({7,19,37,73} : Finset ℕ)),
      Finset.prod_insert (by decide : 7 ∉ ({19,37,73} : Finset ℕ)),
      Finset.prod_insert (by decide : 19 ∉ ({37,73} : Finset ℕ)),
      Finset.prod_insert (by decide : 37 ∉ ({73} : Finset ℕ)),
      Finset.prod_singleton, hval, h3, h5, h7, h19, h37, h, pow_one] at hle
    exact (by decide +kernel : ¬ (ratio 4096 * (ratio 3 * (ratio 5 * (ratio 7 *
      (ratio 19 * (ratio 37 * ratio 73)))))) ≤ 2) hle
  refine ⟨p, hp, ?_, hpd⟩
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hpd
  have hk19 : k ≤ 19 := by omega
  have hkmod : k % 6 = 2 := by omega
  have hkcases : k = 2 ∨ k = 8 ∨ k = 14 := by omega
  rcases hkcases with hk2 | hk8 | hk14 <;> omega

theorem valuation_twelve_no_exact_ninety_seven {n p : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12)
    (hbalance : (∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1)) = 2 * n)
    (hp : p ∈ n.primeFactors) : p ^ n.factorization p ≠ 97 := by
  intro he
  have hd := Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q + 1) hp
  rw [hbalance, he] at hd
  have hp7 : Nat.Prime 7 := by norm_num
  have hv := (hp7.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp
    ((by decide : (7 : ℕ)^2 ∣ 97 + 1).trans hd)
  norm_num [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn,
    valuation_twelve_seven_exponent_one hn hval hbalance,
    show (2 : ℕ).factorization 7 = 0 by decide +kernel] at hv

theorem valuation_twelve_nineteen_no_exact_one_hundred_nine {n p : ℕ} (hn : n ≠ 0)
    (hval : n.factorization 2 = 12) (h19 : n.factorization 19 = 1)
    (hbalance : (∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1)) = 2 * n)
    (hp : p ∈ n.primeFactors) : p ^ n.factorization p ≠ 109 := by
  intro he
  have hne : p ≠ 19 := by
    intro h
    subst p
    norm_num [h19] at he
  have hp19 : 19 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [h19]
  have hsub : ({19,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact hp19
    · exact hp
  let f := fun q => q ^ n.factorization q + 1
  have hd := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [Finset.prod_pair hne.symm, hbalance] at hd
  have hd' : 20 * 110 ∣ 2 * n := by simpa [f, h19, he] using hd
  have hp5 : Nat.Prime 5 := by norm_num
  have hv := (hp5.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp
    ((by decide : (5 : ℕ)^2 ∣ 20 * 110).trans hd')
  norm_num [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn,
    valuation_twelve_five_exponent_one hn hval hbalance,
    show (2 : ℕ).factorization 5 = 0 by decide +kernel] at hv

theorem valuation_twelve_one_hundred_twenty_one_forces_sixty_one {n p : ℕ} (hn : n ≠ 0)
    (hbalance : (∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1)) = 2 * n)
    (hp : p ∈ n.primeFactors) (he : p ^ n.factorization p = 121) :
    61 ∈ n.primeFactors := by
  have hd := Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q + 1) hp
  rw [hbalance, he] at hd
  have hp61 : Nat.Prime 61 := by norm_num
  have hdiv := (by decide : 61 ∣ 121 + 1).trans hd
  have hd61 : 61 ∣ n := (hp61.dvd_mul.mp hdiv).resolve_left (by decide)
  exact Nat.mem_primeFactors.mpr ⟨hp61, hd61, hn⟩

private def thirtySevenRemaining (n : ℕ) : Finset ℕ :=
  n.primeFactors \ {2,3,5,7,19,37}

private def thirtySevenNeeds : List (ℕ × (ℕ → Bool)) :=
  [(739, fun x => (x + 1) % 37 == 0), (289, fun x => x.minFac == 17),
    (241, fun x => x.minFac == 241), (97, fun x => (x + 1) % 7 == 0)]

private theorem valuation_twelve_nineteen_thirty_seven_search {n : ℕ}
    (hn : n ≠ 0) (hval : n.factorization 2 = 12)
    (h19 : n.factorization 19 = 1) (h37 : n.factorization 37 = 1)
    (hno13 : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≠ 13)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
    {allowed : ℕ → Bool}
    (hallowed : ∀ p ∈ thirtySevenRemaining n, allowed (p ^ n.factorization p) = true)
    (hminimum : ∀ p ∈ thirtySevenRemaining n, 38 ≤ p ^ n.factorization p)
    (extra : List (ℕ × (ℕ → Bool)))
    (hextraPos : ∀ need ∈ extra, 0 < need.1)
    (hextra : ∀ need ∈ extra, ∃ p ∈ thirtySevenRemaining n,
      need.1 ≤ p ^ n.factorization p ∧ need.2 (p ^ n.factorization p) = true) :
    searchRequired allowed 7 (ratio 4096 * ratio 3 * ratio 5 * ratio 7 * ratio 19 * ratio 37)
      38 [37,19,7,5,3,2] 4 (extra ++ thirtySevenNeeds) = true := by
  let primes := thirtySevenRemaining n
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  let xs := powers.sort
  let seed : Finset ℕ := {2,3,5,7,19,37}
  have h3 := valuation_twelve_three_exponent_one hn hval hbalance
  have h5 := valuation_twelve_five_exponent_one hn hval hbalance
  have h7 := valuation_twelve_seven_exponent_one hn hval hbalance
  have hmem {q : ℕ} (hq : n.factorization q ≠ 0) : q ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hseedSub : seed ⊆ n.primeFactors := by
    intro q hq
    simp [seed] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> apply hmem <;> omega
  have hsub : primes ⊆ n.primeFactors := Finset.sdiff_subset
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsub
  have hslots : primes.card ≤ 7 := by
    have hc : (n.primeFactors.erase 2).card ≤ 12 := by
      simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn (by omega) (by omega) hbalance
    have hcard := Finset.card_erase_of_mem (hmem (q := 2) (by omega))
    have hsize := Finset.card_sdiff_of_subset hseedSub
    have hsix : seed.card = 6 := by decide
    change (n.primeFactors \ seed).card ≤ 7
    omega
  have hused : ∀ p ∈ primes, p ∉ ([37,19,7,5,3,2] : List ℕ) := by
    intro p hp
    have he := (Finset.mem_sdiff.mp hp).2
    simpa [seed, or_comm, or_left_comm, or_assoc] using he
  have hs : (ratio 4096 * ratio 3 * ratio 5 * ratio 7 * ratio 19 * ratio 37) *
      (∏ p ∈ primes, ratio (power p)) = 2 := by
    have he := ratio_balance_of_factorization hn hbalance
    rw [← Finset.prod_sdiff hseedSub] at he
    simpa [seed, power, primes, thirtySevenRemaining, Finset.prod_insert, hval, h3, h5, h7,
      h19, h37, mul_assoc, mul_comm, mul_left_comm] using he
  have hbudget : (xs.map oddCost).sum ≤ 4 := by
    let f := fun p : ℕ => power p + 1
    have hd : 2 ^ (∑ p ∈ primes, oddCost (power p)) ∣ ∏ p ∈ primes, f p := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hp2 := (Finset.mem_sdiff.mp hp).2
      have hne2 : p ≠ 2 := by
        intro he
        subst p
        exact hp2 (by decide)
      exact two_pow_oddCost_dvd ((Nat.prime_of_mem_primeFactors (hsub hp)).odd_of_ne_two hne2).pow
    have hseedDvd : 2 ^ 9 ∣ ∏ p ∈ seed, f p := by
      norm_num [seed, f, power, Finset.prod_insert, hval, h3, h5, h7, h19, h37]
    have hfull := mul_dvd_mul hd hseedDvd
    rw [← pow_add] at hfull
    change 2 ^ ((∑ p ∈ primes, oddCost (power p)) + 9) ∣
      (∏ p ∈ n.primeFactors \ seed, f p) * ∏ p ∈ seed, f p at hfull
    rw [Finset.prod_sdiff hseedSub] at hfull
    change 2 ^ ((∑ p ∈ primes, oddCost (power p)) + 9) ∣
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) at hfull
    rw [hbalance] at hfull
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hfull
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hval] at hv
    change (powers.sort.map oddCost).sum ≤ 4
    rw [← List.sum_toFinset oddCost (Finset.sort_nodup powers _), Finset.sort_toFinset,
      Finset.sum_image hinj]
    omega
  have hpowerMem (p : ℕ) (hp : p ∈ primes) : power p ∈ xs :=
    (powers.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hlo : ∀ need ∈ extra ++ thirtySevenNeeds, 0 < need.1 := by
    intro need hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hextraPos need hm
    · simp [thirtySevenNeeds] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide
  have hneeds : ∀ need ∈ extra ++ thirtySevenNeeds, ∃ x ∈ xs, need.1 ≤ x ∧ need.2 x = true := by
    intro need hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨p, hp, hl, ht⟩ := hextra need hm
      exact ⟨power p, hpowerMem p hp, hl, ht⟩
    simp [thirtySevenNeeds] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · obtain ⟨p, hp, hl, hd⟩ := valuation_twelve_nineteen_thirty_seven_companion hn hval h19 h37 hbalance
      have hp' : p ∈ primes := by
        refine Finset.mem_sdiff.mpr ⟨hp, ?_⟩
        intro he
        simp at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num [hval, h3, h5, h7, h19, h37] at hl
        all_goals norm_num [hval] at hd
      exact ⟨power p, hpowerMem p hp', hl, by simpa [power, Nat.dvd_iff_mod_eq_zero] using hd⟩
    · have hp := (Finset.mem_erase.mp (valuation_twelve_forced_primes hn hval hbalance).1).2
      have hp' : 17 ∈ primes := Finset.mem_sdiff.mpr ⟨hp, by decide⟩
      exact ⟨power 17, hpowerMem 17 hp',
        pow_le_pow_right₀ (by decide : 1 ≤ (17 : ℕ))
          (valuation_twelve_seventeen_repeats hn hval hbalance),
        by simp [power, exactPowerBase hn hp]⟩
    · have hp := (Finset.mem_erase.mp (valuation_twelve_forced_primes hn hval hbalance).2).2
      have hp' : 241 ∈ primes := Finset.mem_sdiff.mpr ⟨hp, by decide⟩
      exact ⟨power 241, hpowerMem 241 hp', Nat.le_self_pow
        ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
          (Nat.dvd_of_mem_primeFactors hp)).ne' _, by simp [power, exactPowerBase hn hp]⟩
    · obtain ⟨p, hp, hl, hd⟩ := valuation_twelve_nineteen_seven_companion hn hval h19 hno13 hbalance
      have hp' : p ∈ primes := by
        refine Finset.mem_sdiff.mpr ⟨hp, ?_⟩
        intro he
        simp at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num [hval, h3, h5, h7, h19, h37] at hl
        all_goals norm_num [hval] at hd
      exact ⟨power p, hpowerMem p hp', hl, by simpa [power, Nat.dvd_iff_mod_eq_zero] using hd⟩
  refine sortedPowerSubset_apply hn hsub hminimum hused hslots hs
    (conclusion := fun ys => ys = xs → searchRequired allowed 7
      (ratio 4096 * ratio 3 * ratio 5 * ratio 7 * ratio 19 * ratio 37)
      38 [37,19,7,5,3,2] 4 (extra ++ thirtySevenNeeds) = true) ?_ rfl
  intro ys hlen hmin hincr hpowers hbases hused' hbalance' he
  subst ys
  refine searchRequired_complete 7 (by norm_num [ratio]) (by decide : 2 ≤ 38)
    hlen hmin hincr hpowers hbases hused' ?_ hbalance' hbudget hlo hneeds
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
  exact hallowed p hp

private theorem unused_prime_contribution {n r p q : ℕ} (hn : n ≠ 0)
    (hr : Nat.Prime r) (hr2 : ¬r ∣ 2) (hrn : n.factorization r = 1)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : q ≠ p)
    (hd : r ∣ q ^ n.factorization q + 1)
    (hbalance : (∏ x ∈ n.primeFactors, (x ^ n.factorization x + 1)) = 2 * n) :
    ¬r ∣ p ^ n.factorization p + 1 := by
  intro hp'
  have hsub : ({q,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact hq
    · exact hp
  let f := fun x => x ^ n.factorization x + 1
  have hpair := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [Finset.prod_pair hne, hbalance] at hpair
  have hprod := (mul_dvd_mul hd hp').trans hpair
  rw [← pow_two] at hprod
  have hv := (hr.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hprod
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hr2, hrn] at hv
  omega

private def thirtySevenAllowed (x : ℕ) : Bool :=
  x % 3 == 1 && (x + 1) % 5 != 0 && (x + 1) % 19 != 0 && x != 97

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem thirtySeven_without_121 :
    searchRequired (fun x => thirtySevenAllowed x && x != 121) 7
      (ratio 4096 * ratio 3 * ratio 5 * ratio 7 * ratio 19 * ratio 37)
      38 [37,19,7,5,3,2] 4 thirtySevenNeeds = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem thirtySeven_with_61 :
    searchRequired thirtySevenAllowed 7
      (ratio 4096 * ratio 3 * ratio 5 * ratio 7 * ratio 19 * ratio 37)
      38 [37,19,7,5,3,2] 4 ((3721, fun x => x.minFac == 61) :: thirtySevenNeeds) = false := by
  decide +kernel

theorem valuation_twelve_nineteen_thirty_seven_closed {n : ℕ}
    (hn : n ≠ 0) (hval : n.factorization 2 = 12)
    (h19 : n.factorization 19 = 1) (h37 : n.factorization 37 = 1)
    (hno13 : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≠ 13)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
    (hminimum : ∀ p ∈ thirtySevenRemaining n, 88 ≤ p ^ n.factorization p) : False := by
  have hmem {q : ℕ} (hq : n.factorization q ≠ 0) : q ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hallowed : ∀ p ∈ thirtySevenRemaining n, thirtySevenAllowed (p ^ n.factorization p) = true := by
    intro p hp
    obtain ⟨hpmem, hpne⟩ := Finset.mem_sdiff.mp hp
    simp at hpne
    have hm := valuation_twelve_remaining_power_mod_three hn hval hbalance hpmem hpne.2.1 hpne.2.2.1
    have hne97 := valuation_twelve_no_exact_ninety_seven hn hval hbalance hpmem
    have hd5 := unused_prime_contribution hn (by norm_num : Nat.Prime 5) (by decide)
      (valuation_twelve_five_exponent_one hn hval hbalance) hpmem (hmem (q := 19) (by omega))
      (fun he => hpne.2.2.2.2.1 he.symm) (by norm_num [h19]) hbalance
    have hd19 := unused_prime_contribution hn (by norm_num : Nat.Prime 19) (by decide)
      h19 hpmem (hmem (q := 37) (by omega)) (fun he => hpne.2.2.2.2.2 he.symm) (by norm_num [h37]) hbalance
    simp [thirtySevenAllowed, hm, hne97, Nat.dvd_iff_mod_eq_zero] at hd5 hd19 ⊢
    exact ⟨hd5, hd19⟩
  have hmin38 : ∀ p ∈ thirtySevenRemaining n, 38 ≤ p ^ n.factorization p :=
    fun p hp => (by decide : 38 ≤ 88).trans (hminimum p hp)
  by_cases hex : ∃ p ∈ thirtySevenRemaining n, p ^ n.factorization p = 121
  · obtain ⟨p, hp, he⟩ := hex
    have hp61 := valuation_twelve_one_hundred_twenty_one_forces_sixty_one hn hbalance
      (Finset.mem_sdiff.mp hp).1 he
    have hp61' : 61 ∈ thirtySevenRemaining n := Finset.mem_sdiff.mpr ⟨hp61, by decide⟩
    have hprime61 : Nat.Prime 61 := by norm_num
    have hpos := hprime61.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp61)
    have hlarge := hminimum 61 hp61'
    have h61 : 2 ≤ n.factorization 61 := by
      by_contra! hsmall
      have he : n.factorization 61 = 1 := by omega
      norm_num [he] at hlarge
    have he := valuation_twelve_nineteen_thirty_seven_search hn hval h19 h37 hno13 hbalance
      hallowed hmin38 [(3721, fun x => x.minFac == 61)] (by simp)
      (by
        intro need hm
        simp at hm
        subst need
        exact ⟨61, hp61', pow_le_pow_right₀ (by decide : 1 ≤ (61 : ℕ)) h61,
          by simp [exactPowerBase hn hp61]⟩)
    exact Bool.noConfusion (thirtySeven_with_61.symm.trans he)
  · have he := valuation_twelve_nineteen_thirty_seven_search hn hval h19 h37 hno13 hbalance
      (allowed := fun x => thirtySevenAllowed x && x != 121)
      (by
        intro p hp
        have hne : p ^ n.factorization p ≠ 121 := fun he => hex ⟨p, hp, he⟩
        simp [hallowed p hp, hne])
      hmin38 [] (by simp) (by simp)
    exact Bool.noConfusion (thirtySeven_without_121.symm.trans he)

theorem valuation_twelve_nineteen_thirty_seven_impossible {n : ℕ}
    (hn : n ≠ 0) (hval : n.factorization 2 = 12)
    (h19 : n.factorization 19 = 1) (h37 : n.factorization 37 = 1)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) : False := by
  let seed : Finset ℕ := {2,3,5,7,19,37}
  have h3 := valuation_twelve_three_exponent_one hn hval hbalance
  have h5 := valuation_twelve_five_exponent_one hn hval hbalance
  have h7 := valuation_twelve_seven_exponent_one hn hval hbalance
  have hseed : seed ⊆ n.primeFactors := by
    intro q hq
    simp [seed] at hq
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hmin : ∀ p ∈ thirtySevenRemaining n, 88 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hpmem, hpne⟩ := Finset.mem_sdiff.mp hp
    by_contra! hsmall
    have hsub : insert p seed ⊆ n.primeFactors := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpmem
      · exact hseed hq
    have hle : (∏ q ∈ insert p seed, ratio (q ^ n.factorization q)) ≤
        ∏ q ∈ n.primeFactors, ratio (q ^ n.factorization q) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun q _ => show 0 ≤ ratio (q ^ n.factorization q) by unfold ratio; positivity)
        (fun q _ _ => show 1 ≤ ratio (q ^ n.factorization q) by
          unfold ratio
          linarith [show 0 ≤ 1 / ((q ^ n.factorization q : ℕ) : ℚ) by positivity])
    have hseedProduct : (∏ q ∈ seed, ratio (q ^ n.factorization q)) = (4097 : ℚ) / 2072 := by
      simp only [seed, Finset.prod_insert (by decide : 2 ∉ ({3,5,7,19,37} : Finset ℕ)),
        Finset.prod_insert (by decide : 3 ∉ ({5,7,19,37} : Finset ℕ)),
        Finset.prod_insert (by decide : 5 ∉ ({7,19,37} : Finset ℕ)),
        Finset.prod_insert (by decide : 7 ∉ ({19,37} : Finset ℕ)),
        Finset.prod_insert (by decide : 19 ∉ ({37} : Finset ℕ)),
        Finset.prod_singleton, hval, h3, h5, h7, h19, h37, pow_one]
      decide +kernel
    rw [Finset.prod_insert (show p ∉ seed from hpne), hseedProduct,
      ratio_balance_of_factorization hn hbalance] at hle
    have hratio := ratio_le_of_le
      ((Nat.prime_of_mem_primeFactors hpmem).pos.trans_le
        (Nat.le_self_pow ((Nat.prime_of_mem_primeFactors hpmem).factorization_pos_of_dvd
          hn (Nat.dvd_of_mem_primeFactors hpmem)).ne' p))
      (show p ^ n.factorization p ≤ 87 by omega)
    have hbad := (mul_le_mul_of_nonneg_right hratio (by norm_num : 0 ≤ (4097 : ℚ) / 2072)).trans hle
    norm_num [ratio] at hbad
  have hno13 : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≠ 13 := by
    intro p hp he
    have hb := exactPowerBase hn hp
    rw [he, show (13 : ℕ).minFac = 13 by decide +kernel] at hb
    subst p
    have hlarge := hmin 13 (Finset.mem_sdiff.mpr ⟨hp, by decide⟩)
    rw [he] at hlarge
    omega
  exact valuation_twelve_nineteen_thirty_seven_closed hn hval h19 h37 hno13 hbalance hmin

private def nineteenRemaining (n : ℕ) : Finset ℕ :=
  n.primeFactors \ {2,3,5,7,19}

private def nineteenNeeds : List (ℕ × (ℕ → Bool)) :=
  [(289, fun x => x.minFac == 17), (241, fun x => x.minFac == 241),
    (97, fun x => (x + 1) % 7 == 0), (37, fun x => (x + 1) % 19 == 0)]

private theorem valuation_twelve_nineteen_search {n : ℕ}
    (hn : n ≠ 0) (hval : n.factorization 2 = 12)
    (h19 : n.factorization 19 = 1)
    (hno13 : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≠ 13)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
    {allowed : ℕ → Bool}
    (hallowed : ∀ p ∈ nineteenRemaining n, allowed (p ^ n.factorization p) = true)
    (hminimum : ∀ p ∈ nineteenRemaining n, 20 ≤ p ^ n.factorization p)
    (extra : List (ℕ × (ℕ → Bool)))
    (hextraPos : ∀ need ∈ extra, 0 < need.1)
    (hextra : ∀ need ∈ extra, ∃ p ∈ nineteenRemaining n,
      need.1 ≤ p ^ n.factorization p ∧ need.2 (p ^ n.factorization p) = true) :
    searchRequired allowed 8 (ratio 4096 * ratio 3 * ratio 5 * ratio 7 * ratio 19)
      20 [19,7,5,3,2] 5 (extra ++ nineteenNeeds) = true := by
  let primes := nineteenRemaining n
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := primes.image power
  let xs := powers.sort
  let seed : Finset ℕ := {2,3,5,7,19}
  have h3 := valuation_twelve_three_exponent_one hn hval hbalance
  have h5 := valuation_twelve_five_exponent_one hn hval hbalance
  have h7 := valuation_twelve_seven_exponent_one hn hval hbalance
  have hmem {q : ℕ} (hq : n.factorization q ≠ 0) : q ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hseedSub : seed ⊆ n.primeFactors := by
    intro q hq
    simp [seed] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> apply hmem <;> omega
  have hsub : primes ⊆ n.primeFactors := Finset.sdiff_subset
  have hinj : Set.InjOn power primes := (exactPowerInjective hn).mono hsub
  have hslots : primes.card ≤ 8 := by
    have hc : (n.primeFactors.erase 2).card ≤ 12 := by
      simpa [hval] using odd_support_card_le_of_valuation_six_to_twelve hn (by omega) (by omega) hbalance
    have hcard := Finset.card_erase_of_mem (hmem (q := 2) (by omega))
    have hsize := Finset.card_sdiff_of_subset hseedSub
    have hfive : seed.card = 5 := by decide
    change (n.primeFactors \ seed).card ≤ 8
    omega
  have hused : ∀ p ∈ primes, p ∉ ([19,7,5,3,2] : List ℕ) := by
    intro p hp
    have he := (Finset.mem_sdiff.mp hp).2
    simpa [seed, or_comm, or_left_comm, or_assoc] using he
  have hs : (ratio 4096 * ratio 3 * ratio 5 * ratio 7 * ratio 19) *
      (∏ p ∈ primes, ratio (power p)) = 2 := by
    have he := ratio_balance_of_factorization hn hbalance
    rw [← Finset.prod_sdiff hseedSub] at he
    simpa [seed, power, primes, nineteenRemaining, Finset.prod_insert, hval, h3, h5, h7,
      h19, mul_assoc, mul_comm, mul_left_comm] using he
  have hbudget : (xs.map oddCost).sum ≤ 5 := by
    let f := fun p : ℕ => power p + 1
    have hd : 2 ^ (∑ p ∈ primes, oddCost (power p)) ∣ ∏ p ∈ primes, f p := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hp2 := (Finset.mem_sdiff.mp hp).2
      have hne2 : p ≠ 2 := by
        intro he
        subst p
        exact hp2 (by decide)
      exact two_pow_oddCost_dvd ((Nat.prime_of_mem_primeFactors (hsub hp)).odd_of_ne_two hne2).pow
    have hseedDvd : 2 ^ 8 ∣ ∏ p ∈ seed, f p := by
      norm_num [seed, f, power, Finset.prod_insert, hval, h3, h5, h7, h19]
    have hfull := mul_dvd_mul hd hseedDvd
    rw [← pow_add] at hfull
    change 2 ^ ((∑ p ∈ primes, oddCost (power p)) + 8) ∣
      (∏ p ∈ n.primeFactors \ seed, f p) * ∏ p ∈ seed, f p at hfull
    rw [Finset.prod_sdiff hseedSub] at hfull
    change 2 ^ ((∑ p ∈ primes, oddCost (power p)) + 8) ∣
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) at hfull
    rw [hbalance] at hfull
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hfull
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hval] at hv
    change (powers.sort.map oddCost).sum ≤ 5
    rw [← List.sum_toFinset oddCost (Finset.sort_nodup powers _), Finset.sort_toFinset,
      Finset.sum_image hinj]
    omega
  have hpowerMem (p : ℕ) (hp : p ∈ primes) : power p ∈ xs :=
    (powers.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hlo : ∀ need ∈ extra ++ nineteenNeeds, 0 < need.1 := by
    intro need hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hextraPos need hm
    · simp [nineteenNeeds] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide
  have hneeds : ∀ need ∈ extra ++ nineteenNeeds, ∃ x ∈ xs, need.1 ≤ x ∧ need.2 x = true := by
    intro need hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨p, hp, hl, ht⟩ := hextra need hm
      exact ⟨power p, hpowerMem p hp, hl, ht⟩
    simp [nineteenNeeds] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · have hp := (Finset.mem_erase.mp (valuation_twelve_forced_primes hn hval hbalance).1).2
      have hp' : 17 ∈ primes := Finset.mem_sdiff.mpr ⟨hp, by decide⟩
      exact ⟨power 17, hpowerMem 17 hp',
        pow_le_pow_right₀ (by decide : 1 ≤ (17 : ℕ))
          (valuation_twelve_seventeen_repeats hn hval hbalance),
        by simp [power, exactPowerBase hn hp]⟩
    · have hp := (Finset.mem_erase.mp (valuation_twelve_forced_primes hn hval hbalance).2).2
      have hp' : 241 ∈ primes := Finset.mem_sdiff.mpr ⟨hp, by decide⟩
      exact ⟨power 241, hpowerMem 241 hp', Nat.le_self_pow
        ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
          (Nat.dvd_of_mem_primeFactors hp)).ne' _, by simp [power, exactPowerBase hn hp]⟩
    · obtain ⟨p, hp, hl, hd⟩ := valuation_twelve_nineteen_seven_companion hn hval h19 hno13 hbalance
      have hp' : p ∈ primes := by
        refine Finset.mem_sdiff.mpr ⟨hp, ?_⟩
        intro he
        simp at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          norm_num [hval, h3, h5, h7, h19] at hl
        all_goals norm_num [hval] at hd
      exact ⟨power p, hpowerMem p hp', hl, by simpa [power, Nat.dvd_iff_mod_eq_zero] using hd⟩
    · have hp19 : Nat.Prime 19 := by norm_num
      have hd19 : 19 ∣ n := by
        simpa using (hp19.pow_dvd_iff_le_factorization hn).mpr (show 1 ≤ n.factorization 19 by omega)
      have hexcluded : ∀ p ∈ seed, ¬19 ∣ p ^ n.factorization p + 1 := by
        intro p hp
        simp [seed] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;>
          norm_num [hval, h3, h5, h7, h19]
      obtain ⟨p, hp, hne, hd⟩ := prime_dvd_other_contribution hp19 hd19 hbalance seed hexcluded
      have hp' : p ∈ primes := Finset.mem_sdiff.mpr ⟨hp, hne⟩
      simp [seed] at hne
      have hm := valuation_twelve_remaining_power_mod_three hn hval hbalance hp hne.2.1 hne.2.2.1
      have hodd : Odd (power p) := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hne.1).pow
      have hparity := Nat.odd_iff.mp hodd
      change 19 ∣ power p + 1 at hd
      change power p % 3 = 1 at hm
      exact ⟨power p, hpowerMem p hp', by omega,
        by simpa [Nat.dvd_iff_mod_eq_zero] using hd⟩
  refine sortedPowerSubset_apply hn hsub hminimum hused hslots hs
    (conclusion := fun ys => ys = xs → searchRequired allowed 8
      (ratio 4096 * ratio 3 * ratio 5 * ratio 7 * ratio 19)
      20 [19,7,5,3,2] 5 (extra ++ nineteenNeeds) = true) ?_ rfl
  intro ys hlen hmin hincr hpowers hbases hused' hbalance' he
  subst ys
  refine searchRequired_complete 8 (by norm_num [ratio]) (by decide : 2 ≤ 20)
    hlen hmin hincr hpowers hbases hused' ?_ hbalance' hbudget hlo hneeds
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
  exact hallowed p hp

private def nineteenAllowed (x : ℕ) : Bool :=
  x % 3 == 1 && x != 37 && (x + 1) % 5 != 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nineteen_without_37 :
    searchRequired nineteenAllowed 8 (ratio 4096 * ratio 3 * ratio 5 * ratio 7 * ratio 19)
      20 [19,7,5,3,2] 5 nineteenNeeds = false := by decide +kernel

theorem valuation_twelve_nineteen_impossible {n : ℕ}
    (hn : n ≠ 0) (hval : n.factorization 2 = 12) (h19 : n.factorization 19 = 1)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) : False := by
  let seed : Finset ℕ := {2,3,5,7,19}
  have h3 := valuation_twelve_three_exponent_one hn hval hbalance
  have h5 := valuation_twelve_five_exponent_one hn hval hbalance
  have h7 := valuation_twelve_seven_exponent_one hn hval hbalance
  have hmem {q : ℕ} (hq : n.factorization q ≠ 0) : q ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hseed : seed ⊆ n.primeFactors := by
    intro q hq
    simp [seed] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> apply hmem <;> omega
  by_cases he37 : n.factorization 37 = 1
  · exact valuation_twelve_nineteen_thirty_seven_impossible hn hval h19 he37 hbalance
  have hno13 : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≠ 13 := by
    intro p hp he
    have hb := exactPowerBase hn hp
    rw [he, show (13 : ℕ).minFac = 13 by decide +kernel] at hb
    subst p
    have hsub : insert 13 seed ⊆ n.primeFactors := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hp
      · exact hseed hq
    have hle : (∏ q ∈ insert 13 seed, ratio (q ^ n.factorization q)) ≤
        ∏ q ∈ n.primeFactors, ratio (q ^ n.factorization q) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun q _ => show 0 ≤ ratio (q ^ n.factorization q) by unfold ratio; positivity)
        (fun q _ _ => show 1 ≤ ratio (q ^ n.factorization q) by
          unfold ratio
          linarith [show 0 ≤ 1 / ((q ^ n.factorization q : ℕ) : ℚ) by positivity])
    rw [ratio_balance_of_factorization hn hbalance] at hle
    simp only [seed, Finset.prod_insert (by decide : 13 ∉ ({2,3,5,7,19} : Finset ℕ)),
      Finset.prod_insert (by decide : 2 ∉ ({3,5,7,19} : Finset ℕ)),
      Finset.prod_insert (by decide : 3 ∉ ({5,7,19} : Finset ℕ)),
      Finset.prod_insert (by decide : 5 ∉ ({7,19} : Finset ℕ)),
      Finset.prod_insert (by decide : 7 ∉ ({19} : Finset ℕ)),
      Finset.prod_singleton, hval, h3, h5, h7, h19, he, pow_one] at hle
    exact (by decide +kernel : ¬ (ratio 13 * (ratio 4096 * (ratio 3 *
      (ratio 5 * (ratio 7 * ratio 19))))) ≤ 2) hle
  have hmin : ∀ p ∈ nineteenRemaining n, 20 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hpmem, hpne⟩ := Finset.mem_sdiff.mp hp
    simp at hpne
    have hm := valuation_twelve_remaining_power_mod_three hn hval hbalance hpmem hpne.2.1 hpne.2.2.1
    have hodd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hpmem).odd_of_ne_two hpne.1).pow
    have hparity := Nat.odd_iff.mp hodd
    have hpos := (Nat.prime_of_mem_primeFactors hpmem).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hpmem)
    have htwo := (Nat.prime_of_mem_primeFactors hpmem).two_le.trans (Nat.le_self_pow hpos.ne' p)
    by_contra! hsmall
    have he : p ^ n.factorization p = 7 ∨ p ^ n.factorization p = 13 ∨
        p ^ n.factorization p = 19 := by omega
    have hb := exactPowerBase hn hpmem
    rcases he with he | he | he
    · rw [he, show (7 : ℕ).minFac = 7 by decide +kernel] at hb
      exact hpne.2.2.2.1 hb.symm
    · exact hno13 p hpmem he
    · rw [he, show (19 : ℕ).minFac = 19 by decide +kernel] at hb
      exact hpne.2.2.2.2 hb.symm
  have hallowed : ∀ p ∈ nineteenRemaining n, nineteenAllowed (p ^ n.factorization p) = true := by
    intro p hp
    obtain ⟨hpmem, hpne⟩ := Finset.mem_sdiff.mp hp
    simp at hpne
    have hm := valuation_twelve_remaining_power_mod_three hn hval hbalance hpmem hpne.2.1 hpne.2.2.1
    have hn37 : p ^ n.factorization p ≠ 37 := by
      intro he
      have hb := exactPowerBase hn hpmem
      rw [he, show (37 : ℕ).minFac = 37 by decide +kernel] at hb
      subst p
      exact he37 (Nat.pow_right_injective (by decide : 2 ≤ 37)
        (show (37 : ℕ)^n.factorization 37 = 37^1 from he))
    have hd5 := unused_prime_contribution hn (by norm_num : Nat.Prime 5) (by decide)
      h5 hpmem (hmem (q := 19) (by omega)) (fun he => hpne.2.2.2.2 he.symm)
      (by norm_num [h19]) hbalance
    simpa [nineteenAllowed, hm, hn37, Nat.dvd_iff_mod_eq_zero] using hd5
  have he := valuation_twelve_nineteen_search hn hval h19 hno13 hbalance
    hallowed hmin [] (by simp) (by simp)
  exact Bool.noConfusion (nineteen_without_37.symm.trans he)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem valuation_twelve_no_other_fourth_power :
    searchReservedWhere (fun x => x % 3 == 1 && x != 13 && x != 19) 17 289 9
      (ratio 4096 * ratio 3 * ratio 5 * ratio 7) 8 [7,5,3,2] 7 = false := by decide +kernel

theorem valuation_twelve_thirteen_exponent_one {n : ℕ}
    (hn : n ≠ 0) (hval : n.factorization 2 = 12)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    n.factorization 13 = 1 := by
  by_contra hn13
  have hn19 : n.factorization 19 ≠ 1 :=
    fun h => valuation_twelve_nineteen_impossible hn hval h hbalance
  have he := valuation_twelve_enters_final_search_where hn hval hbalance
    (allowed := fun x => x % 3 == 1 && x != 13 && x != 19) (by
      intro p hp
      obtain ⟨_, hp⟩ := Finset.mem_erase.mp hp
      obtain ⟨hne5, hp⟩ := Finset.mem_erase.mp hp
      obtain ⟨hne3, hp⟩ := Finset.mem_erase.mp hp
      have hpmem := (Finset.mem_erase.mp hp).2
      have hm := valuation_twelve_remaining_power_mod_three hn hval hbalance hpmem hne3 hne5
      have hne13 : p ^ n.factorization p ≠ 13 := by
        intro he
        have hb := exactPowerBase hn hpmem
        rw [he, show (13 : ℕ).minFac = 13 by decide +kernel] at hb
        subst p
        exact hn13 (Nat.pow_right_injective (by decide : 2 ≤ 13)
          (show (13 : ℕ)^n.factorization 13 = 13^1 from he))
      have hne19 : p ^ n.factorization p ≠ 19 := by
        intro he
        have hb := exactPowerBase hn hpmem
        rw [he, show (19 : ℕ).minFac = 19 by decide +kernel] at hb
        subst p
        exact hn19 (Nat.pow_right_injective (by decide : 2 ≤ 19)
          (show (19 : ℕ)^n.factorization 19 = 19^1 from he))
      simp [hm, hne13, hne19])
  exact Bool.noConfusion (valuation_twelve_no_other_fourth_power.symm.trans he)

end Erdos1052.PrimeSupportBound
