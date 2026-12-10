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

theorem sortedPowers_mem_search {n slots : ℕ} (hn : n ≠ 0)
    (hslots : n.primeFactors.card ≤ slots)
    (hbalance : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    sortedPowers n ∈ search slots 1 2 [] := by
  let power := fun p : ℕ => p ^ n.factorization p
  let powers := n.primeFactors.image power
  have hbase (p : ℕ) (hp : p ∈ n.primeFactors) : (power p).minFac = p :=
    exactPowerBase hn hp
  have hinj : Set.InjOn power n.primeFactors := exactPowerInjective hn
  have hpowers : ∀ x ∈ powers.sort, IsPrimePow x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
    exact ⟨p, n.factorization p, (Nat.prime_of_mem_primeFactors hp).prime,
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp), rfl⟩
  have hnodup : (powers.sort.map Nat.minFac).Nodup := by
    apply List.Nodup.map_on _ (Finset.sort_nodup powers _)
    intro x hx y hy he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ((powers.mem_sort (· ≤ ·)).mp hy)
    simpa [hbase p hp, hbase q hq] using congrArg power (by simpa [hbase p hp, hbase q hq] using he : p = q)
  have heq : ((powers.sort).map ratio).prod = 2 := by
    rw [← List.prod_toFinset ratio (Finset.sort_nodup powers _), Finset.sort_toFinset,
      Finset.prod_image hinj]
    exact ratio_balance_of_factorization hn hbalance
  change powers.sort ∈ search slots 1 2 []
  refine search_complete slots (by norm_num) (by decide) ?_ ?_ powers.sortedLT_sort.pairwise hpowers ?_
    (by simp) (by simpa using heq)
  · simpa [powers, Finset.length_sort, Finset.card_image_of_injOn hinj] using hslots
  · exact fun x hx => (hpowers x hx).two_le
  · exact List.pairwise_map.mp hnodup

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

end Erdos1052.PrimeSupportBound
