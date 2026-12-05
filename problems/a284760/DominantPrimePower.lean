import CofactorExponentPeriod
import RepeatedPrimeMoments
import AlignmentBounds
import BernoulliTable

namespace OMA.A284760

open Finset

/-- Separate the local test at a prime from the tests at its coprime
cofactor, including when the prime is smaller than the cofactor. -/
theorem quartic_zero_coprime_prime_power_iff
    (transfer : BernoulliTotientTransfer) (c p a : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a) :
    let n := c * p ^ a
    n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      cofactorExponentCheck c p a = true ∧
        (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5) ∧
        primePowerMoment p a (3 * a) ((n - 3) % (p ^ (2 * a)).totient) = 0 := by
  let n := c * p ^ a
  have hn : 7 ≤ n := hc7.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have ho : Odd n := hc.mul ((hp.odd_of_ne_two (by omega)).pow)
  have hc0 : c ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hcop := (hp.coprime_iff_not_dvd.mpr hpc).symm.pow_right a
  have hfacp : n.factorization p = a := by
    rw [Nat.factorization_mul_apply_of_coprime hcop, Nat.factorization_eq_zero_of_not_dvd hpc,
      Nat.factorization_pow_self hp, zero_add]
  have hfac (q : ℕ) (hq : q.Prime) (hne : q ≠ p) :
      n.factorization q = c.factorization q := by
    have hh : ¬ q ∣ p ^ a := fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
    rw [Nat.factorization_mul_apply_of_coprime hcop, Nat.factorization_eq_zero_of_not_dvd hh, add_zero]
  have hpn : p ∣ n := dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') c
  change n ^ 4 ∣ _ ↔ _
  let test (q b : ℕ) : Prop :=
    7 ≤ q ∧ (¬ q - 1 ∣ n - 3) ∧ (¬ q - 1 ∣ n - 5) ∧
      primePowerMoment q b (3 * b) ((n - 3) % (q ^ (2 * b)).totient) = 0
  rw [← quarticPrimePowerCheck_eq_true_iff transfer n hn ho, quarticPrimePowerCheck,
    cofactorExponentCheck_eq c p a hc7 hp.pos, cofactorPrimePowerCheck_eq_true_iff,
    cofactorPrimePowerCheck_eq_true_iff]
  change (∀ q ∈ n.primeFactors, test q (n.factorization q)) ↔
    (∀ q ∈ c.primeFactors, test q (c.factorization q)) ∧
      (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5) ∧ _
  have hpTest : test p a ↔ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5) ∧
      primePowerMoment p a (3 * a) ((n - 3) % (p ^ (2 * a)).totient) = 0 := by
    simp [test, hp7]
  constructor
  · intro h
    refine ⟨?_, hpTest.mp ((congrArg (test p) hfacp).mp (h p (hp.mem_primeFactors hpn hn0)))⟩
    intro q hq
    obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hne : q ≠ p := fun he => hpc (he ▸ hqd)
    exact (congrArg (test q) (hfac q hqprime hne)).mp
      (h q (hqprime.mem_primeFactors (dvd_mul_of_dvd_left hqd _) hn0))
  · rintro ⟨hcTest, hpLocal⟩ q hq
    obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases he : q = p
    · subst q
      exact (congrArg (test p) hfacp).mpr (hpTest.mpr hpLocal)
    · have hqc : q ∣ c := (hqprime.dvd_mul.mp hqd).resolve_right fun h =>
        he ((Nat.prime_dvd_prime_iff_eq hqprime hp).mp (hqprime.dvd_of_dvd_pow h))
      exact (congrArg (test q) (hfac q hqprime he)).mpr (hcTest q (hqprime.mem_primeFactors hqc hc0))

private theorem dominant_canonical_exponent (c p a : ℕ)
    (hc7 : 7 ≤ c) (hp : p.Prime) (hcp : c < p) (ha : 0 < a) :
    (c * p ^ a - 3) % (p ^ (2 * a)).totient = c * p ^ a - 3 := by
  have hmid : c - 1 < p ^ (a - 1) * (p - 1) := by
    have hpos : 0 < p ^ (a - 1) := pow_pos hp.pos _
    have hle := Nat.le_mul_of_pos_left (p - 1) hpos
    omega
  have he := canonical_exponent_eq_of_prime_power_mul p a c hp (by omega) ha (by omega)
  rw [Nat.mod_eq_of_lt hmid, Nat.sub_add_cancel (by omega : 1 ≤ c), Nat.mul_comm (p ^ a) c] at he
  exact he

/-- At c * p^a, the tests at primes of c use the periodic screen and the
test at p uses its exact multiplicity a. Because c < p, the exponent
n−3 already lies below the local totient at p. -/
theorem quartic_zero_dominant_prime_power_iff
    (transfer : BernoulliTotientTransfer) (c p a : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hcp : c < p) (ha : 0 < a) :
    (c * p ^ a) ^ 4 ∣ (∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2)) ↔
      cofactorExponentCheck c p a = true ∧
        primePowerMoment p a (3 * a) (c * p ^ a - 3) = 0 := by
  let n := c * p ^ a
  have hn : 7 ≤ n := hc7.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have hp7 : 7 ≤ p := by omega
  have hpc : ¬ p ∣ c := fun h => (not_le_of_gt hcp) (Nat.le_of_dvd (by omega) h)
  have hk : (n - 3) % (p ^ (2 * a)).totient = n - 3 :=
    dominant_canonical_exponent c p a hc7 hp hcp ha
  have hmod : n ≡ c [MOD p - 1] := by
    have hbase : p ≡ 1 [MOD p - 1] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr (dvd_refl _)).symm
    simpa only [one_pow, mul_one] using (hbase.pow a).mul_left c
  have hnon (k : ℕ) (hk3 : 3 ≤ k) (hk5 : k ≤ 5) : ¬ p - 1 ∣ n - k := by
    intro h
    have hs := hmod.sub (by omega : k ≤ n) (by omega : k ≤ c) (Nat.ModEq.refl k)
    have hd := Nat.modEq_zero_iff_dvd.mp (hs.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
    have hle := Nat.le_of_dvd (by omega : 0 < c - k) hd
    omega
  change n ^ 4 ∣ _ ↔ cofactorExponentCheck c p a = true ∧
    primePowerMoment p a (3 * a) (n - 3) = 0
  have h := quartic_zero_coprime_prime_power_iff transfer c p a hc7 hc hp hp7 hpc ha
  dsimp only at h
  rw [h]
  change _ ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5) ∧
    primePowerMoment p a (3 * a) ((n - 3) % (p ^ (2 * a)).totient) = 0 ↔ _
  rw [hk]
  simp [hnon 3 le_rfl (by decide), hnon 5 (by decide) le_rfl]

private theorem not_quartic_zero_coprime_of_cofactor_cycle_eq
    (transfer : BernoulliTotientTransfer) (c p a start period : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a) (hperiod : 0 < period)
    (hcycle : start ≤ a →
      cofactorExponentCheck c p a = cofactorExponentCheck c p (start + (a - start) % period))
    (hscreen : ∀ i : Fin (start + period), cofactorExponentCheck c p i.val = false) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  have htrue := ((quartic_zero_coprime_prime_power_iff transfer c p a hc7 hc hp hp7 hpc ha).mp hz).1
  by_cases hlt : a < start
  · exact Bool.noConfusion ((hscreen ⟨a, by omega⟩).symm.trans htrue)
  · rw [hcycle (by omega)] at htrue
    have hr := Nat.mod_lt (a - start) hperiod
    exact Bool.noConfusion ((hscreen ⟨start + (a - start) % period, by omega⟩).symm.trans htrue)

/-- Test the finite prefix and one cycle of the cofactor conditions.
This also applies when the prime divides the local modulus. -/
theorem not_quartic_zero_coprime_of_cofactor_cycle
    (transfer : BernoulliTotientTransfer) (c p a start period : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a) (hperiod : 0 < period)
    (hcycle : p ^ (start + period) ≡ p ^ start [MOD cofactorLocalModulus c])
    (hscreen : ∀ i : Fin (start + period), cofactorExponentCheck c p i.val = false) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) :=
  not_quartic_zero_coprime_of_cofactor_cycle_eq transfer c p a start period hc7 hc hp hp7 hpc ha
    hperiod (fun h => cofactorExponentCheck_eq_of_repeated_power c p start period a h hcycle) hscreen

/-- A cycle modulo the smaller alignment modulus also certifies the cofactor screen. -/
theorem not_quartic_zero_coprime_of_aligned_cofactor_cycle
    (transfer : BernoulliTotientTransfer) (c p a start period : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a) (hperiod : 0 < period)
    (hcycle : p ^ (start + period) ≡ p ^ start [MOD alignedCofactorModulus c])
    (hscreen : ∀ i : Fin (start + period), cofactorExponentCheck c p i.val = false) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) :=
  not_quartic_zero_coprime_of_cofactor_cycle_eq transfer c p a start period hc7 hc hp hp7 hpc ha
    hperiod (fun h => cofactorExponentCheck_eq_of_repeated_aligned_power c p start period a hc7 hp.pos h hcycle) hscreen

/-- On the branch with an unaligned cofactor, a finite cycle
certificate can omit every exponent representative that aligns it. -/
theorem not_quartic_zero_coprime_of_unaligned_cofactor_cycle
    (transfer : BernoulliTotientTransfer) (c p a start period : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a) (hperiod : 0 < period)
    (hcycle : p ^ (start + period) ≡ p ^ start [MOD alignedCofactorModulus c])
    (hno : ¬ ∀ q : ℕ, q.Prime → q ∣ c →
      c * p ^ a ≡ c [MOD (q ^ (2 * c.factorization q)).totient])
    (hscreen : ∀ i : Fin (start + period),
      ¬ p ^ i.val ≡ 1 [MOD alignedCofactorModulus c] → cofactorExponentCheck c p i.val = false) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  obtain ⟨i, hi⟩ := cofactor_aligned_power_cycle_representative c p a start period hperiod hcycle
  have hnot : ¬ p ^ i.val ≡ 1 [MOD alignedCofactorModulus c] := by
    intro his
    apply hno
    intro q hq hqd
    have hh := (cofactor_inputs_congruent_iff c (p ^ a) 1 (by omega)).mpr (hi.trans his) q hq hqd
    simpa only [mul_one] using hh
  have htrue := ((quartic_zero_coprime_prime_power_iff transfer c p a hc7 hc hp hp7 hpc ha).mp hz).1
  rw [cofactorExponentCheck_eq_of_modEq_aligned_powers c p a i.val hc7 hp.pos hi] at htrue
  exact Bool.noConfusion ((hscreen i hnot).symm.trans htrue)

/-- On the branch with no aligned divisor inside the cofactor,
a cycle certificate may omit representatives aligning any divisor of c. -/
theorem not_quartic_zero_coprime_of_no_aligned_divisor_cycle
    (transfer : BernoulliTotientTransfer) (c p a start period : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a) (hperiod : 0 < period)
    (hcycle : p ^ (start + period) ≡ p ^ start [MOD alignedCofactorModulus c])
    (hno : ¬ ∃ d : ℕ, 1 < d ∧ d ∣ c ∧
      ∀ q : ℕ, q.Prime → q ∣ d → c * p ^ a ≡ d [MOD (q ^ (2 * d.factorization q)).totient])
    (hscreen : ∀ i : Fin (start + period),
      (¬ ∃ d : ℕ, 1 < d ∧ d ∣ c ∧
        ∀ q : ℕ, q.Prime → q ∣ d → c * p ^ i.val ≡ d [MOD (q ^ (2 * d.factorization q)).totient]) →
      cofactorExponentCheck c p i.val = false) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  obtain ⟨i, hi⟩ := cofactor_aligned_power_cycle_representative c p a start period hperiod hcycle
  have hfalse := hscreen i (by
    rintro ⟨d, hd, hdc, h⟩
    exact hno ⟨d, hd, hdc, (cofactor_aligned_divisor_iff_of_modEq_aligned_powers c p a i.val d
      (by omega) hdc hi).mpr h⟩)
  have htrue := ((quartic_zero_coprime_prime_power_iff transfer c p a hc7 hc hp hp7 hpc ha).mp hz).1
  rw [cofactorExponentCheck_eq_of_modEq_aligned_powers c p a i.val hc7 hp.pos hi] at htrue
  exact Bool.noConfusion (hfalse.symm.trans htrue)

/-- Check each representative by finding an aligned divisor or
rejecting its cofactor moments. -/
theorem not_quartic_zero_coprime_of_checked_unaligned_cycle
    (transfer : BernoulliTotientTransfer) (c p a start period : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a) (hperiod : 0 < period)
    (hcycle : p ^ (start + period) ≡ p ^ start [MOD alignedCofactorModulus c])
    (hno : cofactorHasAlignedDivisor c p a = false)
    (hscreen : ∀ i : Fin (start + period),
      (cofactorHasAlignedDivisor c p i.val || !cofactorExponentCheck c p i.val) = true) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  have hc0 : c ≠ 0 := by omega
  apply not_quartic_zero_coprime_of_no_aligned_divisor_cycle transfer c p a start period
    hc7 hc hp hp7 hpc ha hperiod hcycle
  · intro h
    exact Bool.noConfusion (hno.symm.trans ((cofactorHasAlignedDivisor_eq_true_iff c p a hc0 hp.pos).mpr h))
  · intro i hi
    have hcheck := hscreen i
    rw [Bool.or_eq_true, cofactorHasAlignedDivisor_eq_true_iff c p i.val hc0 hp.pos] at hcheck
    simpa only [Bool.not_eq_true_eq_eq_false] using hcheck.resolve_left hi

/-- For large exponents, the executable check tests all proper
alignment possibilities using only divisors of c * p. -/
theorem has_aligned_proper_divisor_iff_large_power_check (c p a : ℕ)
    (hc : 0 < c) (hp : p.Prime) (hpc : ¬ p ∣ c) (ha : 2 ≤ a)
    (hlarge : c ≤ p ^ (a - 1)) :
    cofactorHasAlignedDivisor (c * p) p (a - 1) = true ↔
      ∃ d : ℕ, 1 < d ∧ d ∣ c * p ^ a ∧ d < c * p ^ a ∧
        ∀ q : ℕ, q.Prime → q ∣ d → c * p ^ a ≡ d [MOD (q ^ (2 * d.factorization q)).totient] := by
  have hn : c * p * p ^ (a - 1) = c * p ^ a := by
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
  rw [cofactorHasAlignedDivisor_eq_true_iff _ _ _ (mul_ne_zero hc.ne' hp.ne_zero) hp.pos, hn]
  constructor
  · rintro ⟨d, hd, hdc, h⟩
    have hlt : c * p < c * p ^ a := Nat.mul_lt_mul_of_pos_left
      (by simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < a)) hc
    exact ⟨d, hd, hn ▸ hdc.trans (dvd_mul_right _ _),
      (Nat.le_of_dvd (mul_pos hc hp.pos) hdc).trans_lt hlt, h⟩
  · rintro ⟨d, hd, ⟨s, hs⟩, hlt, h⟩
    have hs1 : 1 < s := by
      by_contra! hs1
      have hh := Nat.mul_le_mul_left d hs1
      rw [mul_one, ← hs] at hh
      omega
    rw [hs] at h
    have halign := (aligned_cofactor_iff d s (by omega) (by omega)).mp h
    exact ⟨d, hd, aligned_divisor_dvd_cofactor_mul_prime_of_large_power c p a d s
      hc hp hpc hs1 hs.symm hlarge halign, hs.symm ▸ h⟩

/-- A common power cycle can certify the large-exponent branch
using the full proper-divisor alignment test and the cofactor moments. -/
theorem not_quartic_zero_coprime_of_large_unaligned_cycle
    (transfer : BernoulliTotientTransfer) (c p a start period : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 2 ≤ a) (hlarge : c ≤ p ^ (a - 1))
    (hstart : start ≤ a - 1) (hperiod : 0 < period)
    (hcycle : p ^ (start + period) ≡ p ^ start
      [MOD (alignedCofactorModulus c).lcm (alignedCofactorModulus (c * p))])
    (hno : ¬ ∃ d : ℕ, 1 < d ∧ d ∣ c * p ^ a ∧ d < c * p ^ a ∧
      ∀ q : ℕ, q.Prime → q ∣ d → c * p ^ a ≡ d [MOD (q ^ (2 * d.factorization q)).totient])
    (hscreen : ∀ i : Fin period,
      (cofactorHasAlignedDivisor (c * p) p (start + i.val) ||
        !cofactorExponentCheck c p (start + i.val + 1)) = true) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  let i : Fin period := ⟨(a - 1 - start) % period, Nat.mod_lt _ hperiod⟩
  have hre := power_modEq_of_repeated_power _ p start period (a - 1) hstart hcycle
  have hcofactor : p ^ a ≡ p ^ (start + i.val + 1) [MOD alignedCofactorModulus c] := by
    have hh := (hre.of_dvd (Nat.dvd_lcm_left _ _)).mul_right p
    rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)] at hh
    exact hh
  have halign := cofactorHasAlignedDivisor_eq_of_modEq_aligned_powers (c * p) p (a - 1)
    (start + i.val) (mul_ne_zero (by omega) hp.ne_zero) hp.pos
    (hre.of_dvd (Nat.dvd_lcm_right _ _))
  have htrue := ((quartic_zero_coprime_prime_power_iff transfer c p a hc7 hc hp hp7 hpc
    (by omega)).mp hz).1
  rw [cofactorExponentCheck_eq_of_modEq_aligned_powers c p a _ hc7 hp.pos hcofactor] at htrue
  have hh := hscreen i
  rw [htrue, show (!true) = false by rfl, Bool.or_false, ← halign] at hh
  exact hno ((has_aligned_proper_divisor_iff_large_power_check c p a
    (by omega) hp hpc ha hlarge).mp hh)

/-- The finite initial exponents and one certified cycle cover
all positive exponents on the branch with no aligned proper divisor. -/
theorem not_quartic_zero_coprime_of_unaligned_prefix_and_cycle
    (transfer : BernoulliTotientTransfer) (c p a cutoff start period : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a) (hcutoff : 2 ≤ cutoff)
    (hlarge : c ≤ p ^ (cutoff - 1)) (hstart : start ≤ cutoff - 1) (hperiod : 0 < period)
    (hcycle : p ^ (start + period) ≡ p ^ start
      [MOD (alignedCofactorModulus c).lcm (alignedCofactorModulus (c * p))])
    (hno : ¬ ∃ d : ℕ, 1 < d ∧ d ∣ c * p ^ a ∧ d < c * p ^ a ∧
      ∀ q : ℕ, q.Prime → q ∣ d → c * p ^ a ≡ d [MOD (q ^ (2 * d.factorization q)).totient])
    (hprefix : ∀ i : Fin cutoff, 0 < i.val →
      quarticPrimePowerCheck (c * p ^ i.val) = false ∨
      ∃ d : ℕ, 1 < d ∧ d ∣ c * p ^ i.val ∧ d < c * p ^ i.val ∧
        ∀ q : ℕ, q.Prime → q ∣ d → c * p ^ i.val ≡ d [MOD (q ^ (2 * d.factorization q)).totient])
    (hscreen : ∀ i : Fin period,
      (cofactorHasAlignedDivisor (c * p) p (start + i.val) ||
        !cofactorExponentCheck c p (start + i.val + 1)) = true) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  by_cases hlt : a < cutoff
  · intro hz
    rcases hprefix ⟨a, hlt⟩ ha with h | h
    · have hn := hc7.trans (Nat.le_mul_of_pos_right c (pow_pos hp.pos a))
      have ho : Odd (c * p ^ a) := hc.mul ((hp.odd_of_ne_two (by omega)).pow)
      have ht := (quarticPrimePowerCheck_eq_true_iff transfer _ hn ho).mpr hz
      exact Bool.noConfusion (h.symm.trans ht)
    · exact hno h
  · exact not_quartic_zero_coprime_of_large_unaligned_cycle transfer c p a start period
      hc7 hc hp hp7 hpc (by omega) (hlarge.trans (Nat.pow_le_pow_right hp.pos (by omega)))
      (by omega) hperiod hcycle hno hscreen

/-- A stabilized nonzero residue and finite prefix also exclude
powers of a prime below its coprime cofactor. -/
theorem not_quartic_zero_coprime_of_tail_screen
    (transfer : BernoulliTotientTransfer) (c p d v a r : ℕ) [Fact p.Prime]
    (hc7 : 7 ≤ c) (hc : Odd c) (hp7 : 7 ≤ p) (hpc : ¬ p ∣ c) (ha : 0 < a)
    (hr₀ : 0 < r) (hr₁ : r ≤ p - 1) (hcr : c ≡ r [MOD p - 1])
    (hv : 2 ≤ v) (hvd : v ≤ 2 * d)
    (htail : primePowerMoment p d (d + v) (p ^ (v - 1) * r - 3) ≠ 0)
    (hsmall : ∀ i : Fin (max d (v - 1)), 0 < i.val →
      cofactorExponentCheck c p i.val = false ∨
        primePowerMoment p i.val (3 * i.val)
          ((c * p ^ i.val - 3) % (p ^ (2 * i.val)).totient) ≠ 0) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  by_cases hlt : a < max d (v - 1)
  · intro hz
    obtain ⟨hcTest, _, _, hpZero⟩ :=
      (quartic_zero_coprime_prime_power_iff transfer c p a hc7 hc Fact.out hp7 hpc ha).mp hz
    rcases hsmall ⟨a, hlt⟩ ha with h | h
    · exact Bool.noConfusion (h.symm.trans hcTest)
    · exact h hpZero
  · rw [Nat.mul_comm c (p ^ a)]
    exact not_quartic_zero_of_stabilized_primePowerMoment_at_precision transfer p d v a c r
      hp7 hv hvd (by omega) (by omega) hc hr₀ hr₁ hcr htail

/-- A nonzero stabilized residue excludes the exponent tail. The
remaining positive exponents below that threshold are screened
by the two exact local tests. -/
theorem not_quartic_zero_dominant_of_tail_screen
    (transfer : BernoulliTotientTransfer) (c p d v a : ℕ) [Fact p.Prime]
    (hc7 : 7 ≤ c) (hc : Odd c) (hcp : c < p) (ha : 0 < a)
    (hv : 2 ≤ v) (hvd : v ≤ 2 * d)
    (htail : primePowerMoment p d (d + v) (p ^ (v - 1) * c - 3) ≠ 0)
    (hsmall : ∀ i : Fin (max d (v - 1)), 0 < i.val →
      cofactorExponentCheck c p i.val = false ∨
        primePowerMoment p i.val (3 * i.val) (c * p ^ i.val - 3) ≠ 0) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  have hpc : ¬ p ∣ c := fun h => (not_le_of_gt hcp) (Nat.le_of_dvd (by omega) h)
  apply not_quartic_zero_coprime_of_tail_screen transfer c p d v a c hc7 hc (by omega) hpc
    ha (by omega) (by omega) (Nat.ModEq.refl c) hv hvd htail
  intro i hi
  rw [dominant_canonical_exponent c p i.val hc7 Fact.out hcp hi]
  exact hsmall i hi

/-- At every exponent, the adjoining prime must divide the numerator
at the fixed short Bernoulli index c−3. -/
theorem not_quartic_zero_dominant_of_bernoulli_num_not_dvd
    (c p a : ℕ) [Fact p.Prime] (hc7 : 7 ≤ c) (hc : Odd c) (hcp : c < p)
    (ha : 0 < a) (hnum : ¬ (p : ℤ) ∣ (bernoulli (c - 3)).num) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  obtain ⟨_, _, _, hdiv, _⟩ := cofactor_prime_power_bernoulli_admissible c p a hc hc7 hcp ha.ne' hz
  exact hnum hdiv

/-- The possible dominant primes above c lie among the prime factors
of one fixed Bernoulli numerator, for every positive exponent. -/
def dominantPrimeCandidates (c : ℕ) : Finset ℕ :=
  (bernoulli (c - 3)).num.natAbs.primeFactors.filter (c < ·)

theorem mem_dominantPrimeCandidates_of_quartic_zero
    (c p a : ℕ) (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hcp : c < p)
    (ha : 0 < a) (hz : (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2)) :
    p ∈ dominantPrimeCandidates c := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, _, _, hdiv, _⟩ := cofactor_prime_power_bernoulli_admissible c p a hc hc7 hcp ha.ne' hz
  exact mem_filter.mpr ⟨hp.mem_primeFactors (Int.natCast_dvd.mp hdiv)
    (cofactor_bernoulli_num_natAbs_ne_zero c hc (by omega)), hcp⟩

/-- For a fixed odd c, testing its finite list of candidate primes can
exclude every family with a dominant prime power. Each candidate can
be cleared by the periodic cofactor test or by a finite prefix and a
stabilized tail. -/
theorem not_quartic_zero_dominant_of_fixed_cofactor_certificate
    (transfer : BernoulliTotientTransfer) (c p a : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hcp : c < p) (ha : 0 < a)
    (hcert : ∀ q ∈ dominantPrimeCandidates c,
      (∀ i : Fin (alignedCofactorModulus c).totient, cofactorExponentCheck c q i.val = false) ∨
      ∃ d v : ℕ, 2 ≤ v ∧ v ≤ 2 * d ∧
        primePowerMoment q d (d + v) (q ^ (v - 1) * c - 3) ≠ 0 ∧
        ∀ i : Fin (max d (v - 1)), 0 < i.val →
          cofactorExponentCheck c q i.val = false ∨
            primePowerMoment q i.val (3 * i.val) (c * q ^ i.val - 3) ≠ 0) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  have hm := mem_dominantPrimeCandidates_of_quartic_zero c p a hc7 hc hp hcp ha hz
  rcases hcert p hm with hcofactor | ⟨d, v, hv, hvd, htail, hsmall⟩
  · exact not_quartic_zero_of_cofactor_exponent_screen transfer c p a hc7 hc hp hcp hcofactor hz
  · let : Fact p.Prime := ⟨hp⟩
    exact not_quartic_zero_dominant_of_tail_screen transfer c p d v a hc7 hc hcp ha hv hvd
      htail hsmall hz

/-- For a fixed cofactor, only its smaller coprime primes and the
Bernoulli numerator's larger prime factors need certificates. -/
def coprimePrimePowerCandidates (c : ℕ) : Finset ℕ :=
  ((Icc 7 c).filter fun p => p.Prime ∧ ¬ p ∣ c) ∪ dominantPrimeCandidates c

theorem mem_coprimePrimePowerCandidates_of_quartic_zero
    (c p a : ℕ) (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a)
    (hz : (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2)) :
    p ∈ coprimePrimePowerCandidates c := by
  apply mem_union.mpr
  by_cases h : p ≤ c
  · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp7, h⟩, hp, hpc⟩)
  · exact Or.inr (mem_dominantPrimeCandidates_of_quartic_zero c p a hc7 hc hp
      (by omega) ha hz)

/-- Use the exponent-independent Bernoulli obstruction at each
candidate. The short numerator test avoids the higher Bernoulli index
needed for the cube condition. -/
def shortBernoulliPrimePowerCandidates (c : ℕ) : Finset ℕ :=
  (coprimePrimePowerCandidates c).filter fun p =>
    let k := (c - 3) % (p - 1)
    4 ≤ k ∧ (p : ℤ) ∣ (bernoulli k).num

theorem mem_shortBernoulliPrimePowerCandidates_of_quartic_zero
    (c p a : ℕ) (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a)
    (hz : (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2)) :
    p ∈ shortBernoulliPrimePowerCandidates c := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hk, _, _, hnum, _⟩ :=
    cofactor_prime_power_reduced_bernoulli_admissible c p a hc hc7 hp7 ha.ne' hz
  exact mem_filter.mpr
    ⟨mem_coprimePrimePowerCandidates_of_quartic_zero c p a hc7 hc hp hp7 hpc ha hz, hk, hnum⟩

theorem not_quartic_zero_of_empty_shortBernoulliPrimePowerCandidates
    (c p a : ℕ) (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a) (hempty : shortBernoulliPrimePowerCandidates c = ∅) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  have hm := mem_shortBernoulliPrimePowerCandidates_of_quartic_zero c p a hc7 hc hp hp7 hpc ha hz
  rw [hempty] at hm
  exact notMem_empty p hm

/-- A fixed pair can be certified by the cofactor cycle or by the
exact prefix and a stabilized nonzero residue at the adjoining prime. -/
abbrev CoprimePrimePowerCertificate (c q : ℕ) : Prop :=
  (∃ start period : ℕ, 0 < period ∧
    q ^ (start + period) ≡ q ^ start [MOD alignedCofactorModulus c] ∧
    ∀ i : Fin (start + period), cofactorExponentCheck c q i.val = false) ∨
  ∃ d v r : ℕ, 0 < r ∧ r ≤ q - 1 ∧ c ≡ r [MOD q - 1] ∧ 2 ≤ v ∧ v ≤ 2 * d ∧
    primePowerMoment q d (d + v) (q ^ (v - 1) * r - 3) ≠ 0 ∧
    ∀ i : Fin (max d (v - 1)), 0 < i.val →
      cofactorExponentCheck c q i.val = false ∨
        primePowerMoment q i.val (3 * i.val)
          ((c * q ^ i.val - 3) % (q ^ (2 * i.val)).totient) ≠ 0

/-- Finite certificates can exclude every prime power adjoining a
fixed odd cofactor, regardless of which factor is larger. -/
theorem not_quartic_zero_coprime_of_refined_cofactor_certificate
    (transfer : BernoulliTotientTransfer) (c p a : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a)
    (hcert : ∀ q ∈ shortBernoulliPrimePowerCandidates c, CoprimePrimePowerCertificate c q) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  have hm := mem_shortBernoulliPrimePowerCandidates_of_quartic_zero c p a hc7 hc hp hp7 hpc ha hz
  rcases hcert p hm with ⟨start, period, hperiod, hcycle, hscreen⟩ |
    ⟨d, v, r, hr₀, hr₁, hcr, hv, hvd, htail, hsmall⟩
  · exact not_quartic_zero_coprime_of_aligned_cofactor_cycle transfer c p a start period
      hc7 hc hp hp7 hpc ha hperiod hcycle hscreen hz
  · let : Fact p.Prime := ⟨hp⟩
    exact not_quartic_zero_coprime_of_tail_screen transfer c p d v a r hc7 hc hp7 hpc ha
      hr₀ hr₁ hcr hv hvd htail hsmall hz

theorem not_quartic_zero_coprime_of_fixed_cofactor_certificate
    (transfer : BernoulliTotientTransfer) (c p a : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpc : ¬ p ∣ c) (ha : 0 < a)
    (hcert : ∀ q ∈ coprimePrimePowerCandidates c, CoprimePrimePowerCertificate c q) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) :=
  not_quartic_zero_coprime_of_refined_cofactor_certificate transfer c p a hc7 hc hp hp7 hpc ha
    (fun q hq => hcert q (mem_filter.mp hq).1)

private theorem refined_candidates_23 : shortBernoulliPrimePowerCandidates 23 = {283, 617} := by
  simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
    dominantPrimeCandidates, ← bernoulliTableValue_eq]
  decide +kernel

/-- All adjoining prime powers at the fixed cofactor 23 are excluded
by the two remaining Bernoulli candidates and their cofactor cycles. -/
theorem not_quartic_zero_of_cofactor_23 (transfer : BernoulliTotientTransfer)
    (p a : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hpc : ¬ p ∣ 23) (ha : 0 < a) :
    ¬ (23 * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (23 * p ^ a), i ^ (23 * p ^ a - 2) := by
  apply not_quartic_zero_coprime_of_refined_cofactor_certificate transfer 23 p a
    (by decide) (by decide) hp hp7 hpc ha
  intro q hq
  rw [refined_candidates_23] at hq
  simp at hq
  rcases hq with rfl | rfl <;>
    exact Or.inl ⟨0, 10, by decide, by decide +kernel, by decide +kernel⟩

private theorem refined_candidates_25 : shortBernoulliPrimePowerCandidates 25 = {131, 593} := by
  simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
    dominantPrimeCandidates, ← bernoulliTableValue_eq]
  decide +kernel

theorem not_quartic_zero_of_cofactor_25 (transfer : BernoulliTotientTransfer)
    (p a : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hpc : ¬ p ∣ 25) (ha : 0 < a) :
    ¬ (25 * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (25 * p ^ a), i ^ (25 * p ^ a - 2) := by
  apply not_quartic_zero_coprime_of_refined_cofactor_certificate transfer 25 p a
    (by decide) (by decide) hp hp7 hpc ha
  intro q hq
  rw [refined_candidates_25] at hq
  simp at hq
  rcases hq with rfl | rfl <;>
    exact Or.inl ⟨0, 4, by decide, by decide +kernel, by decide +kernel⟩

private theorem refined_candidates_27 : shortBernoulliPrimePowerCandidates 27 = {103, 2294797} := by
  simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
    dominantPrimeCandidates, ← bernoulliTableValue_eq]
  decide +kernel

/-- The cofactor cycle excludes every adjoining prime power at cofactor 27. -/
theorem not_quartic_zero_of_cofactor_27 (transfer : BernoulliTotientTransfer)
    (p a : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hpc : ¬ p ∣ 27) (ha : 0 < a) :
    ¬ (27 * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (27 * p ^ a), i ^ (27 * p ^ a - 2) := by
  apply not_quartic_zero_coprime_of_refined_cofactor_certificate transfer 27 p a
    (by decide) (by decide) hp hp7 hpc ha
  intro q hq
  rw [refined_candidates_27] at hq
  simp at hq
  rcases hq with rfl | rfl <;>
    exact Or.inl ⟨0, 3, by decide, by decide +kernel, by decide +kernel⟩

private theorem refined_candidates_29 : shortBernoulliPrimePowerCandidates 29 = {657931} := by
  simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
    dominantPrimeCandidates, ← bernoulliTableValue_eq]
  decide +kernel

/-- The cofactor cycle excludes every adjoining prime power at cofactor 29. -/
theorem not_quartic_zero_of_cofactor_29 (transfer : BernoulliTotientTransfer)
    (p a : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hpc : ¬ p ∣ 29) (ha : 0 < a) :
    ¬ (29 * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (29 * p ^ a), i ^ (29 * p ^ a - 2) := by
  apply not_quartic_zero_coprime_of_refined_cofactor_certificate transfer 29 p a
    (by decide) (by decide) hp hp7 hpc ha
  intro q hq
  rw [refined_candidates_29] at hq
  obtain rfl := mem_singleton.mp hq
  exact Or.inl ⟨0, 2, by decide, by decide +kernel, by decide +kernel⟩

/-- All odd cofactors from 7 through 29 are excluded for adjoining primes at least 7. -/
theorem not_quartic_zero_of_small_cofactor (transfer : BernoulliTotientTransfer)
    (c p a : ℕ) (hc7 : 7 ≤ c) (hc29 : c ≤ 29) (hc : Odd c)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hpc : ¬ p ∣ c) (ha : 0 < a) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  obtain ⟨k, rfl⟩ := hc
  have hlo : 3 ≤ k := by omega
  have hhi : k ≤ 14 := by omega
  interval_cases k
  · apply not_quartic_zero_of_empty_shortBernoulliPrimePowerCandidates 7 p a
      (by decide) (by decide) hp hp7 hpc ha
    simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
      dominantPrimeCandidates, ← bernoulliTableValue_eq]
    decide +kernel
  · apply not_quartic_zero_of_empty_shortBernoulliPrimePowerCandidates 9 p a
      (by decide) (by decide) hp hp7 hpc ha
    simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
      dominantPrimeCandidates, ← bernoulliTableValue_eq]
    decide +kernel
  · apply not_quartic_zero_of_empty_shortBernoulliPrimePowerCandidates 11 p a
      (by decide) (by decide) hp hp7 hpc ha
    simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
      dominantPrimeCandidates, ← bernoulliTableValue_eq]
    decide +kernel
  · apply not_quartic_zero_of_empty_shortBernoulliPrimePowerCandidates 13 p a
      (by decide) (by decide) hp hp7 hpc ha
    simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
      dominantPrimeCandidates, ← bernoulliTableValue_eq]
    decide +kernel
  · apply not_quartic_zero_coprime_of_refined_cofactor_certificate transfer 15 p a
      (by decide) (by decide) hp hp7 hpc ha
    intro q hq
    have candidates : shortBernoulliPrimePowerCandidates 15 = {691} := by
      simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
        dominantPrimeCandidates, ← bernoulliTableValue_eq]
      decide +kernel
    rw [candidates] at hq
    obtain rfl := mem_singleton.mp hq
    exact Or.inl ⟨0, 2, by decide, by decide +kernel, by decide +kernel⟩
  · apply not_quartic_zero_of_empty_shortBernoulliPrimePowerCandidates 17 p a
      (by decide) (by decide) hp hp7 hpc ha
    simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
      dominantPrimeCandidates, ← bernoulliTableValue_eq]
    decide +kernel
  · apply not_quartic_zero_coprime_of_refined_cofactor_certificate transfer 19 p a
      (by decide) (by decide) hp hp7 hpc ha
    intro q hq
    have candidates : shortBernoulliPrimePowerCandidates 19 = {3617} := by
      simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
        dominantPrimeCandidates, ← bernoulliTableValue_eq]
      decide +kernel
    rw [candidates] at hq
    obtain rfl := mem_singleton.mp hq
    exact Or.inl ⟨0, 2, by decide, by decide +kernel, by decide +kernel⟩
  · apply not_quartic_zero_coprime_of_refined_cofactor_certificate transfer 21 p a
      (by decide) (by decide) hp hp7 hpc ha
    intro q hq
    have candidates : shortBernoulliPrimePowerCandidates 21 = {43867} := by
      simp only [shortBernoulliPrimePowerCandidates, coprimePrimePowerCandidates,
        dominantPrimeCandidates, ← bernoulliTableValue_eq]
      decide +kernel
    rw [candidates] at hq
    obtain rfl := mem_singleton.mp hq
    exact Or.inl ⟨0, 1, by decide, by decide +kernel, by decide +kernel⟩
  · exact not_quartic_zero_of_cofactor_23 transfer p a hp hp7 hpc ha
  · exact not_quartic_zero_of_cofactor_25 transfer p a hp hp7 hpc ha
  · exact not_quartic_zero_of_cofactor_27 transfer p a hp hp7 hpc ha
  · exact not_quartic_zero_of_cofactor_29 transfer p a hp hp7 hpc ha

end OMA.A284760
