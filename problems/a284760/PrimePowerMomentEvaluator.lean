import CanonicalBernoulli
import ChirpScreen

namespace OMA.A284760

open Finset

private theorem rangeMoment_blocks_full {R : Type*} [CommRing R] (q t k : ℕ) :
    rangeMoment R (q * t) k =
      ∑ j ∈ range (k + 1), (k.choose j : R) * (q : R) ^ j *
        rangeMoment R t j * rangeMoment R q (k - j) := by
  unfold rangeMoment
  have hsplit (f : ℕ → R) :
      ∀ t : ℕ, (∑ i ∈ range (q * t), f i) =
        ∑ j ∈ range t, ∑ i ∈ range q, f (j * q + i) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, Nat.mul_comm q t]
  rw [hsplit]
  have hterm (j i : ℕ) :
      (((j * q + i : ℕ) : R)) ^ k =
        ∑ a ∈ range (k + 1), (k.choose a : R) * (q : R) ^ a *
          (j : R) ^ a * (i : R) ^ (k - a) := by
    rw [Nat.cast_add, Nat.cast_mul, add_pow]
    apply sum_congr rfl
    intro a _
    rw [mul_pow]
    ring
  simp only [hterm]
  conv_lhs =>
    enter [2, j]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [← mul_sum, ← sum_mul]

/-- A fixed truncation width works even when the exponent is smaller
than the cutoff. The coefficients beyond that exponent are zero. -/
private theorem rangeMoment_blocks_bounded {R : Type*} [CommRing R] (q t k l : ℕ)
    (hq : (q : R) ^ l = 0) :
    rangeMoment R (q * t) k =
      ∑ j ∈ range l, (k.choose j : R) * (q : R) ^ j *
        rangeMoment R t j * rangeMoment R q (k - j) := by
  by_cases h : l ≤ k + 1
  · exact rangeMoment_blocks_truncated q t k l h hq
  · rw [rangeMoment_blocks_full]
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hjk : k < j := by
      have hnot := mt mem_range.mpr hj
      omega
    rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul, zero_mul, zero_mul]

private def binaryRangeMoment (p m k : ℕ) : ZMod (p ^ m) :=
  ∑ i ∈ range p, npowBinRec k (i : ZMod (p ^ m))

private theorem binaryRangeMoment_eq (p m k : ℕ) :
    binaryRangeMoment p m k = rangeMoment (ZMod (p ^ m)) p k := by
  simp only [binaryRangeMoment, rangeMoment, npowBinRec_eq_pow]

private theorem lift_cutoff (m a : ℕ) (ha : 0 < a) : m ≤ a * (((m - 1) / a) + 1) := by
  have hmod := Nat.mod_add_div (m - 1) a
  have hlt := Nat.mod_lt (m - 1) ha
  rw [Nat.mul_add, mul_one]
  omega

/-- A window caches descending exponents. Each lift requests only
the additional offsets needed at the chosen modulus. -/
private def primePowerMomentWindow (p m k : ℕ) (base : Vector (ZMod (p ^ m)) (m + 1)) :
    (a width : ℕ) → Vector (ZMod (p ^ m)) width
  | 0, width => Vector.ofFn fun i => binaryRangeMoment p m (k - i.val)
  | a + 1, width =>
    let delta := (m - 1) / (a + 1)
    have hdelta : delta ≤ m := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    let prev := primePowerMomentWindow p m k base a (width + delta)
    Vector.ofFn fun i =>
      ∑ j : Fin (delta + 1),
        (Nat.fast_choose (k - i.val) j.val : ZMod (p ^ m)) *
          npowBinRec j.val ((↑(p ^ (a + 1)) : ZMod (p ^ m))) *
          base[j.val]'(by have := j.isLt; omega) *
          prev[i.val + j.val]'(by have := j.isLt; have := i.isLt; omega)

private theorem primePowerMomentWindow_eq (p m k : ℕ) (base : Vector (ZMod (p ^ m)) (m + 1))
    (hbase : ∀ j (hj : j < m + 1), base[j] = rangeMoment (ZMod (p ^ m)) p j)
    (a width i : ℕ) (hi : i < width) :
    (primePowerMomentWindow p m k base a width)[i] =
      rangeMoment (ZMod (p ^ m)) (p ^ (a + 1)) (k - i) := by
  induction a generalizing width i with
  | zero =>
    simp [primePowerMomentWindow, binaryRangeMoment_eq]
  | succ a ih =>
    let R := ZMod (p ^ m)
    let delta := (m - 1) / (a + 1)
    let q := p ^ (a + 1)
    have hδ : delta ≤ m := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hnil : (q : R) ^ (delta + 1) = 0 := by
      change ((↑(p ^ (a + 1)) : R)) ^ (delta + 1) = 0
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
      exact pow_dvd_pow p (lift_cutoff m (a + 1) (by omega))
    have hblock := rangeMoment_blocks_bounded q p (k - i) (delta + 1) hnil
    have hq : q * p = p ^ (a + 1 + 1) := (pow_succ p (a + 1)).symm
    rw [hq, ← Fin.sum_univ_eq_sum_range] at hblock
    rw [hblock]
    simp only [primePowerMomentWindow, Vector.getElem_ofFn]
    apply sum_congr rfl
    intro j _
    have hj : j.val < delta + 1 := j.isLt
    have hjbase : j.val < m + 1 := by omega
    have hjprev : i + j.val < width + delta := by omega
    rw [hbase j.val hjbase, ih (width + delta) (i + j.val) hjprev,
      ← Nat.choose_eq_fast_choose, npowBinRec_eq_pow,
      show k - (i + j.val) = k - i - j.val by omega]

/-- Evaluate a complete p^a-block moment modulo p^m using only
prime-block sums and truncated binomial windows. -/
def primePowerMoment (p a m k : ℕ) : ZMod (p ^ m) :=
  match a with
  | 0 => if k = 0 then 1 else 0
  | a + 1 =>
    let base : Vector (ZMod (p ^ m)) (m + 1) :=
      Vector.ofFn fun j => ∑ i ∈ range p, npowBinRec j.val (i : ZMod (p ^ m))
    (primePowerMomentWindow p m k base a 1)[0]

theorem primePowerMoment_eq (p a m k : ℕ) :
    primePowerMoment p a m k = rangeMoment (ZMod (p ^ m)) (p ^ a) k := by
  cases a with
  | zero =>
    simp [primePowerMoment, rangeMoment, zero_pow_eq]
  | succ a =>
    let base : Vector (ZMod (p ^ m)) (m + 1) :=
      Vector.ofFn fun j => ∑ i ∈ range p, npowBinRec j.val (i : ZMod (p ^ m))
    have hbase (j : ℕ) (hj : j < m + 1) : base[j] = rangeMoment (ZMod (p ^ m)) p j := by
      simp only [base, Vector.getElem_ofFn, npowBinRec_eq_pow, rangeMoment]
    change (primePowerMomentWindow p m k base a 1)[0] =
      rangeMoment (ZMod (p ^ m)) (p ^ (a + 1)) k
    simpa only [Nat.sub_zero] using primePowerMomentWindow_eq p m k base hbase a 1 0 (by decide)

/-- One nonzero modular residue excludes the full tail of prime
exponents in a fixed cofactor residue class. -/
theorem not_quartic_zero_of_stabilized_primePowerMoment_at_precision
    (transfer : BernoulliTotientTransfer) (p d v a t r : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (hv : 2 ≤ v) (hvd : v ≤ 2 * d)
    (hda : d ≤ a) (ha : v - 1 ≤ a) (ht : Odd t)
    (hr₀ : 0 < r) (hr₁ : r ≤ p - 1) (htr : t ≡ r [MOD p - 1])
    (hres : primePowerMoment p d (d + v) (p ^ (v - 1) * r - 3) ≠ 0) :
    ¬ (p ^ a * t) ^ 4 ∣ ∑ i ∈ Ico 1 (p ^ a * t), i ^ (p ^ a * t - 2) := by
  intro hz
  apply hres
  rw [primePowerMoment_eq]
  exact stabilized_canonical_moment_eq_zero_of_quartic_zero
    transfer p d v a t r hp7 hv hvd hda ha ht hr₀ hr₁ htr hz

theorem not_quartic_zero_of_stabilized_primePowerMoment
    (transfer : BernoulliTotientTransfer) (p d a t r : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (hd : 0 < d) (ha : 2 * d - 1 ≤ a) (ht : Odd t)
    (hr₀ : 0 < r) (hr₁ : r ≤ p - 1) (htr : t ≡ r [MOD p - 1])
    (hres : primePowerMoment p d (3 * d) (p ^ (2 * d - 1) * r - 3) ≠ 0) :
    ¬ (p ^ a * t) ^ 4 ∣ ∑ i ∈ Ico 1 (p ^ a * t), i ^ (p ^ a * t - 2) := by
  apply not_quartic_zero_of_stabilized_primePowerMoment_at_precision transfer p d (2 * d) a t r
    hp7 (by omega) le_rfl (by omega) ha ht hr₀ hr₁ htr
  let k := p ^ (2 * d - 1) * r - 3
  exact (congrArg (fun m => primePowerMoment p d m k ≠ 0)
    (show d + 2 * d = 3 * d by omega)).mpr hres

private theorem canonical_num_iff_evaluated_moment (n p a : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (ha : 0 < a) (hdiv : p ^ a ∣ n) (hn : 7 ≤ n) (ho : Odd n)
    (hclass : ¬ p - 1 ∣ n - 3) (hpred : ¬ p - 1 ∣ n - 5) :
    let k := (n - 3) % (p ^ (2 * a)).totient
    p ^ (2 * a) ∣ (bernoulli k).num.natAbs ↔ primePowerMoment p a (3 * a) k = 0 := by
  let k := (n - 3) % (p ^ (2 * a)).totient
  change _ ↔ primePowerMoment p a (3 * a) k = 0
  have hc : p ^ (2 * a) ∣ (bernoulli k).num.natAbs ↔
      ((p : ℤ) ^ a) ^ 3 ∣ rangeMoment ℤ (p ^ a) k :=
    canonical_bernoulli_num_dvd_iff_cube_moment n p a hp7 ha hdiv hn ho hclass hpred
  rw [hc, primePowerMoment_eq, ← pow_mul (p : ℤ) a 3, Nat.mul_comm a 3,
    ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod (p ^ (3 * a))) _ = 0 ↔ _
  simp only [rangeMoment, map_sum, map_pow, map_natCast]

/-- Use the closed totient formula on known prime-power inputs. -/
def primePowerTotient (q a : ℕ) : ℕ :=
  if a = 0 then 1 else q ^ (a - 1) * (q - 1)

theorem primePowerTotient_eq (q a : ℕ) (hq : q.Prime) :
    primePowerTotient q a = (q ^ a).totient := by
  cases a with
  | zero => simp [primePowerTotient]
  | succ a => simp [primePowerTotient, Nat.totient_prime_pow_succ hq]

/-- Test the canonical local conditions at the primes of c with
their multiplicities in c, using the index n−3. -/
def cofactorPrimePowerCheck (c n : ℕ) : Bool :=
  decide (∀ p ∈ c.primeFactors,
    let a := c.factorization p
    7 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5) ∧
      primePowerMoment p a (3 * a) ((n - 3) % primePowerTotient p (2 * a)) = 0)

theorem cofactorPrimePowerCheck_eq_true_iff (c n : ℕ) :
    cofactorPrimePowerCheck c n = true ↔ ∀ p ∈ c.primeFactors,
      let a := c.factorization p
      7 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5) ∧
        primePowerMoment p a (3 * a) ((n - 3) % (p ^ (2 * a)).totient) = 0 := by
  rw [cofactorPrimePowerCheck, decide_eq_true_eq]
  apply forall_congr'
  intro p
  refine ⟨fun h hp => ?_, fun h hp => ?_⟩ <;> specialize h hp
  · simpa only [primePowerTotient_eq _ _ (Nat.mem_primeFactors.mp hp).1] using h
  · simpa only [primePowerTotient_eq _ _ (Nat.mem_primeFactors.mp hp).1] using h

/-- At odd inputs at least seven, test every exact prime-power divisor. -/
def quarticPrimePowerCheck (n : ℕ) : Bool := cofactorPrimePowerCheck n n

theorem quarticPrimePowerCheck_eq_true_iff (transfer : BernoulliTotientTransfer)
    (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) :
    quarticPrimePowerCheck n = true ↔ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  have hn0 : n ≠ 0 := by omega
  rw [quarticPrimePowerCheck, cofactorPrimePowerCheck_eq_true_iff, quartic_zero_iff_canonical_bernoulli_tests transfer n hn ho]
  constructor
  · intro h
    have h3 : ¬ 3 ∣ n := by
      intro h3
      have hh := h 3 (Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩)
      omega
    refine ⟨h3, ?_⟩
    intro p a t hp he ht htp
    let : Fact p.Prime := ⟨hp⟩
    have hd : p ^ (a + 1) ∣ n := ⟨t, he⟩
    have hpn := (dvd_pow_self p (by omega : a + 1 ≠ 0)).trans hd
    have hfac : n.factorization p = a + 1 := by
      rw [he, Nat.factorization_mul_apply_of_coprime (htp.symm.pow_left _),
        Nat.factorization_pow_self hp,
        Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp htp.symm), add_zero]
    have hc := h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
    dsimp only at hc
    rw [hfac] at hc
    obtain ⟨hp7, hclass, hpred, hzero⟩ := hc
    exact ⟨hp7, hclass, hpred, (canonical_num_iff_evaluated_moment n p (a + 1)
      hp7 (by omega) hd hn ho hclass hpred).mpr hzero⟩
  · rintro ⟨_, h⟩ p hp
    obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨hp⟩
    let a := n.factorization p
    let t := n / p ^ a
    have ha : 0 < a := hp.factorization_pos_of_dvd hn0 hpn
    have hd : p ^ a ∣ n := Nat.ordProj_dvd n p
    have he : n = p ^ a * t := (Nat.mul_div_cancel' hd).symm
    have ht : 0 < t := by
      by_contra! hzero
      have ht0 : t = 0 := Nat.le_zero.mp hzero
      exact hn0 (by simpa only [ht0, mul_zero] using he)
    have htp : t.Coprime p := (Nat.coprime_ordCompl hp hn0).symm
    have haf : a - 1 + 1 = a := by omega
    have hstage := h p (a - 1) t hp (by simpa only [haf] using he) ht htp
    rw [haf] at hstage
    obtain ⟨hp7, hclass, hpred, hnum⟩ := hstage
    exact ⟨hp7, hclass, hpred, (canonical_num_iff_evaluated_moment n p a
      hp7 ha hd hn ho hclass hpred).mp hnum⟩

end OMA.A284760
