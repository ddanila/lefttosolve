import PackedBernoulliInput

namespace OMA.A284760

open Finset Polynomial

/-- A packed inverse checked modulo M gives the same coefficient
modulo every prime divisor q of M above the tested degree. -/
theorem bernoulli_num_not_dvd_of_batch_packed_inputs
    (M q n base f g : ℕ) [NeZero M] [Fact q.Prime]
    (hqM : q ∣ M) (hn : n + 1 < q) (hb : 0 < base)
    (hbase : (n + 1) * (M - 1) ^ 2 < base)
    (hflen : f < base ^ (n + 1)) (hglen : g < base ^ (n + 1))
    (hf : packedDigitsBounded M base (n + 1) f = true)
    (hg : packedDigitsBounded M base (n + 1) g = true)
    (hg0 : g % base % M = 1)
    (hsteps : packedFactorialSteps M base n 2 g = true)
    (hproduct : f * g % base % M = 1)
    (hzeros : zeroDigitRows M base n 1 (f * g / base) = List.range' 1 n)
    (hcoprime : (f / base ^ n % base).Coprime M) :
    ¬ (q : ℤ) ∣ (bernoulli n).num := by
  let a := packedBernoulliVector M base (n + 1) f
  let b := packedBernoulliVector M base (n + 1) g
  let cast := ZMod.castHom hqM (ZMod q)
  let a' : Fin (n + 1) → ZMod q := fun i => cast (a i)
  let b' : Fin (n + 1) → ZMod q := fun i => cast (b i)
  have hpackA : packCoefficients M (n + 1) base a = f :=
    packCoefficients_packedBernoulliVector M base (n + 1) f hb hflen
      (packedDigitsBounded_sound M base (n + 1) f hf)
  have hpackB : packCoefficients M (n + 1) base b = g :=
    packCoefficients_packedBernoulliVector M base (n + 1) g hb hglen
      (packedDigitsBounded_sound M base (n + 1) g hg)
  have hb'zero : b' 0 = 1 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod M)) hg0
    simpa only [b', b, packedBernoulliVector, Fin.val_zero, pow_zero, Nat.div_one,
      ZMod.natCast_mod, Nat.cast_one, map_one] using congrArg cast hh
  have hb'step (i : Fin n) : b' i.succ * ((i.val + 2 : ℕ) : ZMod q) = b' i.castSucc := by
    have hh := packedFactorialSteps_sound M base n 2 g hsteps i.val i.isLt
    simpa only [b', b, packedBernoulliVector, Fin.val_succ, Fin.val_castSucc, Nat.add_comm,
      map_mul, map_natCast] using congrArg cast hh
  have hb'eq := inverseFactorialVector_eq_of_steps q n hn b' hb'zero hb'step
  have hcast (u : Fin (n + 1) → ZMod M) :
      (ofFn (n + 1) u).map cast = ofFn (n + 1) (fun i => cast (u i)) := by
    ext j
    rw [coeff_map]
    by_cases hj : j < n + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hj, ofFn_coeff_eq_val_of_lt _ hj]
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),
        ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj), map_zero]
  let coeff (i : ℕ) : ZMod q := if h : i < n + 1 then a' ⟨i, h⟩ else 0
  have hconv (j : ℕ) (hj : j ≤ n) : (∑ i ∈ range (j + 1),
      coeff i * ((j + 1 - i).factorial : ZMod q)⁻¹) = if j = 0 then 1 else 0 := by
    have hraw : (f * g / base ^ j % base : ℕ) % M = if j = 0 then 1 else 0 := by
      by_cases hj0 : j = 0
      · simpa [hj0] using hproduct
      · have hm : j ∈ List.range' 1 n := List.mem_range'_1.mpr ⟨by omega, by omega⟩
        rw [← hzeros, mem_zeroDigitRows_iff] at hm
        simp only [if_neg hj0]
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ',
          show j - 1 + 1 = j by omega] using hm.2.2
    have hbnd := (Nat.mul_le_mul_right ((M - 1) ^ 2) (Nat.succ_le_succ hj)).trans_lt hbase
    have hcoeff := packed_modular_product_coeff M (n + 1) (n + 1) base j a b hbnd
    rw [hpackA, hpackB] at hcoeff
    have hh := congrArg (fun x : ℕ => (x : ZMod M)) hraw
    rw [ZMod.natCast_mod, hcoeff] at hh
    have hq := congrArg cast hh
    rw [← coeff_map] at hq
    rw [Polynomial.map_mul, hcast, hcast] at hq
    change ((ofFn (n + 1) a' * ofFn (n + 1) b').coeff j) = _ at hq
    rw [hb'eq, Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map] at hq
    have he : (∑ i ∈ range (j + 1), (ofFn (n + 1) a').coeff i *
        (ofFn (n + 1) (inverseFactorialVector q n)).coeff (j - i)) =
        ∑ i ∈ range (j + 1), coeff i * ((j + 1 - i).factorial : ZMod q)⁻¹ := by
      apply sum_congr rfl
      intro i hi
      have hil := mem_range.mp hi
      have hfi : i < n + 1 := by omega
      have hgi : j - i < n + 1 := by omega
      rw [ofFn_coeff_eq_val_of_lt _ hfi, ofFn_coeff_eq_val_of_lt _ hgi]
      simp only [coeff, dif_pos hfi, inverseFactorialVector]
      rw [show j - i + 1 = j + 1 - i by omega]
    change (∑ i ∈ range (j + 1), (ofFn (n + 1) a').coeff i *
      (ofFn (n + 1) (inverseFactorialVector q n)).coeff (j - i)) = _ at hq
    rw [he] at hq
    by_cases h : j = 0 <;> simpa [h] using hq
  intro hd
  have htop : coeff n = 0 :=
    (eq_bernoulliModCoeff_of_convolution q n hn coeff hconv n le_rfl).trans
      (bernoulliModCoeff_eq_zero_of_num_dvd q n hd)
  have hdigit : ((f / base ^ n % base : ℕ) : ZMod q) = 0 := by
    simpa only [coeff, dif_pos (Nat.lt_succ_self n), a', a, packedBernoulliVector, map_natCast]
      using htop
  have hqprime : q.Prime := Fact.out
  exact (hqprime.not_dvd_one) (show q ∣ 1 from
    hcoprime.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hdigit) hqM)

/-- Advance through an arithmetic progression using a proper divisor
for each composite and zero for entries whose prime factors are tested
by the shared modulus. -/
def affinePrimeWindowCheck (M offset step start : ℕ) (factors : List ℕ) : Bool :=
  (factors.zipIdx start).all fun (d, i) =>
    let q := offset + step * i
    if d = 0 then decide (q ∣ M) else decide (2 ≤ d ∧ d < q ∧ d ∣ q)

theorem dvd_of_prime_of_affinePrimeWindowCheck
    (M offset step start : ℕ) (factors : List ℕ)
    (hcheck : affinePrimeWindowCheck M offset step start factors = true)
    (i : Fin factors.length) (hp : (offset + step * (start + i.val)).Prime) :
    (offset + step * (start + i.val)) ∣ M := by
  let d := factors[i.val]
  let q := offset + step * (start + i.val)
  have hi : i.val < (factors.zipIdx start).length := by simpa only [List.length_zipIdx] using i.isLt
  have hm : (d, start + i.val) ∈ factors.zipIdx start := by
    simpa only [List.getElem_zipIdx] using
      (List.getElem_mem (l := factors.zipIdx start) (n := i.val) hi)
  have hh := List.all_eq_true.mp hcheck (d, start + i.val) hm
  change (if d = 0 then decide (q ∣ M) else decide (2 ≤ d ∧ d < q ∧ d ∣ q)) = true at hh
  by_cases hd : d = 0
  · simpa only [if_pos hd, decide_eq_true_eq] using hh
  · have hproper : 2 ≤ d ∧ d < q ∧ d ∣ q := by
      simpa only [if_neg hd, decide_eq_true_eq] using hh
    exact False.elim ((Nat.ne_of_lt hproper.2.1) ((Nat.dvd_prime_two_le hp hproper.1).mp hproper.2.2))

end OMA.A284760
