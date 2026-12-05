import BernoulliCertificate

namespace OMA.A284760

private theorem ofDigits_indexed (base n packed : ℕ) (hb : 0 < base)
    (hlen : packed < base ^ n) :
    Nat.ofDigits base (List.ofFn (fun i : Fin n => packed / base ^ i.val % base)) = packed := by
  induction n generalizing packed with
  | zero =>
    simp only [pow_zero] at hlen
    have hz : packed = 0 := by omega
    simp [hz]
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
    have htail : packed / base < base ^ n := by
      rwa [Nat.div_lt_iff_lt_mul hb, ← pow_succ]
    have hfun : (fun i : Fin n => packed / base ^ (i.val + 1) % base) =
        (fun i : Fin n => packed / base / base ^ i.val % base) := by
      funext i
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [hfun, ih (packed / base) htail, Nat.mod_add_div]

/-- View the digits of a packed natural number as modular coefficients. -/
def packedBernoulliVector (q base n value : ℕ) : Fin n → ZMod q :=
  fun i => (value / base ^ i.val % base : ℕ)

theorem packCoefficients_packedBernoulliVector (q base n value : ℕ)
    (hb : 0 < base) (hl : value < base ^ n)
    (hd : ∀ i < n, value / base ^ i % base < q) :
    packCoefficients q n base (packedBernoulliVector q base n value) = value := by
  unfold packCoefficients
  have he : (fun i : Fin n => (packedBernoulliVector q base n value i).val) =
      fun i : Fin n => value / base ^ i.val % base := by
    funext i
    simp only [packedBernoulliVector, ZMod.val_natCast, Nat.mod_eq_of_lt (hd i.val i.isLt)]
  rw [he, ofDigits_indexed base n value hb hl]

/-- Check each input digit before reading it as a residue. -/
def packedDigitsBounded (q base : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, value =>
    decide (value % base < q) && packedDigitsBounded q base count (value / base)

theorem packedDigitsBounded_sound (q base count value : ℕ)
    (h : packedDigitsBounded q base count value = true) :
    ∀ i < count, value / base ^ i % base < q := by
  induction count generalizing value with
  | zero => omega
  | succ count ih =>
    simp only [packedDigitsBounded, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have he := ih _ h.2 i (by omega)
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at he

/-- Check the reciprocal-factorial recurrence on consecutive packed digits.
The first multiplier is two, then it advances by one per step. -/
def packedFactorialSteps (q base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, multiplier, value =>
    let tail := value / base
    ((tail % base * multiplier) % q == value % base % q) &&
      packedFactorialSteps q base count (multiplier + 1) tail

theorem packedFactorialSteps_sound (q base count multiplier value : ℕ)
    (h : packedFactorialSteps q base count multiplier value = true) :
    ∀ i < count,
      ((value / base ^ (i + 1) % base : ℕ) : ZMod q) * ((multiplier + i : ℕ) : ZMod q) =
        (value / base ^ i % base : ℕ) := by
  induction count generalizing multiplier value with
  | zero => omega
  | succ count ih =>
    simp only [packedFactorialSteps, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    cases i with
    | zero =>
      have he := congrArg (fun x : ℕ => (x : ZMod q)) h.1
      simpa only [ZMod.natCast_mod, Nat.cast_mul, pow_zero, pow_one, Nat.div_one, Nat.add_zero, Nat.zero_add] using he
    | succ i =>
      have he := ih _ _ h.2 i (by omega)
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ', ← pow_succ',
        show multiplier + 1 + i = multiplier + (i + 1) by omega] at he

/-- Check a Bernoulli witness supplied as two already packed integers. -/
theorem bernoulli_num_not_dvd_of_packed_inputs (q n base f g : ℕ) [Fact q.Prime]
    (hn : n + 1 < q) (hb : 0 < base) (hbase : (n + 1) * (q - 1) ^ 2 < base)
    (hflen : f < base ^ (n + 1)) (hglen : g < base ^ (n + 1))
    (hf : packedDigitsBounded q base (n + 1) f = true)
    (hg : packedDigitsBounded q base (n + 1) g = true)
    (hfn : f / base ^ n % base % q ≠ 0) (hg0 : g % base % q = 1)
    (hsteps : packedFactorialSteps q base n 2 g = true)
    (hproduct : f * g % base % q = 1)
    (hzeros : zeroDigitRows q base n 1 (f * g / base) = List.range' 1 n) :
    ¬ (q : ℤ) ∣ (bernoulli n).num := by
  let a := packedBernoulliVector q base (n + 1) f
  let b := packedBernoulliVector q base (n + 1) g
  apply bernoulli_num_not_dvd_of_packed_check q n base hn hbase a b
  · intro hz
    change ((f / base ^ n % base : ℕ) : ZMod q) = 0 at hz
    exact hfn (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  · have he := congrArg (fun x : ℕ => (x : ZMod q)) hg0
    simpa only [b, packedBernoulliVector, Fin.val_zero, pow_zero, Nat.div_one,
      ZMod.natCast_mod, Nat.cast_one] using he
  · intro i
    have he := packedFactorialSteps_sound q base n 2 g hsteps i.val i.isLt
    simpa only [b, packedBernoulliVector, Fin.val_succ, Fin.val_castSucc, Nat.add_comm] using he
  · unfold bernoulliPackedCheck
    rw [packCoefficients_packedBernoulliVector q base (n + 1) f hb hflen
      (packedDigitsBounded_sound q base (n + 1) f hf),
      packCoefficients_packedBernoulliVector q base (n + 1) g hb hglen
        (packedDigitsBounded_sound q base (n + 1) g hg)]
    simp [hproduct, hzeros]

end OMA.A284760
