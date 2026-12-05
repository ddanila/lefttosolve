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

/-- Recover every coefficient from a witness supplied as two packed integers. -/
theorem eq_bernoulliModCoeff_of_packed_inputs (q n base f g : ℕ) [Fact q.Prime]
    (hn : n + 1 < q) (hb : 0 < base) (hbase : (n + 1) * (q - 1) ^ 2 < base)
    (hflen : f < base ^ (n + 1)) (hglen : g < base ^ (n + 1))
    (hf : packedDigitsBounded q base (n + 1) f = true)
    (hg : packedDigitsBounded q base (n + 1) g = true)
    (hg0 : g % base % q = 1)
    (hsteps : packedFactorialSteps q base n 2 g = true)
    (hproduct : f * g % base % q = 1)
    (hzeros : zeroDigitRows q base n 1 (f * g / base) = List.range' 1 n) :
    ∀ i : Fin (n + 1), packedBernoulliVector q base (n + 1) f i =
      bernoulliModCoeff q i.val := by
  let a := packedBernoulliVector q base (n + 1) f
  let b := packedBernoulliVector q base (n + 1) g
  apply eq_bernoulliModCoeff_of_packed_check q n base hn hbase a b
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
  intro hd
  apply hfn
  have he := eq_bernoulliModCoeff_of_packed_inputs q n base f g hn hb hbase hflen
    hglen hf hg hg0 hsteps hproduct hzeros ⟨n, Nat.lt_succ_self _⟩
  rw [bernoulliModCoeff_eq_zero_of_num_dvd q n hd] at he
  change ((f / base ^ n % base : ℕ) : ZMod q) = 0 at he
  exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp he)

private theorem packedDigitsBounded_add (q base n m value : ℕ) :
    packedDigitsBounded q base (n + m) value =
      (packedDigitsBounded q base n value && packedDigitsBounded q base m (value / base ^ n)) := by
  induction n generalizing value with
  | zero => simp [packedDigitsBounded]
  | succ n ih =>
    rw [show n + 1 + m = n + m + 1 by omega]
    simp only [packedDigitsBounded, ih, Nat.div_div_eq_div_mul, ← pow_succ', Bool.and_assoc]

private theorem packedFactorialSteps_add (q base n m multiplier value : ℕ) :
    packedFactorialSteps q base (n + m) multiplier value =
      (packedFactorialSteps q base n multiplier value &&
        packedFactorialSteps q base m (multiplier + n) (value / base ^ n)) := by
  induction n generalizing multiplier value with
  | zero => simp [packedFactorialSteps]
  | succ n ih =>
    rw [show n + 1 + m = n + m + 1 by omega]
    simp only [packedFactorialSteps, ih, Nat.div_div_eq_div_mul, ← pow_succ', Bool.and_assoc,
      show multiplier + 1 + n = multiplier + (n + 1) by omega]

theorem packedDigitsBounded_mod_pow (q base count value : ℕ) :
    packedDigitsBounded q base count (value % base ^ count) =
      packedDigitsBounded q base count value := by
  induction count generalizing value with
  | zero => rfl
  | succ n ih =>
    simp only [packedDigitsBounded, pow_succ', Nat.mod_mul_right_div_self, ih]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

theorem packedFactorialSteps_mod_pow (q base count multiplier value : ℕ) :
    packedFactorialSteps q base count multiplier (value % base ^ (count + 1)) =
      packedFactorialSteps q base count multiplier value := by
  induction count generalizing multiplier value with
  | zero => rfl
  | succ n ih =>
    simp only [packedFactorialSteps, pow_succ' base (n + 1), Nat.mod_mul_right_div_self, ih]
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : n + 1 ≠ 0)),
      Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]


theorem packedDigitsBounded_join (q base start n m value : ℕ)
    (hl : packedDigitsBounded q base n (value / base ^ start) = true)
    (hh : packedDigitsBounded q base m (value / base ^ (start + n)) = true) :
    packedDigitsBounded q base (n + m) (value / base ^ start) = true := by
  rw [packedDigitsBounded_add, Nat.div_div_eq_div_mul, ← pow_add, hl, hh]
  rfl

theorem packedFactorialSteps_join (q base start n m multiplier value : ℕ)
    (hl : packedFactorialSteps q base n (multiplier + start) (value / base ^ start) = true)
    (hh : packedFactorialSteps q base m (multiplier + (start + n))
      (value / base ^ (start + n)) = true) :
    packedFactorialSteps q base (n + m) (multiplier + start) (value / base ^ start) = true := by
  rw [packedFactorialSteps_add, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_assoc, hl, hh]
  rfl

theorem zeroDigitRows_mod_pow (q base count start packed : ℕ) :
    zeroDigitRows q base count start (packed % base ^ count) =
      zeroDigitRows q base count start packed := by
  induction count generalizing start packed with
  | zero => rfl
  | succ n ih =>
    simp only [zeroDigitRows, pow_succ', Nat.mod_mul_right_div_self, ih]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

theorem zeroDigitRows_join (q base start n m index packed : ℕ)
    (hl : zeroDigitRows q base n (index + start) (packed / base ^ start) =
      List.range' (index + start) n)
    (hh : zeroDigitRows q base m (index + (start + n)) (packed / base ^ (start + n)) =
      List.range' (index + (start + n)) m) :
    zeroDigitRows q base (n + m) (index + start) (packed / base ^ start) =
      List.range' (index + start) (n + m) := by
  rw [zeroDigitRows_add, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_assoc index, hl, hh,
    ← Nat.add_assoc index, List.range'_append_1]

/-- Join certificates with explicit endpoints so elaboration does not have
to normalize a packed value while comparing the two window types. -/
theorem packedDigitsBounded_join_at (q base start n m stop count value : ℕ)
    (hs : start + n = stop) (hc : n + m = count)
    (hl : packedDigitsBounded q base n (value / base ^ start) = true)
    (hh : packedDigitsBounded q base m (value / base ^ stop) = true) :
    packedDigitsBounded q base count (value / base ^ start) = true := by
  subst stop
  subst count
  exact packedDigitsBounded_join q base start n m value hl hh

theorem packedFactorialSteps_join_at (q base start n m stop count multiplier value : ℕ)
    (hs : start + n = stop) (hc : n + m = count)
    (hl : packedFactorialSteps q base n (multiplier + start) (value / base ^ start) = true)
    (hh : packedFactorialSteps q base m (multiplier + stop) (value / base ^ stop) = true) :
    packedFactorialSteps q base count (multiplier + start) (value / base ^ start) = true := by
  subst stop
  subst count
  exact packedFactorialSteps_join q base start n m multiplier value hl hh

theorem zeroDigitRows_join_at (q base start n m stop count index packed : ℕ)
    (hs : start + n = stop) (hc : n + m = count)
    (hl : zeroDigitRows q base n (index + start) (packed / base ^ start) =
      List.range' (index + start) n)
    (hh : zeroDigitRows q base m (index + stop) (packed / base ^ stop) =
      List.range' (index + stop) m) :
    zeroDigitRows q base count (index + start) (packed / base ^ start) =
      List.range' (index + start) count := by
  subst stop
  subst count
  exact zeroDigitRows_join q base start n m index packed hl hh


theorem packedDigitsBounded_at_zero (q base count value : ℕ)
    (h : packedDigitsBounded q base count (value / base ^ 0) = true) :
    packedDigitsBounded q base count value = true := by
  simpa only [pow_zero, Nat.div_one] using h

theorem packedFactorialSteps_at_zero (q base count value : ℕ)
    (h : packedFactorialSteps q base count (2 + 0) (value / base ^ 0) = true) :
    packedFactorialSteps q base count 2 value = true := by
  simpa only [pow_zero, Nat.div_one, Nat.add_zero] using h

theorem zeroDigitRows_at_zero (q base count value : ℕ)
    (h : zeroDigitRows q base count (1 + 0) (value / base ^ 0) = List.range' (1 + 0) count) :
    zeroDigitRows q base count 1 value = List.range' 1 count := by
  simpa only [pow_zero, Nat.div_one, Nat.add_zero] using h

end OMA.A284760
