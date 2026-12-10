import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace A249609

def bitCount (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private theorem count_one_eq_sum (bits : List ℕ) (h : ∀ b ∈ bits, b < 2) :
    bits.count 1 = bits.sum := by
  induction bits with
  | nil => simp
  | cons b bits ih =>
      have hb := h b (by simp)
      have ht := ih (fun x hx => h x (by simp [hx]))
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> simp [ht, Nat.add_comm]

private theorem bitCount_ofDigits (bits : List ℕ) (h : ∀ b ∈ bits, b < 2) :
    bitCount (Nat.ofDigits 2 bits) = bits.count 1 := by
  unfold bitCount
  rw [count_one_eq_sum _ (fun b hb => Nat.digits_lt_base (by decide : 1 < 2) hb),
    count_one_eq_sum bits h]
  exact Nat.sum_digits_ofDigits_eq_sum (by decide : 1 < 2) ⟨rfl, h⟩

theorem bitCount_blocks {low high width : ℕ} (h : low < 2 ^ width) :
    bitCount (low + 2 ^ width * high) = bitCount low + bitCount high := by
  let word := Nat.digitsAppend 2 width low
  have hlen : word.length = width := Nat.length_digitsAppend (by decide) width h
  have hvalue : Nat.ofDigits 2 word = low := by
    simp [word, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hjoin : Nat.ofDigits 2 (word ++ Nat.digits 2 high) = low + 2 ^ width * high := by
    rw [Nat.ofDigits_append, hlen, hvalue, Nat.ofDigits_digits]
  rw [← hjoin, bitCount_ofDigits, List.count_append, bitCount]
  · simp [word, Nat.digitsAppend, List.count_append, List.count_replicate, bitCount]
  · intro b hb
    rcases List.mem_append.mp hb with hw | hh
    · exact Nat.lt_of_mem_digitsAppend (by decide : 1 < 2) width b hw
    · exact Nat.digits_lt_base (by decide : 1 < 2) hh

/-- Two identical added binary blocks preserve popcount parity. -/
theorem bitCount_repeat_block_parity {low block width period : ℕ}
    (hlow : low < 2 ^ width) (hblock : block < 2 ^ period) :
    bitCount (low + 2 ^ width * (block + 2 ^ period * block)) % 2 = bitCount low % 2 := by
  rw [bitCount_blocks hlow, bitCount_blocks hblock]
  omega

/-- The extra numerator in a repeated-block division step leaves the quotient parity unchanged. -/
theorem bitCount_quotient_repeat_parity {raw divisor block width period : ℕ}
    (hdivisor : 0 < divisor) (hraw : raw < 2 ^ width * divisor)
    (hblock : block < 2 ^ period) :
    bitCount ((raw + 2 ^ width * (block + 2 ^ period * block) * divisor) / divisor) % 2 =
      bitCount (raw / divisor) % 2 := by
  rw [Nat.add_mul_div_right _ _ hdivisor]
  exact bitCount_repeat_block_parity ((Nat.div_lt_iff_lt_mul hdivisor).mpr hraw) hblock

private theorem doubled_period_difference (period : ℕ) :
    2 ^ (period + period) - 1 = (2 ^ period - 1) * (1 + 2 ^ period) := by
  have hp : 1 ≤ (2 : ℕ) ^ period := Nat.one_le_pow _ _ (by decide)
  have hp2 : 1 ≤ (2 : ℕ) ^ (period + period) := Nat.one_le_pow _ _ (by decide)
  zify [hp, hp2]
  rw [pow_add]
  ring

/-- The extra numerator in a repeated-block division step leaves the remainder unchanged. -/
theorem remainder_quotient_period {raw divisor leading width period : ℕ}
    (hperiod : divisor ∣ 2 ^ period - 1) :
    (raw + leading * 2 ^ width * (2 ^ (period + period) - 1)) % divisor =
      raw % divisor := by
  obtain ⟨factor, hf⟩ := hperiod
  rw [doubled_period_difference, hf]
  have hmul : leading * 2 ^ width * (divisor * factor * (1 + 2 ^ period)) =
      (leading * 2 ^ width * factor * (1 + 2 ^ period)) * divisor := by ring
  rw [hmul, Nat.add_mul_mod_self_right]

/-- A doubled exponent period has no effect on a single quotient digit's parity. -/
theorem bitCount_quotient_period {raw divisor leading width period : ℕ}
    (hdivisor : 0 < divisor) (hraw : raw < 2 ^ width * divisor)
    (hleading : leading ≤ divisor) (hperiod : divisor ∣ 2 ^ period - 1) :
    bitCount ((raw + leading * 2 ^ width * (2 ^ (period + period) - 1)) / divisor) % 2 =
      bitCount (raw / divisor) % 2 := by
  obtain ⟨factor, hf⟩ := hperiod
  have hb : leading * factor < 2 ^ period := by
    calc
      leading * factor ≤ divisor * factor := Nat.mul_le_mul_right _ hleading
      _ = 2 ^ period - 1 := hf.symm
      _ < 2 ^ period := by
        have hp : 0 < (2 : ℕ) ^ period := by positivity
        omega
  have heq : leading * 2 ^ width * (2 ^ (period + period) - 1) =
      2 ^ width * (leading * factor + 2 ^ period * (leading * factor)) * divisor := by
    rw [doubled_period_difference, hf]
    ring
  rw [heq]
  exact bitCount_quotient_repeat_parity hdivisor hraw hb

/-- The parity sum of the quotient digits, processing input digits most significant first. -/
def divisionParity (base divisor : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | digit :: digits, remainder =>
    let raw := remainder * base + digit
    (bitCount (raw / divisor) + divisionParity base divisor digits (raw % divisor)) % 2

/-- Horner evaluation and long division compute the same quotient popcount parity. -/
theorem bitCount_foldl_div {width divisor : ℕ} (hdivisor : 0 < divisor)
    (digits : List ℕ) (hdigits : ∀ digit ∈ digits, digit < 2 ^ width) (seed : ℕ) :
    bitCount (digits.foldl (fun value digit => value * 2 ^ width + digit) seed / divisor) % 2 =
      (bitCount (seed / divisor) +
        divisionParity (2 ^ width) divisor digits (seed % divisor)) % 2 := by
  induction digits generalizing seed with
  | nil => simp [divisionParity]
  | cons digit digits ih =>
      have hd := hdigits digit (by simp)
      have ht := fun d (hm : d ∈ digits) => hdigits d (by simp [hm])
      let raw := seed % divisor * 2 ^ width + digit
      have hraw : raw < 2 ^ width * divisor := by
        have hrem := Nat.mod_lt seed hdivisor
        calc
          raw < (seed % divisor + 1) * 2 ^ width := by
            dsimp [raw]
            rw [Nat.add_mul, one_mul]
            omega
          _ ≤ divisor * 2 ^ width := Nat.mul_le_mul_right _ (by omega)
          _ = _ := Nat.mul_comm _ _
      have hsplit : seed * 2 ^ width + digit = raw + 2 ^ width * (seed / divisor) * divisor := by
        conv_lhs => rw [← Nat.mod_add_div seed divisor]
        dsimp [raw]
        ring
      simp only [List.foldl_cons, divisionParity]
      rw [ih ht, hsplit, Nat.add_mul_div_right _ _ hdivisor, Nat.add_mul_mod_self_right,
        bitCount_blocks ((Nat.div_lt_iff_lt_mul hdivisor).mpr hraw)]
      dsimp [raw]
      omega

private theorem widened_base (width period : ℕ) :
    2 ^ (width + (period + period)) =
      2 ^ width + 2 ^ width * (2 ^ (period + period) - 1) := by
  have hpositive : 0 < (2 : ℕ) ^ (period + period) := by positivity
  have hone : 2 ^ (period + period) = 1 + ((2 : ℕ) ^ (period + period) - 1) := by omega
  rw [pow_add]
  conv_lhs => rw [hone, Nat.mul_add, mul_one]

/-- Each pair records a digit at the original width and its borrow flag. -/
theorem divisionParity_period {width period divisor : ℕ}
    (hdivisor : 0 < divisor) (hperiod : divisor ∣ 2 ^ period - 1)
    (digits : List (ℕ × ℕ))
    (hdigits : ∀ entry ∈ digits, entry.1 < 2 ^ width ∧ entry.2 ≤ 1)
    {remainder : ℕ} (hrem : remainder < divisor) :
    divisionParity (2 ^ (width + (period + period))) divisor
        (digits.map fun entry => entry.1 + entry.2 * 2 ^ width * (2 ^ (period + period) - 1))
        remainder =
      divisionParity (2 ^ width) divisor (digits.map Prod.fst) remainder := by
  induction digits generalizing remainder with
  | nil => rfl
  | cons entry digits ih =>
      have he := hdigits entry (by simp)
      have ht := fun e (hm : e ∈ digits) => hdigits e (by simp [hm])
      have hraw : remainder * 2 ^ width + entry.1 < 2 ^ width * divisor := by
        calc
          _ < (remainder + 1) * 2 ^ width := by rw [Nat.add_mul, one_mul]; omega
          _ ≤ divisor * 2 ^ width := Nat.mul_le_mul_right _ (by omega)
          _ = _ := Nat.mul_comm _ _
      have hlead : remainder + entry.2 ≤ divisor := by omega
      have hshift :
          remainder * 2 ^ (width + (period + period)) +
              (entry.1 + entry.2 * 2 ^ width * (2 ^ (period + period) - 1)) =
            remainder * 2 ^ width + entry.1 +
              (remainder + entry.2) * 2 ^ width * (2 ^ (period + period) - 1) := by
        rw [widened_base]
        ring
      simp only [List.map_cons, divisionParity]
      rw [hshift, remainder_quotient_period hperiod,
        ih ht (Nat.mod_lt _ hdivisor)]
      have hstep := bitCount_quotient_period hdivisor hraw hlead hperiod
      omega

/-- The normalized rows give quotients with the same binary popcount parity. -/
theorem bitCount_row_period {width period divisor : ℕ}
    (hdivisor : 0 < divisor) (hperiod : divisor ∣ 2 ^ period - 1)
    (digits : List (ℕ × ℕ))
    (hdigits : ∀ entry ∈ digits, entry.1 < 2 ^ width ∧ entry.2 ≤ 1) :
    bitCount ((digits.map fun entry => entry.1 + entry.2 * 2 ^ width *
        (2 ^ (period + period) - 1)).foldl
        (fun value digit => value * 2 ^ (width + (period + period)) + digit) 0 / divisor) % 2 =
      bitCount ((digits.map Prod.fst).foldl
        (fun value digit => value * 2 ^ width + digit) 0 / divisor) % 2 := by
  rw [bitCount_foldl_div hdivisor, bitCount_foldl_div hdivisor]
  · simp only [Nat.zero_div, Nat.zero_mod]
    rw [divisionParity_period hdivisor hperiod digits hdigits hdivisor]
  · intro digit hm
    obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hm
    exact (hdigits entry he).1
  · intro digit hm
    obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hlow, hflag⟩ := hdigits entry he
    have hextra : entry.2 * 2 ^ width * (2 ^ (period + period) - 1) ≤
        2 ^ width * (2 ^ (period + period) - 1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (period + period) - 1)
        (Nat.mul_le_mul_right (2 ^ width) hflag)
    rw [widened_base]
    omega

/-- Normalize from the least significant coefficient. Each output stores the
adjusted signed coefficient and its outgoing borrow flag. -/
def signedBlocks : List ℤ → ℤ → List (ℤ × ℕ) × ℤ
  | [], carry => ([], carry)
  | coefficient :: coefficients, carry =>
    let adjusted := coefficient + carry
    let borrow : ℕ := if adjusted < 0 then 1 else 0
    let (tail, finalCarry) := signedBlocks coefficients (- (borrow : ℤ))
    ((adjusted, borrow) :: tail, finalCarry)

def evalCoefficients (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | coefficient :: coefficients => coefficient + base * evalCoefficients base coefficients

private def signedDigit (base : ℤ) (entry : ℤ × ℕ) : ℤ :=
  entry.1 + (entry.2 : ℤ) * base

private theorem signedBlocks_value (base : ℤ) (coefficients : List ℤ) (carry : ℤ) :
    evalCoefficients base ((signedBlocks coefficients carry).1.map (signedDigit base)) +
        (signedBlocks coefficients carry).2 * base ^ coefficients.length =
      evalCoefficients base coefficients + carry := by
  induction coefficients generalizing carry with
  | nil => simp [signedBlocks, evalCoefficients]
  | cons coefficient coefficients ih =>
      let borrow : ℕ := if coefficient + carry < 0 then 1 else 0
      have ht := ih (- (borrow : ℤ))
      change signedDigit base (coefficient + carry, borrow) + base *
          evalCoefficients base ((signedBlocks coefficients (-(borrow : ℤ))).1.map (signedDigit base)) +
          (signedBlocks coefficients (-(borrow : ℤ))).2 * base ^ (coefficients.length + 1) =
        coefficient + base * evalCoefficients base coefficients + carry
      unfold signedDigit at ht ⊢
      rw [pow_succ]
      linear_combination base * ht

private theorem signedBlocks_bounds {base : ℤ}
    (coefficients : List ℤ) (hcoefficients : ∀ c ∈ coefficients, 1 - base ≤ c ∧ c < base)
    (carry : ℤ) (hcarry : -1 ≤ carry ∧ carry ≤ 0) :
    (∀ entry ∈ (signedBlocks coefficients carry).1,
      0 ≤ signedDigit base entry ∧ signedDigit base entry < base ∧ entry.2 ≤ 1) ∧
    (-1 ≤ (signedBlocks coefficients carry).2 ∧ (signedBlocks coefficients carry).2 ≤ 0) := by
  induction coefficients generalizing carry with
  | nil => simpa [signedBlocks]
  | cons coefficient coefficients ih =>
      have hc := hcoefficients coefficient (by simp)
      have ht := fun c (hm : c ∈ coefficients) => hcoefficients c (by simp [hm])
      simp only [signedBlocks]
      split
      · rename_i hnegative
        have htail := ih ht (-1) (by omega)
        refine ⟨?_, htail.2⟩
        intro entry he
        rcases List.mem_cons.mp he with he | he
        · subst entry
          simp [signedDigit]
          omega
        · exact htail.1 _ he
      · rename_i hnonnegative
        have htail := ih ht 0 (by omega)
        refine ⟨?_, htail.2⟩
        intro entry he
        rcases List.mem_cons.mp he with he | he
        · subst entry
          simp [signedDigit]
          omega
        · exact htail.1 _ he

private theorem signedBlocks_length (coefficients : List ℤ) (carry : ℤ) :
    (signedBlocks coefficients carry).1.length = coefficients.length := by
  induction coefficients generalizing carry with
  | nil => rfl
  | cons coefficient coefficients ih =>
      simp [signedBlocks, ih]

private theorem evalCoefficients_bound {base : ℤ} (hbase : 0 < base) (digits : List ℤ)
    (hdigits : ∀ digit ∈ digits, digit < base) :
    evalCoefficients base digits < base ^ digits.length := by
  induction digits with
  | nil => simp [evalCoefficients]
  | cons digit digits ih =>
      have hd := hdigits digit (by simp)
      have ht := ih (fun d hm => hdigits d (by simp [hm]))
      have hm := mul_le_mul_of_nonneg_left (show evalCoefficients base digits ≤
        base ^ digits.length - 1 by omega) hbase.le
      simp only [evalCoefficients, List.length_cons, pow_succ]
      nlinarith only [hd, hm]

/-- A nonnegative polynomial value has no final borrow after normalization. -/
theorem signedBlocks_normalized {base : ℤ} (hbase : 0 < base)
    (coefficients : List ℤ) (hcoefficients : ∀ c ∈ coefficients, 1 - base ≤ c ∧ c < base)
    (hvalue : 0 ≤ evalCoefficients base coefficients) :
    evalCoefficients base ((signedBlocks coefficients 0).1.map (signedDigit base)) =
      evalCoefficients base coefficients := by
  have hb := signedBlocks_bounds coefficients hcoefficients 0 (by omega)
  have he := signedBlocks_value base coefficients 0
  have hl := evalCoefficients_bound hbase _ (fun d hm => by
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hm
    exact (hb.1 entry hentry).2.1)
  rw [List.length_map, signedBlocks_length] at hl
  have hzero : (signedBlocks coefficients 0).2 = 0 := by
    have hc : (signedBlocks coefficients 0).2 = -1 ∨ (signedBlocks coefficients 0).2 = 0 := by
      omega
    rcases hc with hneg | hzero
    · rw [hneg, neg_one_mul] at he
      omega
    · exact hzero
  simpa [hzero] using he

private theorem foldl_reverse_eval (base : ℕ) (digits : List ℕ) (seed : ℕ) :
    (↑(digits.reverse.foldl (fun value digit => value * base + digit) seed) : ℤ) =
      evalCoefficients base (digits.map Int.ofNat) +
        (seed : ℤ) * (base : ℤ) ^ digits.length := by
  induction digits with
  | nil => simp [evalCoefficients]
  | cons digit digits ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.cast_add, Nat.cast_mul, ih, List.map_cons, evalCoefficients, List.length_cons, pow_succ]
      ring_nf
      rfl

/-- The nonnegative polynomial value can be packed as natural digits. -/
theorem signedBlocks_pack {base : ℕ} (hbase : 0 < base)
    (coefficients : List ℤ)
    (hcoefficients : ∀ c ∈ coefficients, 1 - (base : ℤ) ≤ c ∧ c < base)
    (hvalue : 0 ≤ evalCoefficients base coefficients) :
    (((signedBlocks coefficients 0).1.map fun entry => (signedDigit base entry).toNat).reverse.foldl
        (fun value digit => value * base + digit) 0 : ℕ) =
      (evalCoefficients base coefficients).toNat := by
  have hb := (signedBlocks_bounds coefficients hcoefficients 0 (by omega)).1
  have hmap : (((signedBlocks coefficients 0).1.map fun entry => (signedDigit base entry).toNat).map
      Int.ofNat) = (signedBlocks coefficients 0).1.map (signedDigit base) := by
    rw [List.map_map]
    exact List.map_congr_left (fun entry he => Int.toNat_of_nonneg (hb entry he).1)
  apply Int.ofNat_inj.mp
  rw [foldl_reverse_eval, hmap, Nat.cast_zero, zero_mul, add_zero,
    signedBlocks_normalized (by exact_mod_cast hbase) coefficients hcoefficients hvalue,
    Int.toNat_of_nonneg hvalue]

/-- The quotient popcount of a bounded signed polynomial is periodic in the
exponent of its power-of-two evaluation point. -/
theorem bitCount_polynomial_period {width period divisor : ℕ}
    (hdivisor : 0 < divisor) (hperiod : divisor ∣ 2 ^ period - 1)
    (coefficients : List ℤ)
    (hcoefficients : ∀ c ∈ coefficients, 1 - (2 : ℤ) ^ width ≤ c ∧ c < 2 ^ width)
    (hlow : 0 ≤ evalCoefficients (2 ^ width) coefficients)
    (hhigh : 0 ≤ evalCoefficients (2 ^ (width + (period + period))) coefficients) :
    bitCount ((evalCoefficients (2 ^ (width + (period + period))) coefficients).toNat /
        divisor) % 2 =
      bitCount ((evalCoefficients (2 ^ width) coefficients).toNat / divisor) % 2 := by
  let base : ℕ := 2 ^ width
  let wide : ℕ := 2 ^ (width + (period + period))
  let delta : ℕ := base * (2 ^ (period + period) - 1)
  have hw : wide = base + delta := widened_base width period
  have hc : ∀ c ∈ coefficients, 1 - (base : ℤ) ≤ c ∧ c < base := by
    simpa [base] using hcoefficients
  have hcwide : ∀ c ∈ coefficients, 1 - (wide : ℤ) ≤ c ∧ c < wide := by
    intro c hm
    obtain ⟨hl, hh⟩ := hc c hm
    have hle : (base : ℤ) ≤ (wide : ℤ) := by exact_mod_cast (show base ≤ wide by omega)
    omega
  have hsmall : 0 ≤ evalCoefficients base coefficients := by simpa [base] using hlow
  have hlarge : 0 ≤ evalCoefficients wide coefficients := by simpa [wide] using hhigh
  let entries := (signedBlocks coefficients 0).1
  let row := entries.reverse.map fun e => ((signedDigit base e).toNat, e.2)
  have hb := (signedBlocks_bounds coefficients hc 0 (by omega)).1
  have hr : ∀ e ∈ row, e.1 < 2 ^ width ∧ e.2 ≤ 1 := by
    intro e he
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp he
    obtain ⟨hn, hu, hf⟩ := hb entry (List.mem_reverse.mp hm)
    constructor
    · change (signedDigit base entry).toNat < base
      exact_mod_cast (show ((signedDigit base entry).toNat : ℤ) < (base : ℤ) by
        rwa [Int.toNat_of_nonneg hn])
    · exact hf
  have hshift : ∀ e ∈ entries.reverse,
      (signedDigit wide e).toNat =
        (signedDigit base e).toNat + e.2 * 2 ^ width * (2 ^ (period + period) - 1) := by
    intro e he
    have hn := (hb e (List.mem_reverse.mp he)).1
    have hi : signedDigit wide e = signedDigit base e + (e.2 : ℤ) * (delta : ℤ) := by
      unfold signedDigit
      rw [hw, Nat.cast_add, mul_add, add_assoc]
    rw [hi, Int.toNat_add hn (by positivity)]
    rw [← Nat.cast_mul, Int.toNat_natCast]
    simp [delta, base, mul_assoc]
  have hrowLow : row.map Prod.fst =
      (entries.map fun e => (signedDigit base e).toNat).reverse := by
    simp [row, List.map_map, List.map_reverse]
  have hrowHigh :
      row.map (fun entry => entry.1 + entry.2 * 2 ^ width * (2 ^ (period + period) - 1)) =
        (entries.map fun e => (signedDigit wide e).toNat).reverse := by
    dsimp only [row]
    rw [← List.map_reverse, List.map_map]
    exact List.map_congr_left (fun e he => (hshift e he).symm)
  have h := bitCount_row_period hdivisor hperiod row hr
  rw [hrowLow, hrowHigh] at h
  change bitCount ((evalCoefficients wide coefficients).toNat / divisor) % 2 =
    bitCount ((evalCoefficients base coefficients).toNat / divisor) % 2
  rw [← signedBlocks_pack (show 0 < wide by positivity) coefficients hcwide hlarge,
    ← signedBlocks_pack (show 0 < base by positivity) coefficients hc hsmall]
  exact h

private def addConstant (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | a :: as => (c + a) :: as

private def mulLinear (root : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (-root * a) :: addConstant a (mulLinear root as)

/-- Coefficients of the product of `X + offset - i` for `0 ≤ i < k`. -/
def fallingCoefficients (offset : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => mulLinear ((k : ℤ) - offset) (fallingCoefficients offset k)

private theorem addConstant_eval (base c : ℤ) (cs : List ℤ) :
    evalCoefficients base (addConstant c cs) = c + evalCoefficients base cs := by
  cases cs <;> simp [addConstant, evalCoefficients, add_assoc]

private theorem mulLinear_eval (base root : ℤ) (cs : List ℤ) :
    evalCoefficients base (mulLinear root cs) = (base - root) * evalCoefficients base cs := by
  induction cs with
  | nil => simp [evalCoefficients, mulLinear]
  | cons a as ih =>
      simp only [mulLinear, evalCoefficients, addConstant_eval, ih]
      ring

theorem fallingCoefficients_eval (base offset k : ℕ) (hk : k ≤ base + offset) :
    evalCoefficients base (fallingCoefficients offset k) =
      ((base + offset).descFactorial k : ℤ) := by
  induction k with
  | zero => simp [fallingCoefficients, evalCoefficients]
  | succ k ih =>
      simp only [fallingCoefficients, mulLinear_eval, Nat.descFactorial_succ, Nat.cast_mul]
      rw [ih (by omega), Nat.cast_sub (show k ≤ base + offset by omega), Nat.cast_add]
      ring

private theorem bitCount_choose_factor {base offset k divisor shift : ℕ}
    (hk : k ≤ base + offset) (hdivisor : 0 < divisor)
    (hfactor : k.factorial = 2 ^ shift * divisor) :
    bitCount ((evalCoefficients base (fallingCoefficients offset k)).toNat / divisor) =
      bitCount ((base + offset).choose k) := by
  rw [fallingCoefficients_eval base offset k hk, Int.toNat_natCast,
    Nat.descFactorial_eq_factorial_mul_choose, hfactor]
  have hm : 2 ^ shift * divisor * (base + offset).choose k =
      (2 ^ shift * (base + offset).choose k) * divisor := by ring
  rw [hm, Nat.mul_div_cancel _ hdivisor]
  simpa [bitCount] using
    (bitCount_blocks (low := 0) (high := (base + offset).choose k) (width := shift)
      (by positivity))

/-- For a fixed offset and column, the popcount parity of a binomial coefficient
is unchanged by a doubled period of two modulo the odd factorial part. -/
theorem bitCount_choose_period {width period offset k divisor shift : ℕ}
    (hk : k ≤ 2 ^ width + offset) (hdivisor : 0 < divisor)
    (hfactor : k.factorial = 2 ^ shift * divisor) (hperiod : divisor ∣ 2 ^ period - 1)
    (hcoefficients : ∀ c ∈ fallingCoefficients offset k,
      1 - (2 : ℤ) ^ width ≤ c ∧ c < 2 ^ width) :
    bitCount ((2 ^ (width + (period + period)) + offset).choose k) % 2 =
      bitCount ((2 ^ width + offset).choose k) % 2 := by
  have hwide : k ≤ 2 ^ (width + (period + period)) + offset := by
    rw [widened_base]
    omega
  have hnonnegative (base : ℕ) (h : k ≤ base + offset) :
      0 ≤ evalCoefficients base (fallingCoefficients offset k) := by
    rw [fallingCoefficients_eval base offset k h]
    positivity
  have hlo : 0 ≤ evalCoefficients ((2 : ℤ) ^ width) (fallingCoefficients offset k) := by
    simpa using hnonnegative (2 ^ width) hk
  have hhi : 0 ≤ evalCoefficients ((2 : ℤ) ^ (width + (period + period)))
      (fallingCoefficients offset k) := by
    simpa using hnonnegative (2 ^ (width + (period + period))) hwide
  have h := bitCount_polynomial_period hdivisor hperiod _ hcoefficients hlo hhi
  have hcast : bitCount ((evalCoefficients ((2 ^ (width + (period + period)) : ℕ) : ℤ)
      (fallingCoefficients offset k)).toNat / divisor) % 2 =
      bitCount ((evalCoefficients ((2 ^ width : ℕ) : ℤ)
        (fallingCoefficients offset k)).toNat / divisor) % 2 := by simpa using h
  rw [bitCount_choose_factor hwide hdivisor hfactor,
    bitCount_choose_factor hk hdivisor hfactor] at hcast
  exact hcast

private theorem initial_column_period (e k : ℕ) (he : 14 ≤ e) (hk : k ∈ List.range' 2 7) :
    bitCount ((2 ^ (e + 24)).choose k) % 2 = bitCount ((2 ^ e).choose k) % 2 := by
  obtain ⟨hl, hh⟩ := List.mem_range'_1.mp hk
  have hb : (2 : ℕ) ^ 14 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hbi : (2 : ℤ) ^ 14 ≤ 2 ^ e := by exact_mod_cast hb
  have hkn : k ≤ 2 ^ e + 0 := by omega
  have applyPeriod (divisor shift : ℕ) (hd : 0 < divisor)
      (hf : k.factorial = 2 ^ shift * divisor) (hp : divisor ∣ 2 ^ 12 - 1)
      (hc : ∀ c ∈ fallingCoefficients 0 k, 1 - (2 : ℤ) ^ 14 ≤ c ∧ c < 2 ^ 14) :
      bitCount ((2 ^ (e + 24)).choose k) % 2 = bitCount ((2 ^ e).choose k) % 2 := by
    simpa using bitCount_choose_period (period := 12) hkn hd hf hp
      (fun c hm => by have := hc c hm; omega)
  interval_cases k
  · exact applyPeriod 1 1 (by decide) (by decide) (by decide) (by decide)
  · exact applyPeriod 3 1 (by decide) (by decide) (by decide) (by decide)
  · exact applyPeriod 3 3 (by decide) (by decide) (by decide) (by decide)
  · exact applyPeriod 15 3 (by decide) (by decide) (by decide) (by decide)
  · exact applyPeriod 45 4 (by decide) (by decide) (by decide) (by decide)
  · exact applyPeriod 315 4 (by decide) (by decide) (by decide) (by decide)
  · exact applyPeriod 315 7 (by decide) (by decide) (by decide) (by decide)

def initialColumns (e : ℕ) : Bool :=
  (List.range' 2 7).all fun k => bitCount ((2 ^ e).choose k) % 2 == 1

private theorem initialColumns_period (e : ℕ) (he : 14 ≤ e) :
    initialColumns (e + 24) = initialColumns e := by
  unfold initialColumns
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro h k hk
  · rw [← initial_column_period e k he hk]; exact h k hk
  · rw [initial_column_period e k he hk]; exact h k hk

private def initialColumnsFast (e : ℕ) : Bool :=
  (List.range' 2 7).all fun k => bitCount ((2 ^ e).descFactorial k / k.factorial) % 2 == 1

private theorem initialColumns_eq_fast (e : ℕ) : initialColumns e = initialColumnsFast e := by
  simp only [initialColumns, initialColumnsFast, Nat.choose_eq_descFactorial_div_factorial]

set_option maxRecDepth 8192 in
/-- Exactly one power-of-two exponent class passes columns two through eight. -/
theorem power_initial_columns (e : ℕ) (he : 5 ≤ e) :
    initialColumns e = true ↔ e % 24 = 17 := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
      by_cases hs : e < 38
      · have certificate : ∀ n : Fin 38, 5 ≤ n.val →
            (initialColumnsFast n.val = true ↔ n.val % 24 = 17) := by decide +kernel
        rw [initialColumns_eq_fast]
        exact certificate ⟨e, hs⟩ he
      · have hr : 14 ≤ e - 24 := by omega
        have hstep := initialColumns_period (e - 24) hr
        have hsum : e - 24 + 24 = e := by omega
        rw [hsum] at hstep
        rw [hstep, ih (e - 24) (by omega) (by omega)]
        omega

private theorem ninth_column_period (e : ℕ) (he : 17 ≤ e) :
    bitCount ((2 ^ (e + 216)).choose 9) % 2 = bitCount ((2 ^ e).choose 9) % 2 := by
  have hb : (2 : ℕ) ^ 17 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hbi : (2 : ℤ) ^ 17 ≤ 2 ^ e := by exact_mod_cast hb
  have hkn : 9 ≤ 2 ^ e + 0 := by omega
  have hc : ∀ c ∈ fallingCoefficients 0 9, 1 - (2 : ℤ) ^ 17 ≤ c ∧ c < 2 ^ 17 := by decide
  simpa using bitCount_choose_period (period := 108) (divisor := 2835) (shift := 7)
    hkn (by decide) (by decide) (by decide) (fun c hm => by have := hc c hm; omega)

def ninthSurvivors : List ℕ := [89, 113, 137, 209]

set_option maxRecDepth 8192 in
/-- Among power-of-two rows that pass columns two through eight, column nine
leaves four exponent classes modulo 216. -/
theorem power_ninth_column (e : ℕ) (he : 17 ≤ e) (hr : e % 24 = 17) :
    bitCount ((2 ^ e).choose 9) % 2 = 1 ↔ e % 216 ∈ ninthSurvivors := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
      by_cases hs : e < 216
      · have certificate : ∀ t : Fin 9,
            bitCount ((2 ^ (17 + 24 * t.val)).descFactorial 9 / Nat.factorial 9) % 2 = 1 ↔
              17 + 24 * t.val ∈ ninthSurvivors := by decide +kernel
        have ht : e / 24 < 9 := by omega
        have heq : 17 + 24 * (e / 24) = e := by omega
        have h := certificate ⟨e / 24, ht⟩
        change bitCount ((2 ^ (17 + 24 * (e / 24))).descFactorial 9 / Nat.factorial 9) % 2 = 1 ↔
          17 + 24 * (e / 24) ∈ ninthSurvivors at h
        rw [heq, ← Nat.choose_eq_descFactorial_div_factorial] at h
        simpa [Nat.mod_eq_of_lt hs] using h
      · have ht : 17 ≤ e - 216 := by omega
        have hstep := ninth_column_period (e - 216) ht
        rw [show e - 216 + 216 = e by omega] at hstep
        rw [hstep, ih (e - 216) (by omega) ht (by omega),
          show (e - 216) % 216 = e % 216 by omega]

def tenthSurvivors : List ℕ := [89, 113, 209, 305, 545, 641, 737, 761, 1001]

private theorem tenth_column_period (e : ℕ) (he : 21 ≤ e) :
    bitCount ((2 ^ (e + 1080)).choose 10) % 2 = bitCount ((2 ^ e).choose 10) % 2 := by
  have hb : (2 : ℕ) ^ 21 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hbi : (2 : ℤ) ^ 21 ≤ 2 ^ e := by exact_mod_cast hb
  have hkn : 10 ≤ 2 ^ e + 0 := by omega
  have hc : ∀ c ∈ fallingCoefficients 0 10, 1 - (2 : ℤ) ^ 21 ≤ c ∧ c < 2 ^ 21 := by decide
  simpa using bitCount_choose_period (period := 540) (divisor := 14175) (shift := 8)
    hkn (by decide) (by decide) (by decide +kernel) (fun c hm => by have := hc c hm; omega)

private def bitCountChunked : ℕ → ℕ → ℕ
  | 0, n => bitCount n
  | depth + 1, n =>
    let base := 2 ^ (128 * 2 ^ depth)
    bitCountChunked depth (n % base) + bitCountChunked depth (n / base)

private theorem bitCountChunked_eq (depth n : ℕ) : bitCountChunked depth n = bitCount n := by
  induction depth generalizing n with
  | zero => rfl
  | succ depth ih =>
    simp only [bitCountChunked, ih]
    symm
    conv_lhs => rw [← Nat.mod_add_div n (2 ^ (128 * 2 ^ depth))]
    exact bitCount_blocks (Nat.mod_lt _ (by positivity))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem tenth_certificate (r : ℕ) (hr : r ∈ ninthSurvivors) (t : Fin 5) :
    bitCount ((2 ^ (r + 216 * t.val)).descFactorial 10 / Nat.factorial 10) % 2 = 1 ↔
      r + 216 * t.val ∈ tenthSurvivors := by
  simp only [ninthSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rw [← bitCountChunked_eq 7]
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases t <;> decide +kernel

set_option maxRecDepth 8192 in
/-- Column ten leaves nine exponent classes among the rows that pass column nine. -/
theorem power_tenth_column (e : ℕ) (hr : e % 216 ∈ ninthSurvivors) :
    bitCount ((2 ^ e).choose 10) % 2 = 1 ↔ e % 1080 ∈ tenthSurvivors := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
      by_cases hs : e < 1080
      · have ht : e / 216 < 5 := by omega
        have h := tenth_certificate (e % 216) hr ⟨e / 216, ht⟩
        change bitCount ((2 ^ (e % 216 + 216 * (e / 216))).descFactorial 10 /
          Nat.factorial 10) % 2 = 1 ↔ e % 216 + 216 * (e / 216) ∈ tenthSurvivors at h
        rw [Nat.mod_add_div, ← Nat.choose_eq_descFactorial_div_factorial] at h
        simpa [Nat.mod_eq_of_lt hs] using h
      · have hm : (e - 1080) % 216 = e % 216 := by omega
        have hmin : 89 ≤ e % 216 := by
          simp only [ninthSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hr
          omega
        have ht : 21 ≤ e - 1080 := by omega
        have hstep := tenth_column_period (e - 1080) ht
        rw [show e - 1080 + 1080 = e by omega] at hstep
        have hprev : (e - 1080) % 216 ∈ ninthSurvivors := by rwa [hm]
        rw [hstep, ih (e - 1080) (by omega) hprev,
          show (e - 1080) % 1080 = e % 1080 by omega]

def eleventhSurvivors : List ℕ := [209, 305, 545, 641, 761]

private theorem eleventh_column_period (e : ℕ) (he : 24 ≤ e) :
    bitCount ((2 ^ (e + 1080)).choose 11) % 2 = bitCount ((2 ^ e).choose 11) % 2 := by
  have hb : (2 : ℕ) ^ 24 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hbi : (2 : ℤ) ^ 24 ≤ 2 ^ e := by exact_mod_cast hb
  have hkn : 11 ≤ 2 ^ e + 0 := by omega
  have hc : ∀ c ∈ fallingCoefficients 0 11, 1 - (2 : ℤ) ^ 24 ≤ c ∧ c < 2 ^ 24 := by decide
  simpa using bitCount_choose_period (period := 540) (divisor := 155925) (shift := 8)
    hkn (by decide) (by decide) (by decide +kernel) (fun c hm => by have := hc c hm; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem eleventh_certificate (r : ℕ) (hr : r ∈ tenthSurvivors) :
    bitCount ((2 ^ r).descFactorial 11 / Nat.factorial 11) % 2 = 1 ↔
      r ∈ eleventhSurvivors := by
  rw [← bitCountChunked_eq 7]
  simp only [tenthSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Column eleven leaves five of the nine exponent classes that pass column ten. -/
theorem power_eleventh_column (e : ℕ) (hr : e % 1080 ∈ tenthSurvivors) :
    bitCount ((2 ^ e).choose 11) % 2 = 1 ↔ e % 1080 ∈ eleventhSurvivors := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
      have hmin : ∀ r ∈ tenthSurvivors, 24 ≤ r := by decide
      have hb := hmin _ hr
      by_cases hs : e < 1080
      · rw [Nat.mod_eq_of_lt hs] at hr ⊢
        rw [Nat.choose_eq_descFactorial_div_factorial (2 ^ e) 11]
        exact eleventh_certificate e hr
      · have hm : (e - 1080) % 1080 = e % 1080 := by omega
        have hprev : (e - 1080) % 1080 ∈ tenthSurvivors := by rwa [hm]
        have hstep := eleventh_column_period (e - 1080) (by omega)
        rw [show e - 1080 + 1080 = e by omega] at hstep
        rw [hstep, ih (e - 1080) (by omega) hprev, hm]

def thirteenthSurvivors : List ℕ := [209, 545, 2705, 2801]

private theorem column_12_13_period (e k : ℕ) (he : 31 ≤ e) (hk : k = 12 ∨ k = 13) :
    bitCount ((2 ^ (e + 3240)).choose k) % 2 = bitCount ((2 ^ e).choose k) % 2 := by
  have hb : (2 : ℕ) ^ 31 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hbi : (2 : ℤ) ^ 31 ≤ 2 ^ e := by exact_mod_cast hb
  have hkn : k ≤ 2 ^ e + 0 := by omega
  have applyPeriod (divisor : ℕ) (hd : 0 < divisor)
      (hf : k.factorial = 2 ^ 10 * divisor) (hp : divisor ∣ 2 ^ 1620 - 1)
      (hc : ∀ c ∈ fallingCoefficients 0 k, 1 - (2 : ℤ) ^ 31 ≤ c ∧ c < 2 ^ 31) :
      bitCount ((2 ^ (e + 3240)).choose k) % 2 = bitCount ((2 ^ e).choose k) % 2 := by
    simpa using bitCount_choose_period (period := 1620) hkn hd hf hp
      (fun c hm => by have := hc c hm; omega)
  rcases hk with rfl | rfl
  · exact applyPeriod 467775 (by decide) (by decide) (by decide +kernel) (by decide)
  · exact applyPeriod 6081075 (by decide) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem column_12_13_certificate (r : ℕ) (hr : r ∈ eleventhSurvivors) (t : Fin 3) :
    let e := r + 1080 * t.val
    (bitCount ((2 ^ e).descFactorial 12 / Nat.factorial 12) % 2 = 1 ∧
      bitCount ((2 ^ e).descFactorial 13 / Nat.factorial 13) % 2 = 1) ↔
      e ∈ thirteenthSurvivors := by
  dsimp only
  rw [← bitCountChunked_eq 9, ← bitCountChunked_eq 9]
  simp only [eleventhSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> fin_cases t <;> decide +kernel

/-- Columns twelve and thirteen leave four of the fifteen lifted exponent classes. -/
theorem power_columns_12_13 (e : ℕ) (hr : e % 1080 ∈ eleventhSurvivors) :
    (bitCount ((2 ^ e).choose 12) % 2 = 1 ∧ bitCount ((2 ^ e).choose 13) % 2 = 1) ↔
      e % 3240 ∈ thirteenthSurvivors := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
      by_cases hs : e < 3240
      · have ht : e / 1080 < 3 := by omega
        have h := column_12_13_certificate (e % 1080) hr ⟨e / 1080, ht⟩
        dsimp only at h
        rw [Nat.mod_add_div, ← Nat.choose_eq_descFactorial_div_factorial,
          ← Nat.choose_eq_descFactorial_div_factorial] at h
        simpa [Nat.mod_eq_of_lt hs] using h
      · have hm : (e - 3240) % 1080 = e % 1080 := by omega
        have hmin : ∀ r ∈ eleventhSurvivors, 209 ≤ r := by decide
        have hprev : (e - 3240) % 1080 ∈ eleventhSurvivors := by rwa [hm]
        have hbound : 31 ≤ e - 3240 := (by
          have hb := hmin _ hprev
          omega)
        have h12 := column_12_13_period (e - 3240) 12 hbound (Or.inl rfl)
        have h13 := column_12_13_period (e - 3240) 13 hbound (Or.inr rfl)
        rw [show e - 3240 + 3240 = e by omega] at h12 h13
        rw [h12, h13, ih (e - 3240) (by omega) hprev,
          show (e - 3240) % 3240 = e % 3240 by omega]

private theorem bitCount_half (n : ℕ) :
    bitCount n = n % 2 + bitCount (n / 2) := by
  have hd := bitCount_blocks (width := 1) (high := n / 2) (Nat.mod_lt n (by decide : 0 < 2 ^ 1))
  rw [pow_one, Nat.mod_add_div] at hd
  rw [hd]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl

-- XOR folding is also used in upstream's A249609 block certificates.
private theorem bitCount_xor (a b : ℕ) :
    bitCount (a ^^^ b) % 2 = (bitCount a + bitCount b) % 2 := by
  induction hs : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    by_cases hz : s = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      rfl
    · have hlt : a / 2 + b / 2 < s := by omega
      have h := ih _ hlt (a / 2) (b / 2) rfl
      have ha := bitCount_half a
      have hb := bitCount_half b
      have hx := bitCount_half (a ^^^ b)
      rw [Nat.xor_div_two] at hx
      have hm : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
        have hbits := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
        simp only [pow_one] at hbits
        rw [hbits]
        rcases Nat.mod_two_eq_zero_or_one a with hma | hma <;>
          rcases Nat.mod_two_eq_zero_or_one b with hmb | hmb <;>
          rw [hma, hmb] <;> decide
      omega

private def foldedParity : ℕ → ℕ → ℕ
  | 0, n => bitCount n % 2
  | depth + 1, n =>
    let base := 2 ^ (128 * 2 ^ depth)
    foldedParity depth ((n % base) ^^^ (n / base))

private theorem foldedParity_eq (depth n : ℕ) : foldedParity depth n = bitCount n % 2 := by
  induction depth generalizing n with
  | zero => rfl
  | succ depth ih =>
    simp only [foldedParity, ih, bitCount_xor]
    have h := bitCount_blocks (width := 128 * 2 ^ depth) (high := n / 2 ^ (128 * 2 ^ depth))
      (Nat.mod_lt n (by positivity : 0 < 2 ^ (128 * 2 ^ depth)))
    rw [Nat.mod_add_div] at h
    exact congrArg (· % 2) h.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem final_representative_witness (e : ℕ) (he : e ∈ thirteenthSurvivors) :
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ 23 ∧ bitCount ((2 ^ e).choose k) % 2 = 0 := by
  simp only [thirteenthSurvivors, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨23, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial, ← foldedParity_eq 6]
    decide +kernel
  · refine ⟨16, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial, ← bitCountChunked_eq 7]
    decide +kernel
  · refine ⟨15, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial, ← bitCountChunked_eq 9]
    decide +kernel
  · refine ⟨14, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial, ← bitCountChunked_eq 9]
    decide +kernel

/-- All power-of-two rows with exponent below 3240 satisfy the witness conclusion
if columns two through eight have odd popcount. -/
theorem power_witness_below_period (e : ℕ) (he : 5 ≤ e) (hupper : e < 3240)
    (hinitial : initialColumns e = true) :
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ e / 2 ∧ bitCount ((2 ^ e).choose k) % 2 = 0 := by
  have hr := (power_initial_columns e he).mp hinitial
  have hlarge : 17 ≤ e := by omega
  have hbase : 2 ^ 17 ≤ (2 : ℕ) ^ e := Nat.pow_le_pow_right (by decide) hlarge
  by_contra hnone
  have hodd (k : ℕ) (hl : 9 ≤ k) (hu : k ≤ 23) :
      bitCount ((2 ^ e).choose k) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (bitCount ((2 ^ e).choose k)) with hz | ho
    · exact False.elim (hnone ⟨k, hl, by omega, hz⟩)
    · exact ho
  have h9 := (power_ninth_column e hlarge hr).mp (hodd 9 (by decide) (by decide))
  have h10 := (power_tenth_column e h9).mp (hodd 10 (by decide) (by decide))
  have h11 := (power_eleventh_column e h10).mp (hodd 11 (by decide) (by decide))
  have h13 := (power_columns_12_13 e h11).mp
    ⟨hodd 12 (by decide) (by decide), hodd 13 (by decide) (by decide)⟩
  rw [Nat.mod_eq_of_lt hupper] at h13
  obtain ⟨k, hk, hkle, hz⟩ := final_representative_witness e h13
  exact hnone ⟨k, hk, by omega, hz⟩

end A249609
