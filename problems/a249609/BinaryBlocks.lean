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

end A249609
