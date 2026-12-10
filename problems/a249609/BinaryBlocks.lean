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

end A249609
