import Pack

/-! Stretch binary digits into carry-free slots. -/

namespace PairDigits

def bit (G i : ℕ) := (G.testBit i).toNat

theorem bit_le (G i : ℕ) : bit G i ≤ 1 := by
  unfold bit
  cases G.testBit i <;> decide

theorem bit_iff {G i : ℕ} : bit G i = 1 ↔ G.testBit i = true := by
  unfold bit
  cases G.testBit i <;> decide

/-- Fill the low 2^h base-B digits from the low 2^h bits. -/
def stretch (B : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | h+1, x =>
    let k := 2^h
    stretch B h (x % 2^k) + B^k * stretch B h (x >>> k)

theorem stretch_eq (B h x : ℕ) : stretch B h x = pack B (2^h) (bit x) := by
  induction h generalizing x with
  | zero =>
    simp [stretch, pack, bit]
    have := Nat.mod_lt x (by decide : 0 < 2)
    by_cases h : x%2 = 1
    · simp [h]
    · have h' : x%2 = 0 := by omega
      simp [h']
  | succ h ih =>
    rw [stretch, pow_succ, Nat.mul_two, pack_split]
    rw [ih, ih]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      simp [bit, Nat.testBit_mod_two_pow, this]
    · congr 1
      unfold pack
      apply Finset.sum_congr rfl
      intro i hi
      simp [bit, Nat.testBit_shiftRight]

/-- Add a common bias in every digit before looking at a high bit. -/
theorem fill (B n c : ℕ) (hB : 1 < B) :
    pack B n (fun _ => c) = c * ((B^n-1) / (B-1)) := by
  unfold pack
  rw [← Finset.mul_sum, ← geom_sum_mul_of_one_le hB.le, Nat.mul_div_cancel _ (by omega)]

theorem square_digit (w h x m : ℕ) (hb : 2^h < (2:ℕ)^w)
    (hm : m < 2 * 2^h) :
    digit (2^w) ((stretch (2^w) h x)^2) m = pairs (2^h) (bit x) m := by
  rw [stretch_eq, pow_two, square_pack]
  exact pack_digit (by positivity) _ (fun i => (pairs_le (bit_le x) i).trans_lt hb) hm

theorem high {a w m : ℕ} (hw : 0 < w) :
    a.testBit (w*m + (w-1)) = true ↔ 2^(w-1) ≤ digit (2^w) a m := by
  rw [digit, ← Nat.pow_mul, ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
  generalize a / 2^(w*m) = z
  have he : z.testBit (w-1) = (z % 2^w).testBit (w-1) := by
    simp [Nat.testBit_mod_two_pow, show w-1 < w by omega]
  rw [he, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hs : 2^w = (2:ℕ)^(w-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hw]
  have hu : z % 2^w / 2^(w-1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hs]
    exact Nat.mod_lt _ (by positivity)
  have he' : (z % 2^w / 2^(w-1) < 1) ↔ z % 2^w < 2^(w-1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), one_mul]
  rw [Nat.mod_eq_of_lt hu]
  omega

end PairDigits
