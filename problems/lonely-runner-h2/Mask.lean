import Mathlib

namespace LonelyRunnerSieve

def maskOf (select : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => maskOf select n ||| if select n then 2 ^ n else 0

theorem testBit_maskOf (select : ℕ → Bool) (n i : ℕ) :
    (maskOf select n).testBit i = (decide (i < n) && select i) := by
  induction n with
  | zero => simp [maskOf]
  | succ n ih =>
    rw [maskOf, Nat.testBit_or, ih]
    by_cases h : i = n
    · subst i
      cases select n <;> simp
    · have hlt : i < n + 1 ↔ i < n := by omega
      have hne : n ≠ i := Ne.symm h
      cases select n <;> simp [hlt, hne]

def maskSet (n mask : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => mask.testBit i

theorem mem_maskSet (n mask i : ℕ) :
    i ∈ maskSet n mask ↔ i < n ∧ mask.testBit i = true := by
  simp [maskSet]

theorem maskSet_maskOf (select : ℕ → Bool) (n : ℕ) :
    maskSet n (maskOf select n) = (Finset.range n).filter fun i => select i := by
  ext i
  simp [mem_maskSet, testBit_maskOf]

theorem maskSet_and (n a b : ℕ) :
    maskSet n (a &&& b) = maskSet n a ∩ maskSet n b := by
  ext i
  simp [mem_maskSet, ← and_assoc, and_comm]

def maskDiff (a b : ℕ) : ℕ := a ^^^ (a &&& b)

theorem maskSet_diff (n a b : ℕ) :
    maskSet n (maskDiff a b) = maskSet n a \ maskSet n b := by
  ext i
  simp only [mem_maskSet, Finset.mem_sdiff, maskDiff, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> simp

def countBits (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBits mask n + (mask.testBit n).toNat

theorem countBits_eq_card (n mask : ℕ) : countBits mask n = (maskSet n mask).card := by
  induction n with
  | zero => simp [countBits, maskSet]
  | succ n ih =>
    rw [countBits, ih]
    cases h : mask.testBit n <;>
      simp [maskSet, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter]

-- Nibble i stores the population count of byte i.
def bytePopcount (byte : ℕ) : ℕ :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * byte)) &&& 15

private theorem bytePopcount_table : ∀ i : Fin 256, bytePopcount i = countBits i 8 := by
  decide +kernel

theorem bytePopcount_eq (byte : ℕ) (h : byte < 256) :
    bytePopcount byte = countBits byte 8 := bytePopcount_table ⟨byte, h⟩

def countBytes (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bytePopcount (mask % 256) + countBytes (mask / 256) n

theorem countBits_split (mask low high : ℕ) :
    countBits mask (low + high) =
      countBits mask low + countBits (mask / 2 ^ low) high := by
  induction high with
  | zero => simp [countBits]
  | succ high ih =>
    rw [Nat.add_succ, countBits, ih, countBits, Nat.testBit_div_two_pow]
    ac_rfl

theorem countBits_mod (mask n : ℕ) : countBits (mask % 2 ^ n) n = countBits mask n := by
  suffices h : ∀ k ≤ n, countBits (mask % 2 ^ n) k = countBits mask k from h n le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [countBits, countBits, ih (by omega), Nat.testBit_mod_two_pow]
    simp [show k < n by omega]

theorem countBytes_eq_card (mask bytes : ℕ) :
    countBytes mask bytes = (maskSet (8 * bytes) mask).card := by
  rw [← countBits_eq_card]
  induction bytes generalizing mask with
  | zero => rfl
  | succ n ih =>
    rw [countBytes, bytePopcount_eq _ (Nat.mod_lt _ (by decide)), show 8 * (n + 1) = 8 + 8 * n by omega, countBits_split, ← ih]
    exact congrArg (· + countBytes (mask / 256) n) (countBits_mod mask 8)

end LonelyRunnerSieve
