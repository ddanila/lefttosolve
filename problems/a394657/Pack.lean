import Signed

/-! A carry-free multiplication lemma for counting pairs of marked integers. -/

namespace PairDigits

open Finset

def pack (B n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range n, a i * B^i

def digit (B x i : ℕ) : ℕ := x / B^i % B

theorem pack_add (B n : ℕ) (a c : ℕ → ℕ) :
    pack B n (fun i => a i + c i) = pack B n a + pack B n c := by
  simp [pack, add_mul, sum_add_distrib]

theorem pack_split (B m n : ℕ) (a : ℕ → ℕ) :
    pack B (m+n) a = pack B m a + B^m * pack B n (fun j => a (m+j)) := by
  unfold pack
  rw [sum_range_add, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

theorem pack_digit {B : ℕ} (hB : 0 < B) (a : ℕ → ℕ) (ha : ∀ i, a i < B)
    {i n : ℕ} (hi : i < n) :
    digit B (pack B n a) i = a i := by
  induction i generalizing a n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show n+1 = 1+n by omega, pack_split, digit]
      simp only [pack, sum_range_one, pow_zero, pow_one, Nat.div_one, Nat.mul_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show n+1 = 1+n by omega, pack_split, digit, pow_succ' B i, ← Nat.div_div_eq_div_mul]
      have h0 : pack B 1 a = a 0 := by simp [pack]
      rw [h0, pow_one, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (ha _), zero_add]
      simpa only [digit, add_comm 1 i] using
        ih (fun j => a (1+j)) (fun _ => ha _) (show i < n by omega)

/-- Coefficient at position m in the square, with zero padding above n. -/
def pairs (n : ℕ) (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i+j=m then a i*a j else 0

theorem square_pack (B n : ℕ) (a : ℕ → ℕ) :
    pack B n a * pack B n a = pack B (2*n) (pairs n a) := by
  unfold pack pairs
  simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul]
  rw [sum_comm (s := range (2*n))]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s := range (2*n))]
  apply sum_congr rfl
  intro j hj
  have h : i+j ∈ range (2*n) := mem_range.mpr (by
    simp only [mem_range] at hi hj
    omega)
  rw [sum_ite_eq_of_mem _ _ _ h, pow_add]
  ring

theorem pairs_eq (n : ℕ) (a : ℕ → ℕ) {m : ℕ} (hm : m < n) :
    pairs n a m = ∑ i ∈ range (m+1), a i * a (m-i) := by
  unfold pairs
  rw [← sum_subset (s₁ := range (m+1)) (s₂ := range n)
    (range_mono (by omega : m+1 ≤ n)) (f := fun i =>
      ∑ j ∈ range n, if i+j=m then a i*a j else 0) ?_]
  · apply sum_congr rfl
    intro i hi
    have him := mem_range.mp hi
    simp_rw [show ∀ j, (i+j=m) = (m-i=j) from fun j => propext (by omega)]
    exact sum_ite_eq_of_mem _ _ (fun j => a i * a j) (mem_range.mpr (show m-i < n by omega))
  · intro i _ h
    simp only [mem_range] at h
    exact sum_eq_zero fun j _ => if_neg (by omega)

theorem pairs_le {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a i ≤ 1) (m : ℕ) :
    pairs n a m ≤ n := by
  unfold pairs
  calc
    _ ≤ ∑ _ ∈ range n, (1:ℕ) := by
      apply sum_le_sum
      intro i _
      by_cases h : i ≤ m
      · simp_rw [show ∀ j, (i+j=m) = (m-i=j) from fun j => propext (by omega)]
        rw [sum_ite_eq]
        split
        · simpa only [one_mul] using Nat.mul_le_mul (ha i) (ha (m-i))
        · omega
      · simp [show ∀ j, i+j ≠ m from fun j => by omega]
    _ = _ := by simp

end PairDigits
