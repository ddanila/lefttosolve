import Count

/-! A single high bit per slot tests a half-line of counts. -/
namespace PairDigits

open SmoothJumps

def square := (stretch (2^17) 16 chain)^2

def shifted (t : ℕ) :=
  square + (65536-t) * (((2:ℕ)^(17 * 131072) - 1) / (2^17-1))

def index (n : ℕ) := 34*n+16

theorem hit {n t : ℕ} (ht : 0 < t) (ht' : t ≤ 65536) (hn : n ≤ 20600) :
    (shifted t).testBit (index n) = true ↔ t ≤ pairs 65536 (bit chain) (2*n) := by
  let c := pairs 65536 (bit chain)
  have he : shifted t = pack (2^17) 131072 (fun i => c i + (65536-t)) := by
    rw [shifted, square, stretch_eq, pow_two, square_pack, pack_add (2^17) 131072 c,
      fill _ _ _ (by decide), ← Nat.pow_mul 2 17 131072, show (2:ℕ)^16 = 65536 by decide,
      show (2:ℕ)*65536 = 131072 by decide]
  have hc : ∀ i, c i + (65536-t) < 2^17 := by
    intro i
    have hu : c i ≤ 65536 := pairs_le (bit_le chain) _
    omega
  rw [he, show index n = 17*(2*n)+(17-1) by unfold index; omega, high (by decide),
      pack_digit (by decide) _ hc (by omega)]
  change 65536 ≤ pairs 65536 (bit chain) (2*n) + (65536-t) ↔ _
  omega

/-- Select the high bits at the requested even indices. -/
def query := (stripe (34*20601) 34 <<< 16) &&&
  clear (2^(34*20601) - 1) (2^(34*10301) - 1)

theorem in_query {n : ℕ} (lo : 10300 < n) (hi : n ≤ 20600) :
    query.testBit (index n) = true := by
  unfold query index
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, clear_bit, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, ne_eq,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Nat.add_sub_cancel,
    stripe_iff (by decide) (by omega)]
  exact ⟨⟨by omega, dvd_mul_right _ _⟩, by omega, by omega⟩

theorem single {m n : ℕ} : ((2:ℕ)^index m).testBit (index n) = true ↔ n = m := by
  rw [Nat.testBit_two_pow, decide_eq_true_eq]
  unfold index
  omega

end PairDigits
