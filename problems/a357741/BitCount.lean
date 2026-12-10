import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Bitwise

namespace SemiprimeBitCount

-- Four bits per entry, starting at the least significant end with the count for zero.
private def byteCounts : ℕ := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

private def byteCount (byte : ℕ) : ℕ := (byteCounts >>> (4 * byte)) % 16

private theorem byteCount_checked :
    ∀ byte : Fin 256, byteCount byte = Nat.count (fun i => (byte : ℕ).testBit i = true) 8 := by
  decide +kernel

private theorem count_mod_width (width mask : ℕ) :
    Nat.count (fun i => (mask % 2 ^ width).testBit i = true) width =
      Nat.count (fun i => mask.testBit i = true) width := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]

private theorem byteCount_low {width mask : ℕ} (small : width ≤ 8) :
    byteCount (mask % 2 ^ width) = Nat.count (fun i => mask.testBit i = true) width := by
  have bound : mask % 2 ^ width < 256 :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) small)
  rw [byteCount_checked ⟨_, bound⟩]
  change Nat.count (fun i => (mask % 2 ^ width).testBit i = true) 8 = _
  have splitWidth : width + (8 - width) = 8 := by omega
  conv_lhs => rw [← splitWidth, Nat.count_add]
  rw [count_mod_width]
  have zero : Nat.count (fun i => (mask % 2 ^ width).testBit (width + i) = true) (8 - width) = 0 := by
    apply Nat.count_of_forall_not
    intro i _
    simp [Nat.testBit_mod_two_pow, Nat.not_lt_of_ge (Nat.le_add_right width i)]
  rw [zero, Nat.add_zero]

/-- Count the low bits by splitting the mask into byte-sized pieces. -/
def lowCount (width mask : ℕ) : ℕ :=
  if small : width ≤ 8 then byteCount (mask % 2 ^ width)
  else
    lowCount (width / 2) (mask % 2 ^ (width / 2)) +
      lowCount (width - width / 2) (mask >>> (width / 2))
termination_by width
decreasing_by all_goals omega

theorem lowCount_eq (width mask : ℕ) :
    lowCount width mask = Nat.count (fun i => mask.testBit i = true) width := by
  rw [lowCount]
  split <;> rename_i small
  · exact byteCount_low small
  · have half := lowCount_eq (width / 2) (mask % 2 ^ (width / 2))
    have rest := lowCount_eq (width - width / 2) (mask >>> (width / 2))
    rw [half, rest]
    rw [count_mod_width]
    have splitWidth : width / 2 + (width - width / 2) = width := by omega
    conv_rhs => rw [← splitWidth, Nat.count_add]
    simp [Nat.testBit_shiftRight, Nat.add_comm]
termination_by width
decreasing_by all_goals omega

theorem interval_count_eq {lo hi mask : ℕ}
    (correct : ∀ n, lo ≤ n → n ≤ hi → (mask.testBit n = true ↔ n.Prime)) :
    lowCount (hi + 1 - lo) (mask >>> lo) =
      ((Finset.Icc lo hi).filter Nat.Prime).card := by
  rw [lowCount_eq, Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun i _ => lo + i)
  · intro i hi'
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight] at hi'
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hm : lo + i ≤ hi := by omega
    exact ⟨⟨by omega, hm⟩, (correct _ (by omega) hm).mp (by simpa [Nat.add_comm] using hi'.2)⟩
  · intro i _ j _ eq
    exact Nat.add_left_cancel eq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    refine ⟨n - lo, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight]
    refine ⟨by omega, ?_⟩
    rw [show lo + (n - lo) = n by omega]
    exact (correct _ hn.1.1 hn.1.2).mpr hn.2

/-- Count ordered prime pairs using a mask valid up through half the limit. -/
def rankFromMask (limit mask : ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc 2 limit.sqrt,
    if mask.testBit p then lowCount (limit / p + 1 - p) (mask >>> p) else 0

theorem rankFromMask_eq_sum {limit mask : ℕ}
    (correct : ∀ n ≤ limit / 2, mask.testBit n = true ↔ n.Prime) :
    rankFromMask limit mask =
      ∑ p ∈ (Finset.Icc 2 limit.sqrt).filter Nat.Prime,
        ((Finset.Icc p (limit / p)).filter Nat.Prime).card := by
  rw [rankFromMask, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨pmin, pmax⟩ := Finset.mem_Icc.mp hp
  have pq : p ≤ limit / p := (Nat.le_div_iff_mul_le (by omega)).2 (Nat.le_sqrt.mp pmax)
  have bound : limit / p ≤ limit / 2 := Nat.div_le_div_left pmin (by decide)
  by_cases prime : p.Prime
  · rw [if_pos ((correct _ (pq.trans bound)).mpr prime), if_pos prime]
    exact interval_count_eq (fun n _ h => correct n (h.trans bound))
  · have bit : ¬mask.testBit p = true := fun h => prime ((correct _ (pq.trans bound)).mp h)
    rw [if_neg bit, if_neg prime]

end SemiprimeBitCount
