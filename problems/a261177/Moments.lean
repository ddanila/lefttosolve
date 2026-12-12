import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The centered divisor identity for OEIS A261177, following @thehalvo's
formulation on the Left to Solve desk. Coordinates may be doubled to keep
the calculation integral. -/

namespace Delacorte
open Finset
variable {α : Type*}

def moment (s : Finset α) (x : α → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i)^2

lemma spread (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) = 2 * moment s x := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum, moment]
  ring

lemma gcd_sum {N a b : ℕ} (ha : a ∈ Icc 1 N) (hb : b ∈ Icc 1 N) :
    (a.gcd b : ℤ) =
    ∑ d ∈ Icc 1 N, if d ∣ a then (if d ∣ b then (d.totient : ℤ) else 0) else 0 := by
  obtain ⟨ha, haN⟩ := mem_Icc.mp ha
  obtain ⟨hb, _⟩ := mem_Icc.mp hb
  have pos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have eq : ((Icc 1 N).filter (fun d => d ∣ a)).filter (fun d => d ∣ b) =
      (a.gcd b).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.2,h.2⟩,pos.ne'⟩, fun h =>
      ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 ha, (Nat.le_of_dvd ha h.1.1).trans haN⟩,h.1.1⟩,h.1.2⟩⟩
  rw [← sum_filter, ← sum_filter, eq, ← Nat.cast_sum, Nat.sum_totient]

/-- The left side is twice the unordered score in the given coordinates.
No assumptions on the geometry of the board or the order of its labels. -/
theorem divisor_moments (N : ℕ) (s : Finset α) (b : α → ℕ)
    (hb : ∀ i ∈ s, b i ∈ Icc 1 N) (x y : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, ((b i).gcd (b j) : ℤ) *
        ((x i - x j)^2 + (y i - y j)^2)) =
    2 * ∑ d ∈ Icc 1 N, (d.totient : ℤ) *
        (moment (s.filter fun i => d ∣ b i) x + moment (s.filter fun i => d ∣ b i) y) := by
  let f (i j : α) := (x i - x j)^2 + (y i - y j)^2
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Icc 1 N,
        if d ∣ b i then (if d ∣ b j then (d.totient : ℤ)*f i j else 0) else 0 := by
          refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
          rw [gcd_sum (hb i hi) (hb j hj), sum_mul]
          simp only [ite_mul, zero_mul, f]
    _ = ∑ d ∈ Icc 1 N, ∑ i ∈ s with d ∣ b i, ∑ j ∈ s with d ∣ b j,
          (d.totient : ℤ)*f i j := by
          simp_rw [sum_filter]
          conv_lhs =>
            arg 2; ext i; rw [sum_comm]
          rw [sum_comm]
          refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
          by_cases h : d ∣ b i <;> simp [h]
    _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun d _ => ?_
          simp only [← mul_sum, f, sum_add_distrib, spread]
          ring

/-- Exact normalization of the natural-number objective in the statement.
Taking x and y to be row and column gives the board formula with h = n-1. -/
theorem centered_score (N : ℕ) (s : Finset α) (b : α → ℕ)
    (hb : ∀ i ∈ s, b i ∈ Icc 1 N) (x y : α → ℤ) (h : ℤ) :
    4 * (↑((∑ i ∈ s, ∑ j ∈ s, (b i).gcd (b j) *
       ((x i - x j)^2 + (y i - y j)^2).toNat) / 2) : ℤ) =
    ∑ d ∈ Icc 1 N, (d.totient : ℤ) *
        (moment (s.filter fun i => d ∣ b i) (fun i => 2*x i-h) +
         moment (s.filter fun i => d ∣ b i) (fun i => 2*y i-h)) := by
  let total : ℕ := ∑ i ∈ s, ∑ j ∈ s, (b i).gcd (b j) *
       ((x i - x j)^2 + (y i - y j)^2).toNat
  have ht : (total : ℤ) = ∑ i ∈ s, ∑ j ∈ s, ((b i).gcd (b j) : ℤ) *
       ((x i - x j)^2 + (y i - y j)^2) := by
    simp only [total, Nat.cast_sum, Nat.cast_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have evenTotal : (total : ℤ) % 2 = 0 := by
    rw [ht, divisor_moments N s b hb x y]
    omega
  have hc := divisor_moments N s b hb (fun i => 2*x i-h) (fun i => 2*y i-h)
  have he : 4 * (total : ℤ) = _ := calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((b i).gcd (b j) : ℤ) *
        ((2*x i-h-(2*x j-h))^2 + (2*y i-h-(2*y j-h))^2) := by
        rw [ht, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = _ := hc
  change 4 * (↑(total / 2) : ℤ) = _
  omega

end Delacorte
#print axioms Delacorte.centered_score
