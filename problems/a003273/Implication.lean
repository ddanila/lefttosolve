import OMAStatements.S_oeis_a003273
import Comparisons.Tunnell

/-!
Compare the shifted cubes in OEIS A003273 with the two converse
theorems in Tariolle's TunnellPort/Unconditional.lean at
6d9ff18180fe3e138e84ece8743b2bdb40012d65. We need no necessity theorem.
-/

namespace ShiftedTunnell
open OMA.S_oeis_a003273 TunnellComparison

private theorem index {n : ℕ} {x : ℤ} (h : x ^ 2 ≤ n) :
    ∃ i ∈ Finset.range (2 * n + 1), (i : ℤ) - n = x := by
  have lo : -(n : ℤ) ≤ x := by by_contra! h'; nlinarith [Int.natCast_nonneg n]
  have hi : x ≤ n := by by_contra! h'; nlinarith [Int.natCast_nonneg n]
  exact ⟨(x + n).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private def shift (n : ℕ) (a : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  ((a.1 : ℤ) - n, (a.2.1 : ℤ) - n, (a.2.2 : ℤ) - n)

private theorem injective (n : ℕ) : Function.Injective (shift n) := by
  rintro ⟨a, b, c⟩ ⟨x, y, z⟩ h
  simpa [shift] using h

theorem count (n p q r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (S : Set (ℤ × ℤ × ℤ))
    (eq : ∀ x y z : ℤ, (x, y, z) ∈ S ↔
      (p : ℤ) * x ^ 2 + q * y ^ 2 + r * z ^ 2 = (n : ℤ)) :
    reps n p q r = S.ncard := by
  unfold reps
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (injective n)]
  apply congrArg Set.ncard
  ext ⟨x, y, z⟩
  rw [eq]
  constructor
  · rintro ⟨⟨a, b, c⟩, h, e⟩
    simp only [shift, Prod.mk.injEq] at e
    rcases e with ⟨rfl, rfl, rfl⟩
    exact (Finset.mem_filter.mp h).2
  · intro h
    have le (k : ℕ) (hk : 1 ≤ k) (t : ℤ) : t ^ 2 ≤ k * t ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg t) (by exact_mod_cast hk)
    have hx := le p hp x
    have hy := le q hq y
    have hz := le r hr z
    obtain ⟨a, ha, rfl⟩ := index (n := n) (x := x) (by linarith [sq_nonneg y, sq_nonneg z])
    obtain ⟨b, hb, rfl⟩ := index (n := n) (x := y) (by linarith [sq_nonneg z, sq_nonneg ((a : ℤ) - n)])
    obtain ⟨c, hc, rfl⟩ := index (n := n) (x := z) (by linarith [sq_nonneg ((a : ℤ) - n), sq_nonneg ((b : ℤ) - n)])
    exact ⟨(a, b, c), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, h⟩, rfl⟩

theorem odd_form {n : ℕ} (h : Odd n) :
    TunnellCondition n ↔ 2 * (A n).ncard = (B n).ncard := by
  rw [TunnellCondition, if_pos h,
    count n 2 1 8 (by decide) (by decide) (by decide) (B n) (by simp [B, eq_comm]),
    count n 2 1 32 (by decide) (by decide) (by decide) (A n) (by simp [A, eq_comm])]
  exact eq_comm

theorem even_form {n : ℕ} (h : Even n) :
    TunnellCondition n ↔ 2 * (C n).ncard = (D n).ncard := by
  rw [TunnellCondition, if_neg (Nat.not_odd_iff_even.mpr h),
    count n 8 2 16 (by decide) (by decide) (by decide) (D n) (by simp [D, eq_comm]),
    count n 8 2 64 (by decide) (by decide) (by decide) (C n) (by simp [C, eq_comm])]
  exact eq_comm

theorem triangle {n : ℕ} (hn : 0 < n) : IsCongruent n ↔ congruentNumber n := by
  constructor
  · rintro ⟨x, y, z, _, _, h, e⟩
    exact ⟨x, y, z, h, by rw [← e]; ring⟩
  · intro h
    obtain ⟨a, b, c, ha, hb, _, h, e⟩ := (signs hn).mpr h
    exact ⟨a, b, c, ha, hb, h, e⟩

def Converses : Prop :=
  (∀ n : ℕ, Squarefree n → Odd n → 2 * (A n).ncard = (B n).ncard → congruentNumber n) ∧
  (∀ n : ℕ, Squarefree n → Even n → 2 * (C n).ncard = (D n).ncard → congruentNumber n)

theorem compare : Converses ↔ (type_of% @OMA.S_oeis_a003273.main) := by
  constructor
  · rintro ⟨o, e⟩ n hn hs h
    apply (triangle hn).mpr
    rcases Nat.even_or_odd n with he | ho
    · exact e n hs he ((even_form he).mp h)
    · exact o n hs ho ((odd_form ho).mp h)
  · intro h
    have hc (n : ℕ) (hs : Squarefree n) (t : TunnellCondition n) : congruentNumber n := by
      have hn := Nat.pos_of_ne_zero hs.ne_zero
      exact (triangle hn).mp (h n hn hs t)
    exact ⟨fun n hs ho t => hc n hs ((odd_form ho).mpr t),
      fun n hs he t => hc n hs ((even_form he).mpr t)⟩

#print axioms count
#print axioms odd_form
#print axioms even_form
#print axioms triangle
#print axioms compare
end ShiftedTunnell
