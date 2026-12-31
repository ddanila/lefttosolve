/-
Copyright 2025 The Formal Conjectures Authors.
Definitions congruentNumber, A, B, C, D and the four theorem statements
come from google-deepmind/formal-conjectures at e688457d92e4b8e29c5b1d9929df72c01d00191a,
FormalConjectures/Wikipedia/CongruentNumber.lean, licensed under Apache 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
import OMAStatements.S_oeis_a006991_c2

/-!
Compare the corrected OEIS statement to Tariolle's TunnellPort/Unconditional.lean
at 6d9ff18180fe3e138e84ece8743b2bdb40012d65. We prove equivalence of the
statements. The four external theorems are not axioms in this file.
-/
namespace TunnellComparison
open OMA.S_oeis_a006991_c2

def congruentNumber (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b

def A (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 2 * x ^ 2 + y ^ 2 + 32 * z ^ 2}
def B (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 2 * x ^ 2 + y ^ 2 + 8 * z ^ 2}
def C (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2}
def D (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2}

def Four : Prop :=
  (∀ n : ℕ, Squarefree n → Odd n → congruentNumber n → 2 * (A n).ncard = (B n).ncard) ∧
  (∀ n : ℕ, Squarefree n → Even n → congruentNumber n → 2 * (C n).ncard = (D n).ncard) ∧
  (∀ n : ℕ, Squarefree n → Odd n → 2 * (A n).ncard = (B n).ncard → congruentNumber n) ∧
  (∀ n : ℕ, Squarefree n → Even n → 2 * (C n).ncard = (D n).ncard → congruentNumber n)

theorem signs {n : ℕ} (hn : 0 < n) : IsCongruentNumber n ↔ congruentNumber n := by
  constructor
  · rintro ⟨x, y, z, _, _, _, h, e⟩
    exact ⟨x, y, z, h, by rw [← e]; ring⟩
  · rintro ⟨x, y, z, h, e⟩
    have pos : 0 < (n : ℚ) := by exact_mod_cast hn
    have area : x * y / 2 = (n : ℚ) := by rw [e]; ring
    have prod : 0 < x * y := by linarith
    have nx : x ≠ 0 := left_ne_zero_of_mul (ne_of_gt prod)
    have ny : y ≠ 0 := right_ne_zero_of_mul (ne_of_gt prod)
    have nz : z ≠ 0 := by
      intro hz
      nlinarith [sq_pos_of_ne_zero nx, sq_nonneg y]
    refine ⟨|x|, |y|, |z|, abs_pos.mpr nx, abs_pos.mpr ny, abs_pos.mpr nz, ?_, ?_⟩
    · simpa only [sq_abs] using h
    · rw [← abs_mul, abs_of_pos prod, area]

private theorem box {m : ℕ} {x : ℤ} (h : x ^ 2 ≤ m) : x ∈ integerBox m := by
  rw [integerBox, Finset.mem_Icc]
  constructor <;> by_contra! h' <;> nlinarith [Int.natCast_nonneg m]

theorem count (a c m : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (S : Set (ℤ × ℤ × ℤ))
    (eq : ∀ x y z : ℤ, (x, y, z) ∈ S ↔
      (a : ℤ) * x ^ 2 + y ^ 2 + (c : ℤ) * z ^ 2 = (m : ℤ)) :
    S.ncard = quadraticCount a 1 c m := by
  unfold quadraticCount
  dsimp only
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext ⟨x, y, z⟩
  simp only [eq, Finset.mem_coe, Finset.mem_filter, Nat.cast_one, one_mul]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hx := mul_le_mul_of_nonneg_right ha' (sq_nonneg x)
  have hz := mul_le_mul_of_nonneg_right hc' (sq_nonneg z)
  refine Finset.mem_product.mpr ⟨box ?_, Finset.mem_product.mpr ⟨box ?_, box ?_⟩⟩ <;> linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

theorem odd_form {n : ℕ} (ho : Odd n) :
    TunnellCriterion n ↔ 2 * (A n).ncard = (B n).ncard := by
  have h : n % 2 ≠ 0 := by rw [Nat.odd_iff.mp ho]; decide
  rw [TunnellCriterion, if_neg h, OddTunnellCriterion,
    count 2 32 n (by decide) (by decide) (A n) (by
      intro x y z
      simp [A, eq_comm]),
    count 2 8 n (by decide) (by decide) (B n) (by
      intro x y z
      simp [B, eq_comm])]
  exact eq_comm

theorem even_form {n : ℕ} (he : Even n) :
    TunnellCriterion n ↔ 2 * (C n).ncard = (D n).ncard := by
  have h : n % 2 = 0 := Nat.even_iff.mp he
  have e : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
  rw [TunnellCriterion, if_pos h, EvenTunnellCriterion,
    count 4 32 (n / 2) (by decide) (by decide) (C n) (by
      intro x y z
      simp only [C, Set.mem_ofPred_eq, Nat.cast_ofNat]
      constructor <;> intro H <;> linarith),
    count 4 8 (n / 2) (by decide) (by decide) (D n) (by
      intro x y z
      simp only [D, Set.mem_ofPred_eq, Nat.cast_ofNat]
      constructor <;> intro H <;> linarith)]
  exact eq_comm

theorem compare : Four ↔ (type_of% @OMA.S_oeis_a006991_c2.main) := by
  constructor
  · rintro ⟨o, e, oc, ec⟩ n hn hsq
    rw [signs hn]
    rcases Nat.even_or_odd n with he | ho
    · rw [even_form he]
      exact ⟨e n hsq he, ec n hsq he⟩
    · rw [odd_form ho]
      exact ⟨o n hsq ho, oc n hsq ho⟩
  · intro h
    have hh (n : ℕ) (hs : Squarefree n) : congruentNumber n ↔ TunnellCriterion n :=
      (signs (Nat.pos_of_ne_zero hs.ne_zero)).symm.trans (h n (Nat.pos_of_ne_zero hs.ne_zero) hs)
    exact ⟨fun n hs ho => ((hh n hs).trans (odd_form ho)).mp,
      fun n hs he => ((hh n hs).trans (even_form he)).mp,
      fun n hs ho => ((hh n hs).trans (odd_form ho)).mpr,
      fun n hs he => ((hh n hs).trans (even_form he)).mpr⟩

#print axioms signs
#print axioms count
#print axioms odd_form
#print axioms even_form
#print axioms compare
end TunnellComparison
