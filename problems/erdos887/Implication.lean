import Mathlib

/-!
Comparison of Bowes's six-square theorem with the seven fixed offsets in
Erdős 887 (ii) R2.H2. The external theorem stays an explicit hypothesis.
The definitions are from Christopher Bowes, Erdos887.lean, lines 64–76,
https://github.com/hyperchris8887/887/blob/689062ee98787b58794919a1f8debb9df083c0ac/Erdos887.lean#L64-L76 .
H2 is from @Solitude1312's R2, under the upstream Apache 2.0 terms.
-/

namespace SevenOffsets
open Filter

def evalQuadratic (p : ℚ × ℚ) (a : ℚ) : ℚ :=
  a ^ 2 + 2 * p.1 * a + p.2

def sixSquareSet (a : Fin 6 → ℚ) : Set (ℚ × ℚ) :=
  {p | p.1 ^ 2 ≠ p.2 ∧
    ∀ i, ∃ x : ℤ, (x : ℚ) ^ 2 = evalQuadratic p (a i)}

def SixSquareTheorem : Prop :=
  ∀ a : Fin 6 → ℚ, Function.Injective a → (sixSquareSet a).Finite

def H2 : Prop :=
  ∀ z : Fin 7 → ℕ, StrictMono z → ∀ᶠ n : ℕ in atTop,
    ¬ ∃ h : ℕ, ∀ i, ∃ y : ℤ, y^2 + 4*(n : ℤ) = ((h : ℤ) + z i)^2

def offsets (z : Fin 7 → ℕ) (i : Fin 6) : ℚ := z i.castSucc

lemma injective_offsets (z : Fin 7 → ℕ) (hz : StrictMono z) :
    Function.Injective (offsets z) := by
  intro i j he
  have he' : z i.castSucc = z j.castSucc := by
    exact_mod_cast (show (z i.castSucc : ℚ) = z j.castSucc from he)
  exact Fin.ext (congrArg (@Fin.val 7) (hz.injective he'))

def coeffs (h n : ℕ) : ℚ × ℚ := (h, (h : ℚ) ^ 2 - 4*n)

def recover (p : ℚ × ℚ) : ℕ := ⌊(p.1 ^ 2 - p.2) / 4⌋₊

lemma recover_coeffs (h n : ℕ) : recover (coeffs h n) = n := by
  unfold recover coeffs
  dsimp only
  rw [show ((h : ℚ) ^ 2 - ((h : ℚ) ^ 2 - 4*n)) / 4 = n by ring]
  exact Nat.floor_natCast n

lemma member (z : Fin 7 → ℕ) (n h : ℕ) (hn : 0 < n)
    (w : ∀ i, ∃ y : ℤ, y^2 + 4*(n : ℤ) = ((h : ℤ) + z i)^2) :
    coeffs h n ∈ sixSquareSet (offsets z) := by
  constructor
  · dsimp [coeffs]
    have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
    linarith
  · intro i
    obtain ⟨y, hy⟩ := w i.castSucc
    have e : (y : ℚ)^2 + 4 * (n : ℚ) = ((h : ℚ) + z i.castSucc)^2 := by
      exact_mod_cast hy
    refine ⟨y, ?_⟩
    dsimp [evalQuadratic, coeffs, offsets]
    linarith

theorem implication (external : SixSquareTheorem) : H2 := by
  intro z hz
  obtain ⟨B,hB⟩ := ((external (offsets z) (injective_offsets z hz)).image recover).bddAbove
  filter_upwards [eventually_gt_atTop B] with n hn
  rintro ⟨h,hw⟩
  have hp : 0 < n := lt_of_le_of_lt (Nat.zero_le B) hn
  exact hn.not_ge (hB ⟨coeffs h n, member z n h hp hw, recover_coeffs h n⟩)

#print axioms injective_offsets
#print axioms recover_coeffs
#print axioms member
#print axioms implication

end SevenOffsets
