import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1
import Mathlib

-- Credit: @ddanila
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00d8df809767a9a347deeeb4b90f00b479a04221/reductions/Erdos5.erdos_5.variants.banks_freiberg_maynard.R3.lean
-- Adapted from the nine-block proof by kent234535 (https://lefttosolve.com/r/156202).
-- Banks, Freiberg and Maynard, Theorem 1.1, https://arxiv.org/abs/1404.5094
-- Keep log p_n throughout. The other hypothesis of the measure reduction
-- accounts for the change of normalization to log n.

open scoped ContDiff Topology
open Filter Erdos5
namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R3

def H1 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-b)⌋₊,
        (((Finset.range q).sup fun c => if Nat.Coprime c q then
          NNReal.mk |(∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c),
            ArithmeticFunction.vonMangoldt n) - x / q.totient| (abs_nonneg _) else 0 : NNReal) : ℝ))
        ≤ M * x * Real.log x ^ (-A)

def H2 : Prop :=
  ∀ l τ e : ℝ, 0 < l → 0 < τ → 0 < e → ∃ k : ℕ, ∃ f : (j : ℕ) → (Fin j → ℝ) → ℝ,
      (0 < k ∧ (∀ j, j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        tsupport (f j) ⊆ {t | (∀ i, 0 < t i) ∧ ∑ i, t i < τ} ∧
        ∀ (σ : Equiv.Perm (Fin j)) (t : Fin j → ℝ), f j (t ∘ σ) = f j t) ∧ (∀ j, k < j → f j = 0)) ∧
      f 0 = 0 ∧ 0 < ∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial * ∫ t, f j t ^ 2 ∧
      (l * ∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial *
          ∫ t, (f j t + ∫ u : ℝ, f (j + 1) (Fin.snoc t u)) ^ 2) /
        (∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial * ∫ t, f j t ^ 2) ≤ e

def H3 : Prop :=
  (∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-b)⌋₊,
        (((Finset.range q).sup fun c => if Nat.Coprime c q then
          NNReal.mk |(∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c),
            ArithmeticFunction.vonMangoldt n) - x / q.totient| (abs_nonneg _) else 0 : NNReal) : ℝ))
        ≤ M * x * Real.log x ^ (-A)) →
    (∀ l τ e : ℝ, 0 < l → 0 < τ → 0 < e → ∃ k : ℕ, ∃ f : (j : ℕ) → (Fin j → ℝ) → ℝ,
      (0 < k ∧ (∀ j, j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        tsupport (f j) ⊆ {t | (∀ i, 0 < t i) ∧ ∑ i, t i < τ} ∧
        ∀ (σ : Equiv.Perm (Fin j)) (t : Fin j → ℝ), f j (t ∘ σ) = f j t) ∧ (∀ j, k < j → f j = 0)) ∧
      f 0 = 0 ∧ 0 < ∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial * ∫ t, f j t ^ 2 ∧
      (l * ∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial *
          ∫ t, (f j t + ∫ u : ℝ, f (j + 1) (Fin.snoc t u)) ^ 2) /
        (∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial * ∫ t, f j t ^ 2) ≤ e) →
    ∀ (B : ℝ), 2 ≤ B → ∀ (J : ℕ) (T : Finset (Fin J)), T.card = 9 →
    ∀ᶠ X : ℕ in Filter.atTop,
      let h := ⌊100 / B ^ 2 * Real.log X⌋₊
      ∃ m ∈ Finset.Ioc X (2 * X),
        (∀ b : Fin J, ∀ u : Fin h, Nat.Prime (m + (b.val * h + u.val)) → b ∈ T) ∧
        ∃ b c : Fin J, b ≠ c ∧ (∃ u : Fin h, Nat.Prime (m + (b.val * h + u.val))) ∧
          ∃ v : Fin h, Nat.Prime (m + (c.val * h + v.val))

def H4 : Prop :=
  (∀ (B : ℝ), 2 ≤ B → ∀ (J : ℕ) (T : Finset (Fin J)), T.card = 9 →
    ∀ᶠ X : ℕ in Filter.atTop,
      let h := ⌊100 / B ^ 2 * Real.log X⌋₊
      ∃ m ∈ Finset.Ioc X (2 * X),
        (∀ b : Fin J, ∀ u : Fin h, Nat.Prime (m + (b.val * h + u.val)) → b ∈ T) ∧
        ∃ b c : Fin J, b ≠ c ∧ (∃ u : Fin h, Nat.Prime (m + (b.val * h + u.val))) ∧
          ∃ v : Fin h, Nat.Prime (m + (c.val * h + v.val))) →
    ∀ β : Fin 9 → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
    ∃ i j, i < j ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => (primeGap (n k) : ℝ) / Real.log (Nat.nth Nat.Prime (n k)))
        atTop (𝓝 (β j - β i))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1.H1 := by
  intro distribution weights grid sample β nonneg strict
  exact sample (grid distribution weights) β nonneg strict.monotone

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R3
