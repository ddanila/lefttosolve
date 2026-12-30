import OMAReductions.R_arxiv_1909_06914_R2

/-!
Comparison for Gravner and Liu, Conjecture 6.2, single-neighbor case.
The external input below is Theorem 2 of @PythonProgrammer77, December 28,
2026. This is a conditional comparison. It does not formalize the limit law.
Uses their one_site and pointwise lemmas in reduction #397599, following
@perturbedmuffin and @kkvirani on the one-site action.
-/

open Filter MeasureTheory Finset OMA.R_arxiv_1909_06914_R2
open scoped Topology
namespace SingleNeighbor
noncomputable section

abbrev MapOn (n : ℕ) := Fin n → Fin n
abbrev Table (n : ℕ) := (Fin 1 → Fin n) → Fin n

def readTable (n : ℕ) : Table n ≃ MapOn n where
  toFun g a := g (fun _ => a)
  invFun f v := f (v 0)
  left_inv g := by
    funext v
    exact congrArg g (funext fun i => congrArg v (Subsingleton.elim 0 i))
  right_inv _ := rfl

/-- Longest least return time on primitive words under letterwise iteration. -/
def period {n : ℕ} (s : ℕ) (f : MapOn n) : ℕ :=
  sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
    (∀ a : ZMod s, a ≠ 0 → ∃ i, w (i + a) ≠ w i) ∧
    (∀ i, f^[t] (w i) = w i) ∧
    ∀ u : ℕ, 0 < u → u < t → ¬ ∀ i, f^[u] (w i) = w i}

/-- The statistic used by H1, including its s = 1 exception. -/
def tuple {n : ℕ} (s : ℕ) (g : Table n) : ℕ :=
  sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
    (s = 1 ∨ ∃ i j, w i ≠ w j) ∧
    (∀ i, (fun a : Fin n => g (fun _ => a))^[t] (w i) = w i) ∧
    ∀ u : ℕ, 0 < u → u < t → ¬ ∀ i, (fun a : Fin n => g (fun _ => a))^[u] (w i) = w i}

lemma same_period {s n : ℕ} (g : Table n) : tuple s g = period s (readTable n g) := by
  refine (one_site (s := s) g).symm.trans ?_
  unfold period
  apply congrArg sSup
  ext t
  change (_ ∧ ∃ w : ZMod s → Fin n, _) ↔ (_ ∧ ∃ w : ZMod s → Fin n, _)
  refine and_congr_right fun _ => ?_
  apply exists_congr
  intro w
  simp only [ne_eq, pointwise, readTable, Equiv.coe_fn_mk]

open scoped Classical in
def mappingCDF (s n : ℕ) (x : ℝ) : ℝ :=
  ((univ.filter (fun f : MapOn n =>
    (period s f : ℝ) / (n : ℝ)^((s : ℝ)/2) ≤ x)).card : ℝ) /
    (Fintype.card (MapOn n) : ℝ)

open scoped Classical in
lemma same_cdf (s n : ℕ) (x : ℝ) :
    ((univ.filter (fun g : Table n =>
      (tuple s g : ℝ) / (n : ℝ)^((s : ℝ)/2) ≤ x)).card : ℝ) /
      (Fintype.card (Table n) : ℝ) = mappingCDF s n x := by
  unfold mappingCDF
  rw [Fintype.card_congr (readTable n)]
  congr 2
  exact card_equiv (readTable n) (fun g => by simp only [mem_filter, mem_univ, same_period])

def MappingLaw : Prop := ∀ s : ℕ, 1 ≤ s →
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x : ℝ, μ {x} ≠ 1) ∧
    ∀ x : ℝ, μ {x} = 0 →
      Tendsto (fun n => mappingCDF s n x) atTop (𝓝 (μ (Set.Iic x)).toReal)

theorem comparison (law : MappingLaw) : H1 := by
  intro s hs
  obtain ⟨μ, hμ, hnd, hl⟩ := law s hs
  refine ⟨μ, hμ, hnd, fun x hx => ?_⟩
  apply (hl x hx).congr
  intro n
  exact (same_cdf s n x).symm

#print axioms comparison
end
end SingleNeighbor
