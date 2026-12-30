import OMAReductions.R_arxiv_1909_06914_R2

/-!
Gravner and Liu, Conjecture 6.2. Comparison with Theorem 1 and §7 of
@PythonProgrammer77's manuscript of December 28, 2026. We regard convergence
to the common law as an external hypothesis. In the converse direction we
use the proved avoidance lemma of the same author in reduction #397599.
-/

open Filter MeasureTheory Finset OMA.R_arxiv_1909_06914_R2
open scoped Topology
namespace OverlappingInputs
noncomputable section

/-- At most two nonzero terms suffice for the alternating expansion. -/
def coeff (p : ℝ) (j : ℕ) : ℝ := if j = 0 then 1 else if j = 1 then 1-p else 0

lemma series (p : ℝ) : HasSum (fun j => (-1:ℝ)^j * coeff p j) p := by
  have he : (∑ j ∈ ({0, 1} : Finset ℕ), (-1:ℝ)^j * coeff p j) = p := by
    simp [coeff]
  have goal : HasSum (fun j => (-1:ℝ)^j * coeff p j)
      (∑ j ∈ ({0, 1} : Finset ℕ), (-1:ℝ)^j * coeff p j) :=
    hasSum_sum_of_ne_finset_zero (s := ({0, 1} : Finset ℕ))
      (f := fun j => (-1:ℝ)^j * coeff p j) (fun j hj => by
        simp only [mem_insert, mem_singleton, not_or] at hj
        simp [coeff, hj.1, hj.2])
  rwa [he] at goal

variable {A : ℕ → Type} [∀ n, Fintype (A n)]

def freq (P : ∀ n, A n → Prop) [∀ n, DecidablePred (P n)] (n : ℕ) : ℝ :=
  ((univ.filter (P n)).card : ℝ) / (Fintype.card (A n) : ℝ)

lemma of_cdf {P : ∀ n, A n → Prop} [∀ n, DecidablePred (P n)]
    (hne : ∀ n, 0 < n → Nonempty (A n)) {p : ℝ}
    (h : Tendsto (freq P) atTop (𝓝 p)) :
    ∃ Y : ∀ n, A n → ℕ,
      Tendsto (fun n => freq P n - ((univ.filter (fun a : A n => Y n a = 0)).card : ℝ)
        / (Fintype.card (A n) : ℝ)) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n =>
        (∑ a : A n, ((Y n a).choose j : ℝ)) / (Fintype.card (A n) : ℝ))
        atTop (𝓝 (coeff p j)) := by
  let Y : ∀ n, A n → ℕ := fun n a => if P n a then 0 else 1
  refine ⟨Y, ?_, ?_⟩
  · have eq (n) : (fun a : A n => Y n a = 0) = P n := by
      ext a
      simp [Y]
    simp only [eq, freq, sub_self]
    exact tendsto_const_nhds
  · rintro (_|(_|j))
    · simp only [coeff, if_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      have := hne n hn
      have hc : (Fintype.card (A n) : ℝ) ≠ 0 := by positivity
      simp [hc]
    · have hlim : Tendsto (fun n => 1 - freq P n) atTop (𝓝 (1-p)) :=
        tendsto_const_nhds.sub h
      rw [show coeff p 1 = 1-p by simp [coeff]]
      apply hlim.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      have := hne n hn
      have hc : (Fintype.card (A n) : ℝ) ≠ 0 := by positivity
      have he (a : A n) : ((Y n a).choose 1 : ℝ) = 1 - if P n a then 1 else 0 := by
        by_cases ha : P n a <;> simp [Y, ha]
      simp only [he, sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [sub_div, div_self hc]
      rfl
    · have hz (n) (a : A n) : (Y n a).choose (j+2) = 0 := by
        exact Nat.choose_eq_zero_of_lt (by unfold Y; split <;> omega)
      simp [hz, coeff]

abbrev Rule (r n : ℕ) := (Fin r → Fin n) → Fin n

def event (s r : ℕ) (x : ℝ) (n : ℕ) (g : Rule r n) : Prop :=
  let E (w : ZMod s → Fin n) (i : ZMod s) :=
    g (fun j => w (i + (j.val : ZMod s) - ((r-1 : ℕ) : ZMod s)))
  let L := sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
    (∀ a : ZMod s, a ≠ 0 → ∃ i, w (i+a) ≠ w i) ∧
    E^[t] w = w ∧ ∀ u : ℕ, 0 < u → u < t → E^[u] w ≠ w}
  (L : ℝ) / (n : ℝ)^((s : ℝ)/2) ≤ x

instance (s r : ℕ) (x : ℝ) (n : ℕ) : DecidablePred (event s r x n) :=
  fun g => by unfold event; dsimp only; infer_instance

def CommonLaw : Prop := ∀ s : ℕ, 1 ≤ s →
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x : ℝ, μ {x} ≠ 1) ∧
    ∀ x : ℝ, μ {x} = 0 → ∀ r : ℕ, 2 ≤ r → s < 2*r →
      Tendsto (freq (event s r x)) atTop (𝓝 (μ (Set.Iic x)).toReal)

theorem comparison : CommonLaw ↔ H2 := by
  constructor
  · intro law s hs
    obtain ⟨μ, hμ, hnd, hl⟩ := law s hs
    refine ⟨μ, hμ, hnd, fun x hx => ⟨_, series _, fun r hr hsr => ?_⟩⟩
    exact of_cdf (P := event s r x)
      (fun n hn => ⟨fun _ => (⟨0, hn⟩ : Fin n)⟩) (hl x hx r hr hsr)
  · intro h s hs
    obtain ⟨μ, hμ, hnd, hl⟩ := h s hs
    refine ⟨μ, hμ, hnd, fun x hx r hr hsr => ?_⟩
    obtain ⟨c, hc, hlim⟩ := hl x hx
    obtain ⟨Y, herr, hmom⟩ := hlim r hr hsr
    have result := herr.add (avoidance Y hc hmom)
    simp only [sub_add_cancel, zero_add] at result
    exact result

#print axioms comparison
end
end OverlappingInputs
