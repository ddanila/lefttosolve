import Mathlib
import MO481653.SimplePairings
import MO481653.Parity

namespace MO481653

open Filter OMA.S_mo_481653
open scoped Classical Topology

theorem connectedProbability_eq_one_sub {m : ℕ} (hm : 0 < m)
    (hs : 0 < simplePairingFraction (profileStubDegree m)) :
    connectedProbability m =
      1 - degreeGraphFraction (profileStubDegree m) (fun G => ¬ G.Preconnected) := by
  have hn : Nat.card (Profile m) ≠ 0 := by
    intro hz
    unfold simplePairingFraction at hs
    rw [simplePairings_card_all] at hs
    change Nat.card (DegreeProfile (profileStubDegree m)) = 0 at hz
    rw [hz] at hs
    simp at hs
  have hpos : (0 : ℝ) < Nat.card (Profile m) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hV : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have he (G : Profile m) : ¬ G.val.Preconnected ↔ ¬ G.val.Connected := by
    rw [SimpleGraph.connected_iff]
    exact not_congr (and_iff_left hV).symm
  have hbad : Nat.card {G : Profile m // ¬ G.val.Preconnected} =
      Nat.card (Profile m) - Nat.card {G : Profile m // G.val.Connected} := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
    simp [Nat.card_eq_fintype_card]
  have hle : Nat.card {G : Profile m // G.val.Connected} ≤ Nat.card (Profile m) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  change _ = 1 - (Nat.card {G : Profile m // ¬ G.val.Preconnected} : ℝ) / (Nat.card (Profile m) : ℝ)
  rw [connectedProbability, hbad, Nat.cast_sub hle]
  field_simp
  ring

theorem probability_even_limit_of_simple_lower_bound {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ k : ℕ in atTop, ε ≤ simplePairingFraction (profileStubDegree (2 * k))) :
    Tendsto (fun k : ℕ => probability (2 * k)) atTop (𝓝 1) := by
  apply probability_even_limit_of_connected_limit
  let B (k : ℕ) := degreeGraphFraction (profileStubDegree (2 * k)) (fun G => ¬ G.Preconnected)
  have hlo : ∀ᶠ k : ℕ in atTop, 0 ≤ B k :=
    Eventually.of_forall fun _ => by unfold B degreeGraphFraction; positivity
  have hup : ∀ᶠ k : ℕ in atTop, B k ≤ disconnectedProfilePairingFraction (2 * k) / ε := by
    filter_upwards [h] with k hk
    apply (le_div_iff₀ hε).mpr
    have hB : 0 ≤ B k := by unfold B degreeGraphFraction; positivity
    exact (mul_le_mul_of_nonneg_left hk hB).trans
      (degreeGraphFraction_mul_simplePairingFraction_le (profileStubDegree (2 * k))
        (fun G => ¬ G.Preconnected))
  have hscale : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k; omega) tendsto_id
  have hupper : Tendsto (fun k => disconnectedProfilePairingFraction (2 * k) / ε) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div] using
      (disconnectedProfilePairingFraction_tendsto.comp hscale).div_const ε
  have hB : Tendsto B atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlo hup
  have hlimit : Tendsto (fun k => 1 - B k) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hB
  apply hlimit.congr'
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with k hk hkn
  exact (connectedProbability_eq_one_sub (by omega) (hε.trans_le hk)).symm

theorem solution_of_simple_lower_bound {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ k : ℕ in atTop, ε ≤ simplePairingFraction (profileStubDegree (2 * k))) :
    type_of% @OMA.S_mo_481653.main :=
  ⟨fun _ G => halfDegrees_iff_componentDegreeSum G,
    fun _ G => connected_hasHalfFactor_iff_even G,
    probability_odd, probability_even_limit_of_simple_lower_bound hε h⟩

end MO481653
