import Gap
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Mixed
open Tilt Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Any finite list of proposed coordinates admits an uncountable set of
nearby exponents with nearby images. No regularity is assumed.
-/

theorem large_interval {x y : ℝ} (h : x < y) : ¬ (Ioo x y).Countable := by
  intro hc
  have hh := hc.measure_zero volume
  rw [Real.volume_Ioo] at hh
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' hh

variable {δ : ℝ} {S : Set ℝ}

theorem cell (a : ℝ → ℝ) (hd : 0 < δ) (hs : ¬ S.Countable) :
    ∃ T ⊆ S, ¬ T.Countable ∧ ∀ u ∈ T, ∀ v ∈ T, |a u - a v| < δ := by
  let U (k : ℤ) := {u ∈ S | ⌊a u / δ⌋ = k}
  have hw : ∃ k, ¬ (U k).Countable := by
    by_contra! h
    apply hs
    exact (Set.countable_iUnion h).mono (show S ⊆ ⋃ k, U k from by
      intro u hu
      exact mem_iUnion.mpr ⟨⌊a u / δ⌋,hu,rfl⟩)
  obtain ⟨k,hk⟩ := hw
  have bound (u : ℝ) (hu : u ∈ U k) : k*δ ≤ a u ∧ a u < (k+1:ℝ)*δ := by
    have hl := Int.floor_le (a u/δ)
    have hr := Int.lt_floor_add_one (a u/δ)
    rw [hu.2] at hl hr
    exact ⟨(le_div_iff₀ hd).mp hl,(div_lt_iff₀ hd).mp hr⟩
  refine ⟨U k,fun _ h => h.1,hk,?_⟩
  intro u hu v hv
  obtain ⟨hl,hr⟩ := bound u hu
  obtain ⟨hl',hr'⟩ := bound v hv
  rw [abs_sub_lt_iff]
  constructor <;> linarith only [hl,hr,hl',hr']

theorem thin (A : Finset (ℝ → ℝ)) (hd : 0 < δ) (hs : ¬ S.Countable) :
    ∃ T ⊆ S, ¬ T.Countable ∧ ∀ a ∈ A, ∀ u ∈ T, ∀ v ∈ T, |a u - a v| < δ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,hs,by simp⟩
  | @insert a A _ ih =>
    obtain ⟨T,ht,hu,h⟩ := ih
    obtain ⟨U,hU,hg,he⟩ := cell a hd hu
    refine ⟨U,hU.trans ht,hg,?_⟩
    intro b hb u h1 v h2
    rcases Finset.mem_insert.mp hb with rfl|hb'
    · exact he u h1 v h2
    · exact h b hb' u (hU h1) v (hU h2)

theorem triple (hs : ¬ S.Countable) :
    ∃ q ∈ S, ∃ r ∈ S, ∃ p ∈ S, q < r ∧ r < p := by
  have h : S.Infinite := fun hf => hs hf.countable
  obtain ⟨a,ha⟩ := h.nonempty
  obtain ⟨b,hb,hb'⟩ := (h.sdiff <| finite_singleton a).nonempty
  obtain ⟨c,hc,hc'⟩ := (h.sdiff <| (finite_singleton a).insert b).nonempty
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hb' hc'
  rcases lt_or_gt_of_ne hb' with h1|h1 <;> rcases lt_or_gt_of_ne hc'.1 with h2|h2 <;>
    rcases lt_or_gt_of_ne hc'.2 with h3|h3
  · exact ⟨c,hc,b,hb,a,ha,h2,h1⟩
  · linarith
  · exact ⟨b,hb,c,hc,a,ha,h2,h3⟩
  · exact ⟨b,hb,a,ha,c,hc,h1,h3⟩
  · exact ⟨c,hc,a,ha,b,hb,h3,h1⟩
  · exact ⟨a,ha,c,hc,b,hb,h3,h2⟩
  · linarith
  · exact ⟨a,ha,b,hb,c,hc,h1,h2⟩

end Mixed
