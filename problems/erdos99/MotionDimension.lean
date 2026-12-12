import Mathlib

namespace Erdos99Local

open Matrix Module LinearMap Relation

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-- The strict mixed bound supplies one more degree of freedom than
the two translations and one angular speed per basis stress. -/
theorem motion_dimension (R : Matrix E (V × Fin 2) ℝ)
    (bound : Fintype.card E + 2 < 2 * Fintype.card V)
    (count : Fintype.card I = finrank ℝ (ker Rᵀ.mulVecLin)) :
    Fintype.card I + 2 < finrank ℝ (ker R.mulVecLin) := by
  have a := R.mulVecLin.finrank_range_add_finrank_ker
  have b := Rᵀ.mulVecLin.finrank_range_add_finrank_ker
  have eq : finrank ℝ (range Rᵀ.mulVecLin) = finrank ℝ (range R.mulVecLin) :=
    rank_transpose R
  rw [eq] at b
  simp only [finrank_pi, Fintype.card_prod, Fintype.card_fin] at a b
  omega

/-- Pin one velocity and measure one angular speed on each stress
support. A zero-energy motion with all these speeds zero has equal
velocities along every supported edge. Connectivity then contradicts
the dimension bound. -/
theorem detected_motion (R : Matrix E (V × Fin 2) ℝ)
    (bound : Fintype.card E + 2 < 2 * Fintype.card V)
    (count : Fintype.card I = finrank ℝ (ker Rᵀ.mulVecLin))
    (base : V) (adj : V → V → Prop) (conn : ∀ i, ReflTransGen adj base i)
    (speed : (ker R.mulVecLin) →ₗ[ℝ] (I → ℝ))
    (energy : I → (ker R.mulVecLin) → ℝ)
    (psd : ∀ i u, 0 ≤ energy i u)
    (rigid : ∀ u, (∀ i, energy i u = 0) → speed u = 0 →
      ∀ a b, adj a b → ∀ j, u.val (a,j) = u.val (b,j)) :
    ∃ u, ∃ i, 0 < energy i u := by
  by_contra! h
  let pin : (ker R.mulVecLin) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun u j => u.val (base,j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective (speed.prod pin) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hs : speed u = 0 := congrArg Prod.fst hu
    have hp : pin u = 0 := congrArg Prod.snd hu
    have edge := rigid u (fun i => le_antisymm (h u i) (psd i u)) hs
    have constant (v : V) (p : ReflTransGen adj base v) (j : Fin 2) :
        u.val (v,j) = 0 := by
      induction p with
      | refl => exact congrFun hp j
      | tail _ e ih => exact (edge _ _ e j).symm.trans ih
    apply Subtype.ext
    funext x
    exact constant x.1 (conn x.1) x.2
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod, finrank_pi, finrank_pi, Fintype.card_fin] at le
  exact (motion_dimension R bound count).not_ge le

/-- If the weights and the weights times the angular speeds are both
balanced, the speeds are constant on a minimal positive stress support.
Subtract the minimum supported speed to get a nonnegative stress
missing at least one supported edge. -/
theorem constant_speed {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : (E → ℝ) →ₗ[ℝ] W) (w ω : E → ℝ) (hw : ∀ i, 0 ≤ w i)
    (bal : T w = 0) (rot : T (fun i => w i * ω i) = 0)
    (minimal : ∀ z : E → ℝ, T z = 0 → (∀ i, 0 ≤ z i) →
      (∀ i, w i = 0 → z i = 0) → (∃ i, 0 < w i ∧ z i = 0) → z = 0)
    (a : E) (ha : 0 < w a) :
    ∀ i, 0 < w i → ω i = ω a := by
  classical
  let S := Finset.univ.filter (fun i => 0 < w i)
  have mem (i : E) : i ∈ S ↔ 0 < w i := by simp [S]
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S ω ⟨a,(mem a).mpr ha⟩
  let z := (fun i => w i * ω i) - ω b • w
  have formula (i : E) : z i = w i * (ω i - ω b) := by
    simp [z, mul_sub, mul_comm]
  have zero : z = 0 := by
    apply minimal
    · simp [z, rot, bal]
    · intro i
      rw [formula]
      rcases (hw i).eq_or_lt with he|hp
      · simp [← he]
      · exact mul_nonneg hp.le (sub_nonneg.mpr (hmin i ((mem i).mpr hp)))
    · intro i hi
      simp [formula, hi]
    · exact ⟨b, (mem b).mp hb, by simp [formula]⟩
  have same (i : E) (hi : 0 < w i) : ω i = ω b := by
    have hz : w i * (ω i - ω b) = 0 := (formula i).symm.trans (congrFun zero i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi.ne')
  exact fun i hi => (same i hi).trans (same a ha).symm

section StressSpan
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def MinimalStress (T : (E → ℝ) →ₗ[ℝ] W) (w : E → ℝ) : Prop :=
  T w = 0 ∧ (∀ i, 0 ≤ w i) ∧ w ≠ 0 ∧
  ∀ z : E → ℝ, T z = 0 → (∀ i, 0 ≤ z i) →
    (∀ i, w i = 0 → z i = 0) → (∃ i, 0 < w i ∧ z i = 0) → z = 0

/-- Subtract as much as possible of a stress on a smaller support.
The two resulting stresses both have strictly smaller support. -/
theorem positive_stress_span (T : (E → ℝ) →ₗ[ℝ] W) (w : E → ℝ)
    (bal : T w = 0) (hw : ∀ i, 0 ≤ w i) :
    w ∈ Submodule.span ℝ {z | MinimalStress T z} := by
  classical
  let supp (v : E → ℝ) := Finset.univ.filter (fun i => 0 < v i)
  have mem (v : E → ℝ) (i : E) : i ∈ supp v ↔ 0 < v i := by simp [supp]
  induction w using WellFounded.induction
    (measure (fun v => (supp v).card)).wf with
  | h w ih =>
    by_cases hz : w = 0
    · rw [hz]; exact Submodule.zero_mem _
    by_cases hmin : MinimalStress T w
    · exact Submodule.subset_span hmin
    have bad : ¬ ∀ z : E → ℝ, T z = 0 → (∀ i, 0 ≤ z i) →
        (∀ i, w i = 0 → z i = 0) → (∃ i, 0 < w i ∧ z i = 0) → z = 0 :=
      fun h => hmin ⟨bal, hw, hz, h⟩
    push Not at bad
    obtain ⟨z,hzbal,hzpos,sub,⟨a,ha,za⟩,hne⟩ := bad
    have ne : (supp z).Nonempty := by
      by_contra emp
      apply hne
      funext i
      exact le_antisymm (le_of_not_gt fun hi => emp ⟨i,(mem z i).mpr hi⟩) (hzpos i)
    obtain ⟨b,hb,least⟩ := Finset.exists_min_image (supp z) (fun i => w i / z i) ne
    have zb := (mem z b).mp hb
    let c := w b / z b
    let v := w - c • z
    have val (i : E) : v i = w i - c * z i := rfl
    have vz (i : E) (hi : w i = 0) : v i = 0 := by simp [val, hi, sub i hi]
    have vp (i : E) : 0 ≤ v i := by
      rw [val]
      rcases (hzpos i).eq_or_lt with he|hp
      · simpa [← he] using hw i
      · exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (least i ((mem z i).mpr hp)))
    have smaller (u : E → ℝ) (hu : ∀ i, w i = 0 → u i = 0)
        (i : E) (hi : 0 < w i) (ui : u i = 0) : (supp u).card < (supp w).card := by
      apply Finset.card_lt_card
      constructor
      · intro j hj
        exact (mem w j).mpr ((hw j).lt_of_ne fun e =>
          ((mem u j).mp hj).ne' (hu j e.symm))
      · intro h
        exact ((mem u i).mp (h ((mem w i).mpr hi))).ne' ui
    have hzmem := ih z (smaller z sub a ha za) hzbal hzpos
    have wb : 0 < w b := (hw b).lt_of_ne fun e => zb.ne' (sub b e.symm)
    have vb : v b = 0 := by rw [val]; simp [c, div_mul_cancel₀ _ zb.ne']
    have hvmem := ih v (smaller v vz b wb vb) (by simp [v, bal, hzbal]) vp
    have total := Submodule.add_mem _ hvmem (Submodule.smul_mem _ c hzmem)
    simpa [v] using total

/-- A strictly positive stress lets us shift every signed stress into
the nonnegative cone. Thus minimal supports span the whole left kernel. -/
theorem stress_span (T : (E → ℝ) →ₗ[ℝ] W) (w : E → ℝ)
    (bal : T w = 0) (hw : ∀ i, 0 < w i) :
    Submodule.span ℝ {z | MinimalStress T z} = ker T := by
  classical
  refine le_antisymm (Submodule.span_le.mpr fun _ hz => hz.1) ?_
  intro x hx
  have tx : T x = 0 := hx
  let c := ∑ i, |x i| / w i
  have pos (i : E) : 0 ≤ (x + c • w) i := by
    have le : |x i| / w i ≤ c :=
      Finset.single_le_sum (f := fun j => |x j| / w j)
        (fun j _ => div_nonneg (abs_nonneg _) (hw j).le) (Finset.mem_univ i)
    change 0 ≤ x i + c * w i
    linarith [(div_le_iff₀ (hw i)).mp le, neg_le_abs (x i)]
  have shifted := positive_stress_span T (x + c • w) (by simp [tx, bal]) pos
  have orig := positive_stress_span T w bal fun i => (hw i).le
  simpa using Submodule.sub_mem _ shifted (Submodule.smul_mem _ c orig)

end StressSpan
#print axioms detected_motion
#print axioms constant_speed
#print axioms stress_span
end Erdos99Local
