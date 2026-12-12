import Mathlib

namespace Erdos99Local.Elimination

open Finset Filter Topology
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Lift from the inequalities annihilating v by taking the largest
lower bound on the new coefficient. -/
theorem lift_lower (s : Finset (W →ₗ[ℝ] ℝ)) (x v : W)
    (flat : ∀ l ∈ s, l v = 0 → 0 ≤ l x)
    (pairs : ∀ l ∈ s, ∀ k ∈ s, 0 < l v → k v < 0 →
      0 ≤ (-k v) * l x + l v * k x)
    (ex : ∃ l ∈ s, 0 < l v) :
    ∃ t : ℝ, ∀ l ∈ s, 0 ≤ l (x + t • v) := by
  classical
  let A := s.filter (fun l => 0 < l v)
  obtain ⟨l,hl,lp⟩ := ex
  have ha : A.Nonempty := ⟨l,mem_filter.mpr ⟨hl,lp⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image A (fun l => -l x / l v) ha
  obtain ⟨ks,kp⟩ := mem_filter.mp hk
  refine ⟨-k x / k v, fun f fs => ?_⟩
  rw [map_add, map_smul, smul_eq_mul]
  rcases lt_trichotomy (f v) 0 with hn|hz|hp
  · have h := pairs k ks f fs kp hn
    field_simp
    linarith
  · simpa [hz] using flat f fs hz
  · have h := (div_le_iff₀ hp).mp (hmax f (mem_filter.mpr ⟨fs,hp⟩))
    linarith

theorem lift (s : Finset (W →ₗ[ℝ] ℝ)) (x v : W)
    (flat : ∀ l ∈ s, l v = 0 → 0 ≤ l x)
    (pairs : ∀ l ∈ s, ∀ k ∈ s, 0 < l v → k v < 0 →
      0 ≤ (-k v) * l x + l v * k x) :
    ∃ t : ℝ, ∀ l ∈ s, 0 ≤ l (x + t • v) := by
  by_cases h : ∃ l ∈ s, 0 < l v
  · exact lift_lower s x v flat pairs h
  push Not at h
  by_cases neg : ∃ l ∈ s, l v < 0
  · obtain ⟨t,ht⟩ := lift_lower s x (-v)
      (by simpa using flat)
      (by
        intro l hl k hk _ hn
        rw [map_neg] at hn
        linarith [h k hk])
      (by simpa using neg)
    exact ⟨-t, by simpa using ht⟩
  push Not at neg
  exact ⟨0,fun l hl => by simpa using flat l hl (le_antisymm (h l hl) (neg l hl))⟩

/-- A strict form of the finite Farkas alternative. Every nonnegative
combination of the rows annihilating the variable directions is tested
on b. Whenever that value is zero the requested slack d must also have
nonpositive value. A single positive slack scale then works for all rows. -/
theorem finite_slack (s : Finset (W →ₗ[ℝ] ℝ)) (dirs : Finset W) (b d : W)
    (test : ∀ l : W →ₗ[ℝ] ℝ, (∀ x, (∀ f ∈ s, 0 ≤ f x) → 0 ≤ l x) →
      (∀ v ∈ dirs, l v = 0) → 0 ≤ l b ∧ (l b = 0 → l d ≤ 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ u ∈ Submodule.span ℝ (dirs : Set W),
      ∀ f ∈ s, 0 ≤ f (b - ε • d + u) := by
  classical
  induction dirs using Finset.induction_on generalizing s with
  | empty =>
    have small : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ f ∈ s, 0 ≤ f (b - t • d) := by
      rw [eventually_all_finset]
      intro f hf
      obtain ⟨hb,hz⟩ := test f (fun _ hx => hx f hf) (by simp)
      simp only [map_sub,map_smul,smul_eq_mul]
      rcases hb.eq_or_lt with he|hp
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
          (show 0 < t from ht).le (hz he.symm)).trans hb)
      · have cont : Continuous (fun t : ℝ => f b - t * f d) := by fun_prop
        have h := cont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
        exact (h.eventually (lt_mem_nhds (by simpa using hp :
          0 < (fun t : ℝ => f b - t * f d) 0))).mono fun _ ht => ht.le
    obtain ⟨t,ht,good⟩ := (small.and self_mem_nhdsWithin).exists
    exact ⟨t,good,0,Submodule.zero_mem _,by simpa using ht⟩
  | @insert v dirs _ ih =>
    let flat := s.filter (fun f => f v = 0)
    let pairs := (s ×ˢ s).filter (fun p => 0 < p.1 v ∧ p.2 v < 0)
    let mix := fun p : (W →ₗ[ℝ] ℝ) × (W →ₗ[ℝ] ℝ) =>
      (-p.2 v) • p.1 + (p.1 v) • p.2
    let A := flat ∪ pairs.image mix
    have reduce (x : W) (hx : ∀ f ∈ s, 0 ≤ f x) (t : ℝ) :
        ∀ f ∈ A, 0 ≤ f (x + t • v) := by
      intro f hf
      rcases mem_union.mp hf with h|h
      · obtain ⟨fs,hf⟩ := mem_filter.mp h
        simpa [map_add,map_smul,hf] using hx f fs
      · obtain ⟨⟨l,k⟩,hp,rfl⟩ := mem_image.mp h
        obtain ⟨hs,hl,hk⟩ := mem_filter.mp hp
        obtain ⟨ls,ks⟩ := mem_product.mp hs
        change 0 < l v at hl
        change k v < 0 at hk
        simp only [mix,LinearMap.add_apply,LinearMap.smul_apply, map_add,map_smul,smul_eq_mul]
        linarith only [mul_nonneg (neg_nonneg.mpr hk.le) (hx l ls),mul_nonneg hl.le (hx k ks)]
    have testA : ∀ l : W →ₗ[ℝ] ℝ, (∀ x, (∀ f ∈ A, 0 ≤ f x) → 0 ≤ l x) →
        (∀ w ∈ dirs, l w = 0) → 0 ≤ l b ∧ (l b = 0 → l d ≤ 0) := by
      intro l nonneg kills
      apply test
      · intro x hx
        exact nonneg x (by simpa using reduce x hx 0)
      · intro w hw
        rcases mem_insert.mp hw with rfl|hin
        · have hz (t : ℝ) := nonneg _ (reduce 0 (by simp) t)
          have a := hz 1
          have b' := hz (-1)
          simp at a b'
          linarith
        · exact kills w hin
    obtain ⟨ε,hε,u,hu,ok⟩ := ih A testA
    obtain ⟨t,ht⟩ := lift s (b - ε • d + u) v
      (fun l hl h => ok l (mem_union_left _ (mem_filter.mpr ⟨hl,h⟩)))
      (by
        intro l hl k hk lp kn
        have pair : (l,k) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hl,hk⟩,lp,kn⟩
        exact ok (mix (l,k)) (mem_union_right _ (mem_image_of_mem mix pair)))
    refine ⟨ε,hε,u + t • v,?_,by simpa [add_assoc] using ht⟩
    exact Submodule.add_mem _ (Submodule.span_mono
      (show (dirs : Set W) ⊆ ↑(insert v dirs : Finset W) by simp) hu)
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

variable {E : Type*} [Fintype E]

def Stress (R : W →ₗ[ℝ] (E → ℝ)) (S : Finset E) (w : E → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ S → w i = 0) ∧ ∀ x, ∑ i, w i * R x i = 0

/-- Coordinate form of the alternative for the surviving rows. -/
theorem row_slack (R : W →ₗ[ℝ] (E → ℝ)) (S : Finset E) (b d : E → ℝ)
    (test : ∀ w, Stress R S w →
      0 ≤ ∑ i, w i * b i ∧ ((∑ i, w i * b i) = 0 → ∑ i, w i * d i ≤ 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ x : W, ∀ i ∈ S, ε * d i ≤ b i + R x i := by
  classical
  obtain ⟨dirs,hd⟩ := isNoetherian_def.mp
    (inferInstance : IsNoetherian ℝ (E → ℝ)) (LinearMap.range R)
  let s := S.image (fun i => (LinearMap.proj i : (E → ℝ) →ₗ[ℝ] ℝ))
  have dual (l : (E → ℝ) →ₗ[ℝ] ℝ)
      (pos : ∀ x, (∀ f ∈ s, 0 ≤ f x) → 0 ≤ l x)
      (kills : ∀ v ∈ dirs, l v = 0) : 0 ≤ l b ∧ (l b = 0 → l d ≤ 0) := by
    let w := fun i : E => l (Pi.single i (1:ℝ))
    have eval (x : E → ℝ) : ∑ i, w i * x i = l x := by
      have split : (∑ i, x i • (Pi.single i (1:ℝ) : E → ℝ)) = x := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      convert congrArg l split using 1
      rw [map_sum]
      exact sum_congr rfl fun i _ => by simp [w,mul_comm]
    have hw : Stress R S w := by
      refine ⟨?_,?_,?_⟩
      · intro i
        apply pos
        intro f hf
        obtain ⟨j,_,rfl⟩ := mem_image.mp hf
        change 0 ≤ (Pi.single i (1:ℝ) : E → ℝ) j
        by_cases eq : j = i <;> simp [eq]
      · intro i hi
        have h : 0 ≤ l (-(Pi.single i (1:ℝ) : E → ℝ)) := by
          apply pos
          intro f hf
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
          have ne : j ≠ i := fun e => hi (e ▸ hj)
          change 0 ≤ -(Pi.single i (1:ℝ) : E → ℝ) j
          simp [ne]
        rw [map_neg] at h
        have h' := pos (Pi.single i (1:ℝ)) (by
          intro f hf
          obtain ⟨j,_,rfl⟩ := mem_image.mp hf
          change 0 ≤ (Pi.single i (1:ℝ) : E → ℝ) j
          by_cases eq : j = i <;> simp [eq])
        exact le_antisymm (neg_nonneg.mp h) h'
      · intro x
        rw [eval]
        have sub : LinearMap.range R ≤ LinearMap.ker l := by
          rw [← hd, Submodule.span_le]
          exact fun v hv => kills v hv
        exact sub (LinearMap.mem_range_self R x)
    simpa only [eval] using test w hw
  obtain ⟨ε,hε,u,hu,ok⟩ := finite_slack s dirs b d dual
  rw [hd] at hu
  obtain ⟨x,rfl⟩ := hu
  refine ⟨ε,hε,x,fun i hi => ?_⟩
  have h := ok (LinearMap.proj i) (mem_image_of_mem _ hi)
  change 0 ≤ b i - ε * d i + R x i at h
  linarith

/-- A feasible choice whose tight rows are exactly the union of supports
of stresses with zero pairing. -/
theorem maximal_slack (R : W →ₗ[ℝ] (E → ℝ)) (S : Finset E) (b : E → ℝ)
    (test : ∀ w, Stress R S w → 0 ≤ ∑ i, w i * b i) :
    ∃ x : W, ∀ i ∈ S, 0 ≤ b i + R x i ∧
      (b i + R x i = 0 ↔ ∃ w, Stress R S w ∧ (∑ j, w j * b j) = 0 ∧ 0 < w i) := by
  classical
  let tight := fun i => ∃ w, Stress R S w ∧ (∑ j, w j * b j) = 0 ∧ 0 < w i
  let d := fun i => if tight i then (0:ℝ) else 1
  obtain ⟨ε,hε,x,hx⟩ := row_slack R S b d (by
    intro w hw
    refine ⟨test w hw,fun hz => sum_nonpos fun i _ => ?_⟩
    rcases (hw.1 i).eq_or_lt with he|hp
    · simp [← he]
    · simp [d,show tight i from ⟨w,hw,hz,hp⟩])
  have nn (i : E) (hi : i ∈ S) : 0 ≤ b i + R x i :=
    le_trans (mul_nonneg hε.le (by unfold d; split <;> simp)) (hx i hi)
  refine ⟨x, fun i hi => ⟨nn i hi,?_,?_⟩⟩
  · intro h
    change tight i
    by_contra hn
    have := hx i hi
    simp [d,hn,h] at this
    exact hε.not_ge this
  · rintro ⟨w,hw,hb,hp⟩
    by_contra nz
    have positive : 0 < ∑ j, w j * (b j + R x j) := by
      apply sum_pos'
      · intro j _
        by_cases hj : j ∈ S
        · exact mul_nonneg (hw.1 j) (nn j hj)
        · simp [hw.2.1 j hj]
      · exact ⟨i,mem_univ _,mul_pos hp ((nn i hi).lt_of_ne (Ne.symm nz))⟩
    simp only [mul_add,sum_add_distrib,hb,hw.2.2 x,zero_add,lt_self_iff_false] at positive

omit [Fintype E] in
/-- A row that is already strict stays strict under a small movement
in the kernel of the tight rows. Both signs of the movement work. -/
theorem move_slack (R : W →ₗ[ℝ] (E → ℝ)) (S T : Finset E)
    (b : E → ℝ) (x v : W)
    (ok : ∀ i ∈ S, 0 ≤ b i + R x i ∧ (b i + R x i = 0 ↔ i ∈ T))
    (fixed : ∀ i ∈ T, R v i = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ S,
      0 ≤ b i + R (x + t • v) i ∧ (b i + R (x + t • v) i = 0 ↔ i ∈ T) := by
  rw [eventually_all_finset]
  intro i hi
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases ht : i ∈ T
  · exact Eventually.of_forall fun _ => by simpa [fixed i ht] using ok i hi
  · have hp := (ok i hi).1.lt_of_ne (Ne.symm (mt (ok i hi).2.mp ht))
    have cont : Continuous (fun t : ℝ => b i + (R x i + t * R v i)) := by fun_prop
    have e : ∀ᶠ t : ℝ in 𝓝 0, 0 < b i + (R x i + t * R v i) :=
      cont.continuousAt.eventually (lt_mem_nhds (by simpa using hp :
        0 < b i + (R x i + (0:ℝ) * R v i)))
    exact e.mono fun t h => ⟨h.le, iff_of_false h.ne' ht⟩

/-- Simultaneous strictness outside the remaining stress supports
and positive energy on at least one of them whenever any remain. -/
theorem choose_motion (R : W →ₗ[ℝ] (E → ℝ)) (S : Finset E) (b : E → ℝ)
    (test : ∀ w, Stress R S w → 0 ≤ ∑ i, w i * b i)
    (q : (E → ℝ) → W → ℝ)
    (par : ∀ w x v (t : ℝ), q w (x + t • v) + q w (x + (-t) • v) =
      2 * q w x + 2 * t^2 * q w v)
    (psd : ∀ w, Stress R S w → ∀ x, 0 ≤ q w x)
    (detect : ∀ T ⊆ S, T.Nonempty → (∀ i ∈ T, ∃ w, Stress R T w ∧ 0 < w i) →
      ∃ w v, Stress R T w ∧ (∀ i ∈ T, R v i = 0) ∧ 0 < q w v) :
    ∃ (T : Finset E) (x : W), T ⊆ S ∧
      (∀ i ∈ S, 0 ≤ b i + R x i ∧ (b i + R x i = 0 ↔ i ∈ T)) ∧
      (T.Nonempty → ∃ w, Stress R T w ∧ 0 < q w x) := by
  classical
  obtain ⟨x,hx⟩ := maximal_slack R S b test
  let T := S.filter fun i => b i + R x i = 0
  have sub : T ⊆ S := filter_subset _ _
  have ok : ∀ i ∈ S, 0 ≤ b i + R x i ∧ (b i + R x i = 0 ↔ i ∈ T) :=
    fun i hi => ⟨(hx i hi).1, by simp [T,hi]⟩
  refine ⟨T,?_⟩
  by_cases ne : T.Nonempty
  · have covered (i : E) (hi : i ∈ T) : ∃ w, Stress R T w ∧ 0 < w i := by
      obtain ⟨hs,hz⟩ := mem_filter.mp hi
      obtain ⟨w,hw,hb,hp⟩ := (hx i hs).2.mp hz
      refine ⟨w,⟨hw.1,?_,hw.2.2⟩,hp⟩
      intro j hj
      by_cases js : j ∈ S
      · by_contra nz
        exact hj ((ok j js).2.mp ((hx j js).2.mpr
          ⟨w,hw,hb,(hw.1 j).lt_of_ne (Ne.symm nz)⟩))
      · exact hw.2.1 j js
    obtain ⟨w,v,hw,fixed,hp⟩ := detect T sub ne covered
    have ws : Stress R S w := ⟨hw.1,fun i hi => hw.2.1 i (mt (@sub i) hi),hw.2.2⟩
    have good := move_slack R S T b x v ok fixed
    have neg := (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa [ContinuousAt] using (continuous_neg.continuousAt (x := (0:ℝ)))).eventually good
    have both := (good.and neg).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    obtain ⟨t,⟨plus,minus⟩,ht⟩ := (both.and self_mem_nhdsWithin).exists
    have tp : 0 < t := ht
    have hsum : 0 < q w (x + t • v) + q w (x + (-t) • v) := by
      rw [par]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (psd w ws x)) (by positivity)
    rcases lt_or_ge 0 (q w (x + t • v)) with h|h
    · exact ⟨_,sub,plus,fun _ => ⟨w,hw,h⟩⟩
    · exact ⟨_,sub,minus,fun _ => ⟨w,hw,by linarith⟩⟩
  · exact ⟨x,sub,ok,fun h => (ne h).elim⟩

#print axioms choose_motion
end Erdos99Local.Elimination
