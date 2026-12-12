import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-
Construct a polynomial motion. Each coefficient comes from a finite
elimination with strict rows. A stress detecting the coefficient at
order k cannot survive through order 2k, by positive semidefiniteness.
-/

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

end Erdos99Local.Elimination

namespace Erdos99Local

open Finset

variable {X Λ E : Type*}

/-- The stress-weighted order n term of the quadratic displacement. -/
def stressCoeff (Q : Λ → X → X → ℝ) (u : ℕ → X) (l : Λ) (n : ℕ) :=
  ∑ i ∈ range (n+1), Q l (u i) (u (n-i))

/-- Once lower orders are in the kernel, only the middle term can survive. -/
theorem stress_middle (Q : Λ → X → X → ℝ) (u : ℕ → X) (l : Λ) (n : ℕ)
    (sym : ∀ x y, Q l x y = Q l y x)
    (kill : ∀ i, 2*i < n → ∀ y, Q l (u i) y = 0) :
    stressCoeff Q u l n = if 2*(n/2) = n then Q l (u (n/2)) (u (n/2)) else 0 := by
  unfold stressCoeff
  rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
  · split
    · congr 2
      omega
    · rw [kill (n/2) (by omega)]
  · intro i hi hne
    simp only [mem_range] at hi
    by_cases h : 2*i < n
    · exact kill i h _
    · rw [sym, kill (n-i) (by omega)]

/-- A zero diagonal of a positive semidefinite form is in its kernel.
Only the quadratic expansion on lines is needed. -/
theorem stress_kernel (q : X → X → ℝ)
    (line : ∀ x y t, 0 ≤ q x x + 2*t*q x y + t^2*q y y)
    (x : X) (hx : q x x = 0) (y : X) : q x y = 0 := by
  have hy : 0 ≤ q y y := by simpa using line y y 0
  have hp : 0 < q y y + 1 := by linarith
  have h := line x y (-q x y / (q y y + 1))
  rw [hx] at h
  field_simp at h
  by_contra hn
  nlinarith [sq_pos_of_ne_zero hn, mul_nonneg (sq_nonneg (q x y)) hy]

/-- At step n the constraints in S n have vanishing coefficients through
order n. Every stress that survives a step has zero pairing at that order.
We can therefore bound the next stress pairing before choosing the next
displacement coefficient. -/
theorem stress_invariant (Q : Λ → X → X → ℝ) (u : ℕ → X)
    (S : ℕ → Finset E) (supported : Λ → Finset E → Prop)
    (sym : ∀ l x y, Q l x y = Q l y x)
    (initial : ∀ l y, Q l (u 0) y = 0)
    (restrict : ∀ n l, supported l (S (n+1)) → supported l (S n))
    (psd : ∀ n l, supported l (S n) →
      ∀ x y t, 0 ≤ Q l x x + 2*t*Q l x y + t^2*Q l y y)
    (zero : ∀ n l, supported l (S (n+1)) → stressCoeff Q u l (n+1) = 0) :
    ∀ n l, supported l (S n) → ∀ i, 2*i ≤ n → ∀ y, Q l (u i) y = 0 := by
  intro n
  induction n with
  | zero =>
    intro l _ i hi
    have : i = 0 := by omega
    subst i
    exact initial l
  | succ n ih =>
    intro l hl i hi
    have prev := ih l (restrict n l hl)
    by_cases h : 2*i ≤ n
    · exact prev i h
    have hz := zero n l hl
    rw [stress_middle Q u l (n+1) (sym l) (fun j hj => prev j (by omega)),
        if_pos (by omega), show (n+1)/2 = i by omega] at hz
    exact stress_kernel (Q l) (psd _ l hl) _ hz

/-- If each nonempty survivor set admits a stress detecting the most
recent coefficient, the survivor count drops at every doubling. -/
theorem stress_termination (Q : Λ → X → X → ℝ) (u : ℕ → X)
    (S : ℕ → Finset E) (supported : Λ → Finset E → Prop)
    (sym : ∀ l x y, Q l x y = Q l y x)
    (initial : ∀ l y, Q l (u 0) y = 0)
    (restrict : ∀ n l, supported l (S (n+1)) → supported l (S n))
    (psd : ∀ n l, supported l (S n) →
      ∀ x y t, 0 ≤ Q l x x + 2*t*Q l x y + t^2*Q l y y)
    (zero : ∀ n l, supported l (S (n+1)) → stressCoeff Q u l (n+1) = 0)
    (nested : Antitone S)
    (detect : ∀ n, 0 < n → (S n).Nonempty →
      ∃ l, supported l (S n) ∧ 0 < Q l (u n) (u n)) :
    S (2 ^ (S 1).card) = ∅ := by
  have inv := stress_invariant Q u S supported sym initial restrict psd zero
  have bound (k : ℕ) : (S (2^k)).card ≤ (S 1).card - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      have sub : S (2*2^k) ⊆ S (2^k) := nested (by omega)
      by_cases h : (S (2^k)).Nonempty
      · obtain ⟨l, hl, hp⟩ := detect (2^k) (by positivity) h
        have ne : S (2*2^k) ≠ S (2^k) := by
          intro he
          rw [← he] at hl
          exact hp.ne' (inv _ l hl (2^k) le_rfl _)
        have lt := card_lt_card (show S (2*2^k) ⊂ S (2^k) from
          ⟨sub, fun back => ne (Subset.antisymm sub back)⟩)
        omega
      · have empty := not_nonempty_iff_eq_empty.mp h
        have := card_le_card sub
        rw [empty, card_empty] at this
        omega
  apply card_eq_zero.mp
  simpa using bound (S 1).card

end Erdos99Local

namespace Erdos99Local.Elimination

open Finset
noncomputable section

def history {A : Type*} (a : A) (f : ℕ → (ℕ → A) → A) : ℕ → A
  | 0 => a
  | n+1 => f n (fun i => if _h : i ≤ n then history a f i else a)
termination_by n => n

variable {W E : Type*} [AddCommGroup W] [Module ℝ W] [Fintype E]
variable (R : W →ₗ[ℝ] (E → ℝ)) (B : E → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)

def energy (w : E → ℝ) (x y : W) : ℝ := ∑ e, w e * B e x y
def rhs (u : ℕ → W) (n : ℕ) (e : E) : ℝ :=
  ∑ i ∈ range (n+1), B e (u i) (u (n-i))

theorem pairing (u : ℕ → W) (n : ℕ) (w : E → ℝ) :
    ∑ e, w e * rhs B u n e = stressCoeff (energy B) u w n := by
  simp only [rhs, mul_sum, stressCoeff, energy]
  rw [sum_comm]

omit [Fintype E] in
theorem rhs_prefix (u v : ℕ → W) (n : ℕ) (h0 : u 0 = 0)
    (matchUp : ∀ i ≤ n, v i = u i) :
    rhs B v (n+1) = rhs B u (n+1) := by
  funext e
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  by_cases z : i = 0
  · simp [z, matchUp 0 (Nat.zero_le _), h0]
  by_cases last : i = n+1
  · simp [last, matchUp 0 (Nat.zero_le _), h0]
  rw [matchUp i (by omega), matchUp (n+1-i) (by omega)]

def ValidStep (S : Finset E) (b : E → ℝ) (p : Finset E × W) : Prop :=
  p.1 ⊆ S ∧
  (∀ w, Stress R p.1 w → ∑ i, w i * b i = 0) ∧
  (p.1.Nonempty → ∃ w, Stress R p.1 w ∧ 0 < energy B w p.2 p.2) ∧
  ((∀ w, Stress R S w → 0 ≤ ∑ i, w i * b i) →
    ∀ i ∈ S, 0 ≤ b i + R p.2 i ∧ (b i + R p.2 i = 0 ↔ i ∈ p.1))

theorem energy_line (sym : ∀ e x y, B e x y = B e y x)
    (w : E → ℝ) (x y : W) (t : ℝ) :
    energy B w (x + t • y) (x + t • y) =
      energy B w x x + 2*t*energy B w x y + t^2*energy B w y y := by
  simp only [energy, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [sym i y x]
  ring

def Detects : Prop :=
  ∀ T : Finset E, T.Nonempty → (∀ i ∈ T, ∃ w, Stress R T w ∧ 0 < w i) →
    ∃ w v, Stress R T w ∧ (∀ i ∈ T, R v i = 0) ∧ 0 < energy B w v v

def Positive : Prop :=
  ∀ S w, Stress R S w → ∀ x, 0 ≤ energy B w x x

theorem step_exists (sym : ∀ e x y, B e x y = B e y x)
    (psd : Positive R B) (det : Detects R B) (S : Finset E) (b : E → ℝ) :
    ∃ p, ValidStep R B S b p := by
  classical
  by_cases test : ∀ w, Stress R S w → 0 ≤ ∑ i, w i * b i
  · obtain ⟨T,x,sub,ok,hp⟩ := choose_motion R S b test (fun w v => energy B w v v)
      (by intros; rw [energy_line B sym, energy_line B sym]; ring)
      (psd S) (fun T _ => det T)
    refine ⟨(T,x),sub,?_,hp,fun _ => ok⟩
    intro w hw
    rw [← add_zero (∑ i, w i * b i), ← hw.2.2 x, ← sum_add_distrib]
    rw [hw.2.2 x]
    apply sum_eq_zero
    intro i _
    by_cases h : i ∈ T
    · rw [← mul_add, (ok i (sub h)).2.mpr h, mul_zero]
    · simp [hw.2.1 i h]
  · refine ⟨(∅,0),empty_subset _,?_,by simp,fun t => (test t).elim⟩
    intro w hw
    exact sum_eq_zero fun i _ => by rw [hw.2.1 i (by simp), zero_mul]

theorem valid_series (sym : ∀ e x y, B e x y = B e y x)
    (psd : Positive R B) (det : Detects R B) :
    ∃ (S : ℕ → Finset E) (u : ℕ → W), S 0 = univ ∧ u 0 = 0 ∧
      ∀ n, ValidStep R B (S n) (rhs B u (n+1)) (S (n+1),u (n+1)) := by
  classical
  choose f hf using step_exists R B sym psd det
  let g := fun (n : ℕ) (v : ℕ → Finset E × W) =>
    f (v n).1 (rhs B (fun i => (v i).2) (n+1))
  let a : Finset E × W := (univ,0)
  let p := history a g
  have init : p 0 = a := by unfold p; rw [history]
  refine ⟨fun i => (p i).1,fun i => (p i).2,congrArg Prod.fst init,congrArg Prod.snd init,?_⟩
  intro n
  let v := fun i => if i ≤ n then p i else a
  have step : p (n+1) = g n v := by
    unfold p
    rw [history]
    rfl
  have pref (i) (hi : i ≤ n) : v i = p i := if_pos hi
  have eq := rhs_prefix B (fun i => (p i).2) (fun i => (v i).2) n
    (by rw [init]) (fun i hi => congrArg Prod.snd (pref i hi))
  change ValidStep R B (p n).1 _ (p (n+1))
  rw [step]
  have h := hf (v n).1 (rhs B (fun i => (v i).2) (n+1))
  unfold g
  rw [pref n le_rfl,eq] at h ⊢
  exact h

theorem finite_series (sym : ∀ e x y, B e x y = B e y x)
    (psd : Positive R B) (det : Detects R B) :
    ∃ (u : ℕ → W) (N : ℕ), u 0 = 0 ∧ N ≤ 2 ^ Fintype.card E ∧
      ∀ e, ∃ n ≤ N, 0 < rhs B u n e + R (u n) e ∧
        ∀ j < n, rhs B u j e + R (u j) e = 0 := by
  classical
  obtain ⟨S,u,full,init,h⟩ := valid_series R B sym psd det
  have nested : Antitone S := antitone_nat_of_succ_le fun n => (h n).1
  have sy (w : E → ℝ) (x y : W) : energy B w x y = energy B w y x := by
    unfold energy
    exact sum_congr rfl fun e _ => by rw [sym e x y]
  have z (w : E → ℝ) (y : W) : energy B w (u 0) y = 0 := by simp [energy,init]
  have res (n : ℕ) w (hw : Stress R (S (n+1)) w) : Stress R (S n) w :=
    ⟨hw.1,fun i hi => hw.2.1 i (mt (@(h n).1 i) hi),hw.2.2⟩
  have line (n : ℕ) w (hw : Stress R (S n) w) (x y : W) (t : ℝ) :
      0 ≤ energy B w x x + 2*t*energy B w x y + t^2*energy B w y y := by
    rw [← energy_line B sym]
    exact psd _ _ hw _
  have zero (n : ℕ) w (hw : Stress R (S (n+1)) w) :
      stressCoeff (energy B) u w (n+1) = 0 := by
    rw [← pairing]
    exact (h n).2.1 w hw
  have inv := stress_invariant (energy B) u S (fun w T => Stress R T w) sy z res line zero
  have done := stress_termination (energy B) u S (fun w T => Stress R T w) sy z res line zero
    nested (by rintro (_|n) hn ne; · omega
               exact (h n).2.2.1 ne)
  have ok (n) := (h n).2.2.2 (by
    intro w hw
    rw [pairing,stress_middle _ _ _ _ (sy w) (fun i hi => inv n w hw i (by omega))]
    split
    · exact psd _ _ hw _
    · exact le_rfl)
  let N := 2 ^ (S 1).card
  refine ⟨u,N,init,Nat.pow_le_pow_right (by decide) (card_le_univ _),?_⟩
  intro e
  have ex : ∃ n, e ∉ S n := ⟨N,by rw [show S N = ∅ from done]; simp⟩
  have before := fun j (hj : j < Nat.find ex) => not_not.mp (Nat.find_min ex hj)
  refine ⟨Nat.find ex,Nat.find_min' ex (show e ∉ S N by rw [show S N = ∅ from done]; simp),?_,?_⟩
  · have hn := Nat.find_spec ex
    cases he : Nat.find ex with
    | zero => simp [he,full] at hn
    | succ k =>
      rw [he] at hn
      have hh := ok k e (before k (by omega))
      exact hh.1.lt_of_ne (Ne.symm (mt hh.2.mp hn))
  · rintro (_|j) hj
    · simp [rhs,init]
    · exact (ok j e (before j (by omega))).2.mpr (before _ hj)

open Filter Topology

theorem leading_positive (a : ℕ → ℝ) (N n : ℕ) (hn : n ≤ N)
    (hp : 0 < a n) (hz : ∀ i < n, a i = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ∑ i ∈ range (N+1), t^i * a i := by
  let f := fun t : ℝ => ∑ i ∈ range (N+1), t^(i-n) * a i
  have cont : Continuous f := by unfold f; fun_prop
  have init : 0 < f 0 := by
    unfold f
    rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · simpa using hp
    · intro i _ ne
      rcases lt_or_gt_of_ne ne with h|h
      · simp [hz i h]
      · simp [zero_pow (show i-n ≠ 0 by omega)]
  filter_upwards [self_mem_nhdsWithin,
    (cont.continuousAt.eventually (lt_mem_nhds init)).filter_mono nhdsWithin_le_nhds]
    with t ht hf
  have pos : 0 < t := ht
  apply lt_of_lt_of_eq (mul_pos (pow_pos pos n) (show 0 < f t from hf))
  symm
  unfold f
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rcases lt_or_ge i n with h|h
  · simp [hz i h]
  · rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

theorem triangle_sum (N : ℕ) (f : ℕ → ℕ → ℝ)
    (zero : ∀ i j, 2*N < i+j → f i j = 0) :
    (∑ i ∈ range (2*N+1), ∑ j ∈ range (2*N+1), f i j) =
    ∑ k ∈ range (2*N+1), ∑ i ∈ range (k+1), f i (k-i) := by
  let s := range (2*N+1) ×ˢ range (2*N+1)
  let t := s.filter (fun p => p.1 + p.2 ≤ 2*N)
  rw [← sum_product', sum_sigma']
  have eq : ∑ p ∈ t, f p.1 p.2 = ∑ p ∈ s, f p.1 p.2 := by
    refine sum_subset (filter_subset _ _) ?_
    intro p hp h
    exact zero _ _ (lt_of_not_ge (fun hle => h (mem_filter.mpr ⟨hp,hle⟩)))
  rw [← eq]
  refine sum_bij' (fun p _ => ⟨p.1+p.2,p.1⟩) (fun p _ => (p.2,p.1-p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp [t,s] at h ⊢
    omega
  · rintro ⟨k,i⟩ h
    simp [t,s] at h ⊢
    omega
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨k,i⟩ h
    simp at h
    simp [Nat.add_sub_of_le (show i ≤ k by omega)]
  · rintro ⟨i,j⟩ _
    simp

def path (u : ℕ → W) (N : ℕ) (t : ℝ) := ∑ i ∈ range (2*N+1), t^i • u i

omit [Fintype E] in
theorem expansion (u : ℕ → W) (N : ℕ) (tail : ∀ i > N, u i = 0) (e : E) (t : ℝ) :
    B e (path u N t) (path u N t) + R (path u N t) e =
    ∑ k ∈ range (2*N+1), t^k * (rhs B u k e + R (u k) e) := by
  have h := triangle_sum N (fun i j => t^j * (t^i * B e (u i) (u j))) (by
    intro i j hij
    rcases (show N < i ∨ N < j by omega) with hi|hj
    · simp [tail i hi]
    · simp [tail j hj])
  unfold path
  rw [map_sum (B e), LinearMap.sum_apply]
  simp only [map_sum, map_smul, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_add, sum_add_distrib]
  rw [h]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [rhs,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [← mul_assoc, ← pow_add, Nat.add_comm (k-i), Nat.add_sub_of_le (show i ≤ k by omega)]

/-- Simultaneous strict improvement along one polynomial path from zero. -/
theorem perturb (sym : ∀ e x y, B e x y = B e y x)
    (psd : Positive R B) (det : Detects R B) :
    ∃ (u : ℕ → W) (N : ℕ), path u N 0 = 0 ∧ N ≤ 2 ^ Fintype.card E ∧
      (∀ i > N, u i = 0) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, 0 < B e (path u N t) (path u N t) + R (path u N t) e := by
  obtain ⟨v,N,h0,bound,lead⟩ := finite_series R B sym psd det
  let u := fun i => if i ≤ N then v i else 0
  have tail (i) (hi : N < i) : u i = 0 := if_neg (not_le.mpr hi)
  have pref (i) (hi : i ≤ N) : u i = v i := if_pos hi
  refine ⟨u,N,?_,bound,tail,?_⟩
  · apply sum_eq_zero
    intro i _
    by_cases h : i = 0
    · simp [h,pref 0 (Nat.zero_le _),h0]
    · simp [zero_pow h]
  rw [eventually_all]
  intro e
  obtain ⟨n,hn,hp,hz⟩ := lead e
  have same (i) (hi : i ≤ N) : rhs B u i e + R (u i) e = rhs B v i e + R (v i) e := by
    rw [pref i hi]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [pref j (by omega),pref (i-j) (by omega)]
  have strict := leading_positive (fun i => rhs B u i e + R (u i) e) (2*N) n
    (by omega) ((same n hn).symm ▸ hp) (fun i hi => (same i (by omega)).trans (hz i hi))
  exact strict.mono fun t ht => by rw [expansion R B u N tail]; exact ht

end
end Erdos99Local.Elimination

open Filter Topology Erdos99Local.Elimination

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1.H3 := by
  intro V E _ _ _ R B stress sym psd det U hU
  obtain ⟨u,N,h0,_,_,hp⟩ := perturb R B sym psd det
  have hc : Continuous (path u N) := by unfold path; fun_prop
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, path u N t ∈ U :=
    (hc.continuousAt.eventually (show U ∈ 𝓝 (path u N 0) by rw [h0]; exact hU)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,ht,good⟩ := (hu.and hp).exists
  exact ⟨path u N t,ht,good⟩
