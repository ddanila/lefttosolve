import Box
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Simultaneous failure of all the chords with endpoints 0 and m in the
Euclidean plane. At exponent two use the two-frequency example.
At other exponents transfer the one-variable construction.
-/

variable {m j : ℕ} {u : E → ℝ} {p : ℝ}

def Breaks (m : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ j ∈ Finset.Ioo 0 m, u 0^(m-j) * u m^j < u j^m

theorem stability {u : ℕ → ℝ} {s : ℕ → ℕ → ℝ} (h : Breaks m u)
    (hs : ∀ k, Tendsto (fun n : ℕ => s n k / n) atTop (𝓝 (u k))) :
    ∀ᶠ n in atTop, Breaks m (s n) := by
  apply (Finset.Ioo 0 m).eventually_all.mpr
  intro j hj
  have he := (((hs 0).pow (m-j)).mul ((hs m).pow j)).eventually_lt ((hs j).pow m) (h j hj)
  filter_upwards [he,eventually_gt_atTop 0] with n hn hpos
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,← pow_add,
    Nat.sub_add_cancel (Finset.mem_Ioo.mp hj).2.le] at hn
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)^m)).mp hn

theorem two_orders (hm : 1 < m) :
    ∃ (t : ℝ) (n l : ℕ), 0 < t ∧
      Breaks m (nrm (box (waves (band m) (tilt m) t) n l)) := by
  obtain ⟨t,hg,ht⟩ := ((core (by omega : 0 < m)).and self_mem_nhdsWithin).exists
  have hu : Breaks m (osc m t) := fun j hj =>
    hg j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2
  let f := waves (band m) (tilt m) t
  obtain ⟨n,hn⟩ := (stability (s := row f) hu (rows _ _ _)).exists
  obtain ⟨l,hl⟩ := (stability (s := fun l k => nrm (box f n l) k ^ 2)
    hn (boxes _ _ _ n)).exists
  refine ⟨t,n,l,ht,?_⟩
  intro j hj
  have h := hl j hj
  change (nrm (box f n l) 0 ^ 2) ^ (m-j) * (nrm (box f n l) m ^ 2) ^ j <
    (nrm (box f n l) j ^ 2) ^ m at h
  simp only [← pow_mul, Nat.mul_comm 2] at h
  rw [pow_mul,pow_mul,pow_mul,← mul_pow] at h
  exact lt_of_pow_lt_pow_left₀ 2 (pow_nonneg lpNorm_nonneg _) h

theorem all_pos (hf : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (hn : u ≠ 0) (k : ℕ) :
    0 < nrm u k := by
  apply Plane.pos hf hs
  induction k with
  | zero =>
    intro he
    apply hn
    funext x
    have H := congrFun he x
    rw [D,norm_iteratedFDeriv_zero,Pi.zero_apply,norm_eq_zero] at H
    exact H
  | succ k ih =>
    intro he
    have hd := hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    have hc : ∀ x, fderiv ℝ (iteratedFDeriv ℝ k u) x = 0 := by
      intro x
      have H := congrFun he x
      rw [D,Pi.zero_apply] at H
      have H' := ContinuousMultilinearMap.opNorm_zero_iff.mp H
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply] at H'
      let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) ℝ).symm
      exact e.injective (H'.trans e.map_zero.symm)
    have ht := is_const_of_fderiv_eq_zero hd hc
    obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr
      (show IsCompact (tsupport (iteratedFDeriv ℝ k u)) from hs.iteratedFDeriv k).ne_univ
    apply ih
    funext x
    rw [D,ht x y,image_eq_zero_of_notMem_tsupport hy]
    simp

theorem box_ne (K B : ℕ) {t : ℝ} (ht : 0 < t) (n l : ℕ) :
    box (waves K B t) n l ≠ 0 := by
  intro h
  have h0 (r : ℕ) : flat r 0 = 1 := by
    rw [flat,clip,zero_add,sub_zero,smoothTransition.one_of_one_le le_rfl,
      smoothTransition.one_of_one_le (by linarith [length_nonneg r] : 1 ≤ ExactMidpoint.length r + 1),
      one_mul,one_mul]
  have H := congrFun h 0
  simp only [box,cut,map_zero,h0,one_mul,waves,Pi.add_apply,Function.comp_apply,
    sound,mul_zero,cos_zero,mul_one,Pi.zero_apply] at H
  linarith

theorem others (hp : 1 ≤ p) (hn : p ≠ 2) (m : ℕ) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ k, MemLp (D f k) (ENNReal.ofReal p) volume ∧ 0 < Q p f k) ∧ Breaks m (Q p f) := by
  have hz : (p-2)*(2-p) < 0 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  have he : ∀ q ∈ ({p} : Finset ℝ), 1 ≤ q ∧ (q-2)*(2-p) < 0 := by
    simpa using And.intro hp hz
  obtain ⟨_,_,g,_,_,hg,gs,gn,hw⟩ := one_input _ m he
  have hh : ∀ᶠ n in atTop, Breaks m (Q p (strip g n)) := by
    apply (Finset.Ioo 0 m).eventually_all.mpr
    intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Ioo.mp hj
    exact transport hp hg gs hu ((hw p (by simp)).2 j hl hu)
  obtain ⟨n,h⟩ := hh.exists
  have hf := smooth hg (flat_smooth n)
  have hs := compact gs (flat_compact n)
  exact ⟨_,hf,hs,(fun k => ⟨mem_any hf hs k p,Q_pos (by linarith) hg gs gn
    (flat_smooth n) (flat_compact n) (flat_ne n) k⟩),h⟩

/-- At every finite exponent and any prescribed highest order, one
nondegenerate planar input violates every intermediate chord. -/
theorem every_chord (hp : 1 ≤ p) (hm : 1 < m) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ k, MemLp (D f k) (ENNReal.ofReal p) volume ∧ 0 < Q p f k) ∧
      ∀ j, 0 < j → j < m → Q p f 0 ^ (m-j) * Q p f m ^ j < Q p f j ^ m := by
  by_cases hn : p = 2
  · subst p
    obtain ⟨t,n,l,ht,h⟩ := two_orders hm
    have hf := box_smooth (waves_smooth (band m) (tilt m) t) n l
    have hs := box_compact (waves (band m) (tilt m) t) n l
    have hu := box_ne (band m) (tilt m) ht n l
    refine ⟨_,hf,hs,fun k => ⟨mem_any hf hs k 2,?_⟩,fun j hj hjm => ?_⟩
    · simpa only [Q,nrm,ENNReal.ofReal_ofNat] using all_pos hf hs hu k
    · simpa only [Q,nrm,ENNReal.ofReal_ofNat] using h j (Finset.mem_Ioo.mpr ⟨hj,hjm⟩)
  · obtain ⟨f,hf,hs,hw,h⟩ := others hp hn m
    exact ⟨f,hf,hs,hw,fun j hj hjm => h j (Finset.mem_Ioo.mpr ⟨hj,hjm⟩)⟩

end Tilt
