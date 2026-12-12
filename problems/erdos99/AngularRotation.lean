import Mathlib

namespace Erdos99Local

open Set Equiv

/-- Sorting distinct real angles and rotating their indices gives
one cyclic orbit. Consecutive indices bound a gap, and the wrap
goes directly from the largest to the smallest angle. -/
theorem angle_order_rotation {D : Type*} [Fintype D]
    (angle : D → ℝ) (distinct : Function.Injective angle) :
    ∃ rotation : Perm D,
      (∀ x y, ∃ n : ℕ, rotation^[n] x = y) ∧
      ∀ x, (angle x < angle (rotation x) ∧
        ∀ y, angle y ∉ Ioo (angle x) (angle (rotation x))) ∨
        (∀ y, angle (rotation x) ≤ angle y ∧ angle y ≤ angle x) := by
  classical
  cases hcard : Fintype.card D with
  | zero =>
    have he := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨1, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | succ n =>
    let angles := Finset.univ.image angle
    have hc : angles.card = n + 1 := by
      rw [show angles.card = Fintype.card D from
        (Finset.card_image_of_injective _ distinct).trans Finset.card_univ, hcard]
    let sorted := angles.orderIsoOfFin hc
    let atAngle : D ≃ angles := Equiv.ofBijective
      (fun x => ⟨angle x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => distinct (congrArg Subtype.val h), by
        intro z
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp z.property
        exact ⟨x, Subtype.ext hx⟩⟩
    let index := atAngle.trans sorted.symm.toEquiv
    let rot := (index.trans (finRotate (n + 1))).trans index.symm
    have next (x : D) : index (rot x) = finRotate (n + 1) (index x) :=
      index.apply_symm_apply _
    have angleAt (i : Fin (n + 1)) : angle (index.symm i) = (sorted i).val :=
      congrArg Subtype.val (atAngle.apply_symm_apply (sorted i))
    have monotone : StrictMono (fun i => angle (index.symm i)) := by
      intro i j h
      change angle (index.symm i) < angle (index.symm j)
      rw [angleAt, angleAt]
      exact sorted.strictMono h
    refine ⟨rot, ?_, ?_⟩
    · intro x y
      let k := index y - index x
      refine ⟨k.val, index.injective ?_⟩
      have iterate (m : ℕ) : index (rot^[m] x) = (finRotate (n + 1))^[m] (index x) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', next, ih]
      rw [iterate, ← finCycle_eq_finRotate_iterate (k := k), finCycle_apply]
      change index x + (index y - index x) = index y
      exact (add_comm (index x) (index y - index x)).trans (sub_add_cancel _ _)
    · intro x
      by_cases last : index x = Fin.last n
      · right
        have hzero : index (rot x) = 0 := by
          apply Fin.ext
          rw [next, coe_finRotate, if_pos last]
          rfl
        intro y
        have hlo := monotone.monotone (show index (rot x) ≤ index y by rw [hzero]; exact Fin.zero_le _)
        have hhi := monotone.monotone (show index y ≤ index x by rw [last]; exact Fin.le_last _)
        simpa only [Equiv.symm_apply_apply] using And.intro hlo hhi
      · left
        have hidx : (index (rot x)).val = (index x).val + 1 := by
          rw [next, coe_finRotate_of_ne_last last]
        have hlt : index x < index (rot x) := by
          rw [Fin.lt_def, hidx]
          omega
        refine ⟨by simpa only [Equiv.symm_apply_apply] using monotone hlt, ?_⟩
        intro y hy
        have h₁ : index x < index y := by
          apply monotone.lt_iff_lt.mp
          simpa only [Equiv.symm_apply_apply] using hy.1
        have h₂ : index y < index (rot x) := by
          apply monotone.lt_iff_lt.mp
          simpa only [Equiv.symm_apply_apply] using hy.2
        rw [Fin.lt_def] at h₁ h₂
        omega

/-- The principal arguments of distinct unit directions are distinct.
They may therefore be used as the input to the cyclic angle ordering. -/
theorem unit_directions_arg_injective {D : Type*} (direction : D → ℂ)
    (distinct : Function.Injective direction) (unit : ∀ x, ‖direction x‖ = 1) :
    Function.Injective (fun x => (direction x).arg) := by
  intro x y h
  have hx := Complex.norm_mul_exp_arg_mul_I (direction x)
  have hy := Complex.norm_mul_exp_arg_mul_I (direction y)
  rw [unit x, Complex.ofReal_one, one_mul] at hx
  rw [unit y, Complex.ofReal_one, one_mul] at hy
  exact distinct (hx.symm.trans ((congrArg (fun θ : ℝ => Complex.exp (θ * Complex.I)) h).trans hy))

/-- The sorted rotation produces a lifted angular gap between each
unit direction and its successor. At the wrap, the upper endpoint is
lifted by a full turn. This also handles a vertex with one direction. -/
theorem unit_direction_rotation_gaps {D : Type*} [Fintype D]
    (direction : D → ℂ) (distinct : Function.Injective direction)
    (unit : ∀ x, ‖direction x‖ = 1) :
    ∃ rotation : Perm D,
      (∀ x y, ∃ n : ℕ, rotation^[n] x = y) ∧
      ∀ x, ∃ lo hi : ℝ, lo < hi ∧
        Complex.exp (lo * Complex.I) = direction x ∧
        Complex.exp (hi * Complex.I) = direction (rotation x) ∧
        ∀ θ ∈ Ioo lo hi, ∀ y, Complex.exp (θ * Complex.I) ≠ direction y := by
  let angle := fun x => (direction x).arg
  have represents (x : D) : Complex.exp (angle x * Complex.I) = direction x := by
    simpa [angle, unit x] using Complex.norm_mul_exp_arg_mul_I (direction x)
  obtain ⟨rot, orbit, ordered⟩ :=
    angle_order_rotation angle (unit_directions_arg_injective direction distinct unit)
  have periodic (t : ℝ) :
      Complex.exp ((↑(t + 2 * Real.pi) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) := by
    push_cast
    exact Complex.exp_mul_I_periodic (t : ℂ)
  have lifts {θ : ℝ} {y : D} (h : Complex.exp (θ * Complex.I) = direction y) :
      ∃ k : ℤ, θ = angle y + k * (2 * Real.pi) := by
    rw [← represents y] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.intCast_re, Complex.intCast_im] using him
  have hperiod : 0 ≤ 2 * Real.pi := by positivity
  have outsideLow {θ : ℝ} {y : D} {k : ℤ} (hk : k ≤ -1)
      (he : θ = angle y + k * (2 * Real.pi)) : θ ≤ -Real.pi := by
    have hs := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ -1 by exact_mod_cast hk) hperiod
    have hb := Complex.arg_le_pi (direction y)
    change angle y ≤ Real.pi at hb
    linarith
  have outsideHigh {θ : ℝ} {y : D} {k : ℤ} (hk : 1 ≤ k)
      (he : θ = angle y + k * (2 * Real.pi)) : Real.pi < θ := by
    have hs := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ k by exact_mod_cast hk) hperiod
    have hb := Complex.neg_pi_lt_arg (direction y)
    change -Real.pi < angle y at hb
    linarith
  refine ⟨rot, orbit, fun x => ?_⟩
  have hlo : -Real.pi < angle x := Complex.neg_pi_lt_arg (direction x)
  have hhi : angle (rot x) ≤ Real.pi := Complex.arg_le_pi (direction (rot x))
  rcases ordered x with ⟨h, empty⟩ | wrap
  · refine ⟨angle x, angle (rot x), h, represents x, represents (rot x), ?_⟩
    intro θ hθ y hhit
    obtain ⟨k, hk⟩ := lifts hhit
    have kz : k = 0 := by
      by_contra hn
      have cases : k ≤ -1 ∨ 1 ≤ k := by omega
      exact cases.elim (fun h => (hlo.trans hθ.1).not_ge (outsideLow h hk))
        (fun h => ((hθ.2).trans_le hhi).not_ge (outsideHigh h hk).le)
    subst k
    simp at hk
    exact empty y (hk ▸ hθ)
  · refine ⟨angle x, angle (rot x) + 2 * Real.pi, ?_, represents x,
      (periodic _).trans (represents (rot x)), ?_⟩
    · have hlast : angle x ≤ Real.pi := Complex.arg_le_pi (direction x)
      have hfirst : -Real.pi < angle (rot x) := Complex.neg_pi_lt_arg (direction (rot x))
      linarith
    · intro θ hθ y hhit
      obtain ⟨k, hk⟩ := lifts hhit
      have hupper := hθ.2
      have hlower := hθ.1
      have bounds := wrap y
      have cases : k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
      rcases cases with h | rfl | rfl | h
      · exact (hlo.trans hlower).not_ge (outsideLow h hk)
      · push_cast at hk
        linarith [bounds.2]
      · push_cast at hk
        linarith [bounds.1]
      · have hb : -Real.pi < angle y := Complex.neg_pi_lt_arg (direction y)
        have hs := mul_le_mul_of_nonneg_right
          (show (2 : ℝ) ≤ k by exact_mod_cast h) hperiod
        linarith

/-- The angular rotations and their gap certificates for all
vertices of a finite unit-contact drawing. -/
theorem contact_graph_angular_rotations {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1) :
    ∃ rotation : ∀ v, Perm (G.neighborSet v),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      ∀ v (x : G.neighborSet v), ∃ lo hi : ℝ, lo < hi ∧
        Complex.exp (lo * Complex.I) = point x.val - point v ∧
        Complex.exp (hi * Complex.I) = point (rotation v x).val - point v ∧
        ∀ θ ∈ Ioo lo hi, ∀ y : G.neighborSet v,
          Complex.exp (θ * Complex.I) ≠ point y.val - point v := by
  classical
  have localOrder (v : V) :=
    unit_direction_rotation_gaps (fun x : G.neighborSet v => point x.val - point v)
      (fun x y h => Subtype.ext (injective (sub_left_inj.mp h)))
      (fun x => by rw [← dist_eq_norm, dist_comm]; exact unit x.property)
  choose rotation orbit gaps using localOrder
  exact ⟨rotation, orbit, gaps⟩

#print axioms contact_graph_angular_rotations
#print axioms unit_direction_rotation_gaps
#print axioms angle_order_rotation
#print axioms unit_directions_arg_injective

end Erdos99Local
