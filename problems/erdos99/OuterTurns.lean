import DirectionPotential

namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace ComplexConjugate

noncomputable def turn (s : ℝ) (u v : ℂ) : ℝ := s * ⟪v, Complex.I * u⟫_ℝ

theorem turn_coords (s : ℝ) (u v : ℂ) :
    turn s u v = s * (u.re * v.im - u.im * v.re) := by
  rw [turn, real_inner_comm]
  change s * (v * conj (Complex.I * u)).re = _
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem turn_skew (s : ℝ) (u v : ℂ) : turn s u v = -turn s v u := by
  simp only [turn_coords]; ring

@[simp] theorem turn_self (s : ℝ) (u : ℂ) : turn s u u = 0 := by
  rw [turn_coords]; ring

@[simp] theorem turn_neg (s : ℝ) (u v : ℂ) : turn s (-u) v = -turn s u v := by
  simp only [turn, mul_neg, inner_neg_right]

@[simp] theorem turn_neg_right (s : ℝ) (u v : ℂ) : turn s u (-v) = -turn s u v := by
  simp only [turn, inner_neg_left, mul_neg]

theorem turn_sub (s : ℝ) (u v w : ℂ) : turn s u (v - w) = turn s u v - turn s u w := by
  simp only [turn, inner_sub_left, mul_sub]

theorem turn_relation (s : ℝ) (u v w x : ℂ) :
    turn s v w * turn s u x =
      turn s u w * turn s v x - turn s u v * turn s w x := by
  simp only [turn_coords]; ring

theorem turn_zero_unit {s : ℝ} (hs : s ≠ 0) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (zero : turn s u v = 0) : v = u ∨ v = -u := by
  have inv := Complex.inv_eq_conj hu
  have im : (v / u).im = 0 := by
    rw [div_eq_mul_inv, inv]
    rw [turn_coords] at zero
    have z := (mul_eq_zero.mp zero).resolve_left hs
    simp [Complex.mul_im]
    linarith
  have norm : ‖v / u‖ = 1 := by rw [norm_div, hu, hv, div_one]
  have real : ((v / u).re : ℂ) = v / u := Complex.ext rfl im.symm
  rw [← real, Complex.norm_real, Real.norm_eq_abs] at norm
  have ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp norm with h | h
  · left
    rw [h, Complex.ofReal_one] at real
    exact (div_eq_one_iff_eq ne).mp real.symm
  · right
    rw [h, Complex.ofReal_neg, Complex.ofReal_one] at real
    simpa using (div_eq_iff ne).mp real.symm

/-- Two consecutive supporting edges bracket all vectors from their
common vertex. A sign reversal in transverse projection would make
this vertex a strict extremum, except at the vertex itself. -/
theorem turn_no_flip {s : ℝ} {u v w : ℂ} (corner : 0 < turn s v w)
    (other : ∀ t : ℝ, t = 1 ∨ t = -1 → ∃ x : ℂ,
      0 ≤ turn s v x ∧ 0 ≤ turn s w x ∧
      (0 < turn s v x ∨ 0 < turn s w x) ∧ 0 ≤ t * turn s u x) :
    ¬ (0 < turn s u v ∧ turn s u w < 0) ∧
    ¬ (turn s u v < 0 ∧ 0 < turn s u w) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨x,hv,hw,h,hu⟩ := other 1 (.inl rfl)
    rw [one_mul] at hu
    have bad := mul_nonneg corner.le hu
    rw [turn_relation] at bad
    rcases h with h | h
    · linarith [mul_neg_of_neg_of_pos b h, mul_nonneg a.le hw]
    · linarith [mul_nonpos_of_nonpos_of_nonneg b.le hv, mul_pos a h]
  · rintro ⟨a,b⟩
    obtain ⟨x,hv,hw,h,hu⟩ := other (-1) (.inr rfl)
    rw [neg_one_mul, neg_nonneg] at hu
    have bad := mul_nonpos_of_nonneg_of_nonpos corner.le hu
    rw [turn_relation] at bad
    rcases h with h | h
    · linarith [mul_pos b h, mul_nonpos_of_nonpos_of_nonneg a.le hw]
    · linarith [mul_nonneg b.le hv, mul_neg_of_neg_of_pos a h]

#print axioms turn_zero_unit
#print axioms turn_no_flip

variable {V : Type*} {G : SimpleGraph V}

/-- Choose the sign of the first supporting line. At each corner the
previous vertex is strictly on that same side of the next edge. -/
theorem orient_exterior [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → f.SameCycle d e)
    (noBack : ∀ d, outer d → (f d).snd ≠ d.fst)
    (support : ∀ d, outer d →
      let N := Complex.I * dartVector p d
      ((∀ v, 0 ≤ ⟪p v - p d.fst, N⟫_ℝ) ∨ (∀ v, ⟪p v - p d.fst, N⟫_ℝ ≤ 0)) ∧
      (∀ w, ⟪p w - p d.fst, N⟫_ℝ = 0 → w = d.fst ∨ w = d.snd))
    (base : G.Dart) (hb : outer base) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ d, outer d →
      (∀ v, 0 ≤ turn s (dartVector p d) (p v - p d.fst)) ∧
      (∀ v, turn s (dartVector p d) (p v - p d.fst) = 0 → v = d.fst ∨ v = d.snd) ∧
      0 < turn s (dartVector p d) (dartVector p (f d)) := by
  let side (s : ℝ) (d : G.Dart) := ∀ v, 0 ≤ turn s (dartVector p d) (p v - p d.fst)
  have init : ∃ s : ℝ, s ≠ 0 ∧ side s base := by
    rcases (support base hb).1 with pos | neg
    · exact ⟨1, one_ne_zero, fun v => by simpa only [turn, one_mul] using pos v⟩
    · exact ⟨-1, by norm_num, fun v => by simpa only [turn, neg_one_mul, neg_nonneg] using neg v⟩
  obtain ⟨s,hs,start⟩ := init
  have strict (d : G.Dart) (hd : outer d) (v : V)
      (z : turn s (dartVector p d) (p v - p d.fst) = 0) : v = d.fst ∨ v = d.snd :=
    (support d hd).2 v ((mul_eq_zero.mp z).resolve_left hs)
  have corner (d : G.Dart) (hd : outer d) (h : side s d) :
      0 < turn s (dartVector p d) (dartVector p (f d)) := by
    have eq : turn s (dartVector p d) (dartVector p (f d)) =
        turn s (dartVector p d) (p (f d).snd - p d.fst) := by
      rw [show dartVector p (f d) = p (f d).snd - p d.fst - dartVector p d by
        unfold dartVector; rw [link]; abel, turn_sub, turn_self, sub_zero]
    rw [eq]
    refine lt_of_le_of_ne (h _) (fun z => ?_)
    exact (strict d hd _ z.symm).elim (noBack d hd) (by rw [← link d]; exact (f d).adj.ne.symm)
  have advance (d : G.Dart) (hd : outer d) (h : side s d) : side s (f d) := by
    have test : 0 < turn s (dartVector p (f d)) (p d.fst - p (f d).fst) := by
      rw [link, ← neg_sub, turn_neg_right, turn_skew, neg_neg]
      exact corner d hd h
    unfold turn at test
    rcases (support (f d) ((step d).mpr hd)).1 with pos | neg
    · have hpos : 0 < s := pos_of_mul_pos_left test (pos d.fst)
      exact fun v => mul_nonneg hpos.le (pos v)
    · have hneg : s ≤ 0 := le_of_not_gt fun hpos =>
        (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpos.le (neg d.fst))) test
      exact fun v => mul_nonneg_of_nonpos_of_nonpos hneg (neg v)
  refine ⟨s,hs,?_⟩
  intro d hd
  obtain ⟨n, hn⟩ := (cycle base d hb hd).exists_nat_pow_eq
  have all (i : ℕ) : outer (f^[i] base) ∧ side s (f^[i] base) := by
    induction i with
    | zero => exact ⟨hb,start⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(step _).mpr ih.1, advance _ ih.1 ih.2⟩
  have h : side s d := by rw [← hn, Equiv.Perm.coe_pow]; exact (all n).2
  exact ⟨h,strict d hd,corner d hd h⟩

#print axioms orient_exterior
end Erdos99Local
