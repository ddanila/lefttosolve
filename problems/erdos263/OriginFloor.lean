import OriginBranches

/-! The sign of the error resolves even the zero third differences. -/
namespace OriginFloor263
open Filter Topology ReducedSeries263 Seed263 Orbit263 OriginSignal263

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

noncomputable def tailError (b X : ℕ → ℕ) (i : ℕ) := (X (i+1):ℝ)/b i

include o hb lim

theorem shrink : ∀ᶠ i in atTop, 8*tailError b X (i+1) ≤ tailError b X i := by
  obtain ⟨n,p⟩ := OriginPath263.seed o hb lim
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 3] with i l k
  have a := (Radical263.data p l (by omega : 2 ≤ i)).band
  have c := (Radical263.data p (show n ≤ i+1 by omega) (by omega)).band
  rw [square] at c
  have t : 64 ≤ A i := by
    unfold A
    exact_mod_cast (show 64 ≤ (2:ℕ)^2^i from le_trans (by decide : 64 ≤ (2:ℕ)^2^3)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) k)))
  have g : 16*(b i:ℝ) ≤ b (i+1) := by nlinarith
  have y : (X (i+2):ℝ) ≤ 2*X (i+1) := by
    exact_mod_cast (((p (i+1)).1.2 i l (by omega)).2.2.2.2.1.le)
  have x := hb i
  have z := hb (i+1)
  unfold tailError
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α := ℝ) (b i)),
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) (X (i+1)))]

theorem vanish : Tendsto (tailError b X) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/8 < 1 by norm_num)
  filter_upwards [shrink o hb lim] with i h
  rw [Real.norm_of_nonneg (by unfold tailError; positivity),
    Real.norm_of_nonneg (by unfold tailError; positivity)]
  linarith

omit hb lim in
theorem origin (i : ℕ) :
    (b i:ℤ)*X i-X (i+1) =
      ((b 0:ℤ)*X 0-X 1)*((∏ j ∈ Finset.range i, b j:ℕ):ℤ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e := congrArg (Nat.cast : ℕ → ℤ) (o.edge i)
    push_cast at e
    rw [Finset.prod_range_succ,Nat.cast_mul,← mul_assoc,← ih]
    linarith

theorem exactOrigin : (b 0:ℤ)*X 0-X 1 = q := by
  let a := (b 0:ℤ)*X 0-X 1
  have qp := o.qp
  obtain ⟨i,u,v⟩ := ((o.zero.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/(2*(q:ℝ)) by positivity))).and
    ((vanish o hb lim).eventually (gt_mem_nhds
    (show (0:ℝ) < 1/(2*(q:ℝ)) by positivity)))).exists
  have h : (X i:ℝ) = (a:ℝ)*scaledPrefix b i + tailError b X i := by
    have e := congrArg (Int.cast : ℤ → ℝ) (origin o i)
    push_cast at e
    have := hb i
    unfold a scaledPrefix tailError
    push_cast
    field_simp
    linarith
  have x : (1:ℝ) ≤ X i := by exact_mod_cast (show 1 ≤ X i from OriginPath263.pos o hb i)
  have g : (1:ℝ) ≤ q := by
    have s : 0 < q := by exact_mod_cast qp
    exact_mod_cast (show 1 ≤ q from s)
  have z : 1/(2*(q:ℝ)) ≤ scaledPrefix b i := by
    have y : R i < 1/2 := u.trans_le (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    rw [div_le_iff₀ (by positivity)]
    linarith [o.approx i]
  have r := o.rp i
  have t : 0 ≤ tailError b X i := by unfold tailError; positivity
  have w : 0 < scaledPrefix b i := lt_of_lt_of_le (by positivity) z
  change a = q
  rcases lt_trichotomy a (q:ℤ) with d|d|d
  · have l : (a:ℝ)+1 ≤ q := by exact_mod_cast (show a+1 ≤ (q:ℤ) by omega)
    linarith [mul_le_mul_of_nonneg_right l w.le,o.approx i]
  · exact d
  · have l : (q:ℝ)+1 ≤ a := by exact_mod_cast (show (q:ℤ)+1 ≤ a by omega)
    linarith [mul_le_mul_of_nonneg_right l w.le,o.approx i]

theorem remainder (i : ℕ) : R i = tailError b X i := by
  have h := origin o i
  rw [exactOrigin o hb lim] at h
  have e := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at e
  have a := o.approx i
  unfold scaledPrefix at a
  have := hb i
  field_simp at a
  push_cast at a
  unfold tailError
  rw [eq_div_iff (by positivity)]
  linarith

theorem floor : ∀ᶠ i in atTop,
    (change X i:ℝ) < q*signal b i ∧ q*signal b i < (change X i:ℝ)+1 ∧
    ⌊(q:ℝ)*signal b i⌋ = change X i ∧ (H b i < 0 ↔ change X i < 0) := by
  have small : ∀ᶠ i in atTop, 8*R (i+1) ≤ R i := by
    filter_upwards [shrink o hb lim] with i l
    rw [remainder o hb lim,remainder o hb lim]
    exact l
  filter_upwards [small,(tendsto_add_atTop_nat 1).eventually small,
    (tendsto_add_atTop_nat 2).eventually small,recover o hb] with i l h k r
  have left : (change X i:ℝ) < q*signal b i := by
    rw [identity hb]
    unfold change Plateau263.E Plateau263.D second
    simp only [Int.cast_sub,Int.cast_natCast,o.approx]
    change 8*R (i+2) ≤ R (i+1) at h
    change 8*R (i+3) ≤ R (i+2) at k
    linarith [o.rp (i+2)]
  have right : (q:ℝ)*signal b i < (change X i:ℝ)+1 := by
    have t := (r _).mpr rfl
    rw [abs_lt] at t
    linarith
  refine ⟨left,right,Int.floor_eq_iff.mpr ⟨left.le,right⟩,?_⟩
  have z : 0 < scaledPrefix b i := div_pos
    (by exact_mod_cast Finset.prod_pos fun i _ => hb i) (by exact_mod_cast hb i)
  have a := mul_pos o.qp z
  unfold signal at left right
  rw [← mul_assoc] at left right
  constructor
  · intro l
    have w := left.trans (mul_neg_of_pos_of_neg a l)
    exact_mod_cast w
  · intro l
    have u : (change X i:ℝ) ≤ -1 := by exact_mod_cast (show change X i ≤ -1 by omega)
    by_contra! no
    linarith [mul_nonneg a.le no]

#print axioms shrink
#print axioms vanish
#print axioms origin
#print axioms exactOrigin
#print axioms remainder
#print axioms floor
end OriginFloor263
