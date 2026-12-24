import OriginPath

/-! Oscillating signs force superquadratic growth under vanishing negative costs.
On the positive branch the remaining negative excursions telescope. -/
namespace OriginBranches263
open Filter Topology ReducedSeries263 Seed263 Orbit263 Plateau263 OriginSignal263
open OriginGrowth263 Curvature263 CurveInput263 InputSign263

lemma leading {x d e : ℤ} (xp : 0 < x) (ep : 0 < e) (dp : 0 < d) (lt : d < x)
    (low : 2*e*x ≤ d^2) : 0 < WeightedSign263.rest x d e := by
  have a := mul_le_mul_of_nonneg_right low (show 0 ≤ 3*x*d by positivity)
  have c := mul_le_mul_of_nonneg_right low (show 0 ≤ 4*x*e by positivity)
  have u := mul_lt_mul_of_pos_right lt (show 0 < d^3 by positivity)
  unfold WeightedSign263.rest
  linarith only [a,c,u,show 0 ≤ x^2*e^2 by positivity]

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q n : ℕ} (o : Data b q X G R)
include o

theorem eventualSign (p : path b X n) {m : ℕ} (fixed : ∀ i ≥ m, E X i = E X m) :
    ∀ᶠ i in atTop, 0 < test b i := by
  have ep := OriginGrowth263.positive o fixed
  obtain ⟨j,l,w⟩ := o.jump (J X m).natAbs m
  have d : (J X m).natAbs < D X j := by unfold D; omega
  have inc (i : ℕ) (ji : j ≤ i) : D X j ≤ D X i := by
    induction i,ji using Nat.le_induction with
    | base => exact le_rfl
    | succ i ji ih =>
      have t := fixed i (by omega)
      change D X (i+1)-D X i = E X m at t
      omega
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop n,eventually_ge_atTop 6] with i ij u late
  apply (recover p u late).1.mpr
  have a := inc i ij
  have dp : 0 < D X i := by omega
  have z := (run (m := m) (L := i-m+1) (fun k _ => fixed (m+k) (by omega))
    (i-m) (by omega)).1
  rw [Nat.add_sub_of_le (by omega : m ≤ i)] at z
  have v := fixed i (by omega)
  have h : 0 < E X i := v.symm ▸ ep
  have k : 2*E X i*X i ≤ D X i^2 := by
    have y : -(D X i) ≤ J X i := by omega
    unfold J at y
    nlinarith
  have x := ((p (i+1)).1.2 i u (by omega)).1
  have t := ((p i).2.2.2 i u (by omega)).2.2
  rw [WeightedSign263.expand,fixed (i+1) (by omega),v,sub_self,mul_zero,zero_add]
  rw [← v]
  exact leading (by exact_mod_cast x) h dp (by unfold D; omega) k

omit o in
theorem oscillating (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (lim : Tendsto (fun n => A n / c n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / c n))
    (flat : Tendsto (loss c) atTop (𝓝 0))
    (osc : ∃ᶠ i in atTop, test c i < 0) : Tendsto (size c) atTop atTop := by
  obtain ⟨q,Y,g,r,h⟩ := data c hc lim rat
  obtain ⟨m,p⟩ := OriginPath263.seed h hc lim
  have mon := stable h hc flat
  apply escape h
  apply fast h mon
  rintro ⟨B,bd⟩
  obtain ⟨k,w⟩ := PlateauTail263.freeze (mon.and bd)
  exact osc ((eventualSign h p w).mono fun _ l => not_lt.mpr l.le)

omit o in
lemma chargeBound (b : ℕ → ℕ) (i : ℕ) (s : 0 < test b i)
    (a : 1 < quotient b (i+1)) (l : quotient b (i+1) < quotient b i)
    (t : quotient b i ≤ 2) :
    max 0 (-H b i) ≤ 6*((quotient b i-1)^2-(quotient b (i+1)-1)^2) := by
  have p := correction b i
  dsimp only at p
  have u : 0 < quotient b i := by linarith
  have h : 0 ≤ quotient b i-1 := by linarith
  have d := sub_nonneg.mpr l.le
  have v := mul_le_mul_of_nonneg_right t (mul_nonneg h d)
  have k := mul_nonneg (sub_nonneg.mpr a.le) d
  apply max_le
  · nlinarith
  · linarith only [p,v,k,mul_pos u s,pow_nonneg h 3,
      mul_nonneg u.le (sq_nonneg (quotient b (i+1)-quotient b i))]

omit o in
theorem budget (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (lim : Tendsto (fun n => A n / c n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / c n))
    (pos : ∀ᶠ i in atTop, 0 < test c i) :
    ∀ᶠ m in atTop, ∀ k : ℕ, (∑ j ∈ Finset.range k, max 0 (-H c (m+j))) ≤
      6*((quotient c m-1)^2-(quotient c (m+k)-1)^2) := by
  obtain ⟨q,Y,g,r,h⟩ := data c hc lim rat
  obtain ⟨n,p⟩ := OriginPath263.seed h hc lim
  have fp : ∀ᶠ i in atTop, 0 < F Y i := by
    filter_upwards [pos,eventually_ge_atTop n,eventually_ge_atTop 6] with i a l v
    exact (recover p l v).1.mp a
  have e := CurveInput263.error p hc lim fp
  have reg := SignRigidity263.regular p hc lim fp
  have ok : ∀ᶠ i in atTop, max 0 (-H c i) ≤
      6*((quotient c i-1)^2-(quotient c (i+1)-1)^2) := by
    filter_upwards [e,(tendsto_add_atTop_nat 1).eventually e,reg,
      (tendsto_add_atTop_nat 1).eventually reg,pos,eventually_ge_atTop n,eventually_ge_atTop 2]
      with i a z u v t l k
    have bp : 0 < (c i:ℝ) := by exact_mod_cast hc _
    have cp : 0 < (c (i+1):ℝ) := by exact_mod_cast hc _
    have small : 8/(c (i+1):ℝ) < 1/(2*(c i:ℝ)) :=
      (div_lt_div_iff₀ cp (by positivity)).mpr (by linarith [a.2.2])
    apply chargeBound c i t _ _ (estimate p l k le_rfl).2.2.2.1
    · linarith [z.1,v.1,show 0 < 1/(2*(c (i+1):ℝ)) by positivity]
    · linarith [a.1,z.2.1,u.2]
  obtain ⟨n0,w⟩ := eventually_atTop.1 ok
  filter_upwards [eventually_ge_atTop n0] with m mn
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc]
    linarith [w (m+k) (by omega)]

#print axioms leading
#print axioms eventualSign
#print axioms oscillating
#print axioms chargeBound
#print axioms budget
end OriginBranches263
