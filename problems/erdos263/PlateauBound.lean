import Plateau

/-! Convex ratios bound the second difference using the largest recent jump. -/
namespace PlateauBound263
open Filter Topology Seed263 ReducedSeries263 Curvature263 Plateau263 DefectLimit263

lemma sumDrop {X : ℕ → ℕ} {j i : ℕ} (ji : j ≤ i)
    (dec : ∀ t ≥ j, delta X t < delta X (t+1)) :
    ((i-j:ℕ):ℝ)*(-delta X i) ≤ rise X j-rise X i := by
  have aux (k : ℕ) (jk : j ≤ k) (ki : k ≤ i) :
      ((k-j:ℕ):ℝ)*(-delta X i) ≤ rise X j-rise X k := by
    induction k,jk using Nat.le_induction with
    | base => simp
    | succ k jk ih =>
      have q : delta X k ≤ delta X i := by
        have le : k ≤ i := by omega
        clear ki ih
        induction i,le using Nat.le_induction with
        | base => exact le_rfl
        | succ t kt ht => exact (ht (by omega)).trans (dec t (by omega)).le
      rw [Nat.succ_sub jk,Nat.cast_succ]
      have r : delta X k = rise X (k+1)-rise X k := rfl
      linarith [ih (by omega)]
  exact aux i ji le_rfl

lemma curvature {X : ℕ → ℕ} {j i : ℕ} (ji : j ≤ i)
    (dec : ∀ t ≥ j, delta X t < delta X (t+1))
    (p : 0 < X i) (q : 0 < X j) (r : X i < X (i+1)) :
    ((i-j:ℕ):ℤ)*(D X i^2-E X i*X i)*X j ≤ D X j*X i*X (i+1) := by
  have a : 1 < rise X i := by
    unfold rise
    rw [lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast r
  have u := (sumDrop ji dec).trans (sub_le_sub_left a.le _)
  have y : 0 < X (i+1) := by omega
  unfold delta rise at u
  field_simp at u
  unfold E D
  suffices (((i-j:ℕ):ℝ)*(((X (i+1):ℝ)-X i)^2-
      ((X (i+2):ℝ)-X (i+1)-(X (i+1)- (X i:ℝ)))*X i)*X j ≤
      ((X (j+1):ℝ)-X j)*X i*X (i+1)) by exact_mod_cast this
  linarith

lemma estimate {x y a k M d t e : ℤ} (px : 0 < x) (pa : 0 < a) (pk : 0 < k)
    (xy : x ≤ y) (y2 : y ≤ 2*x) (xa : x ≤ 4*a) (xk : x ≤ 2*k*M)
    (md : d ≤ M) (mt : t ≤ M) (pd : 0 ≤ d)
    (h : k*(d^2-e*x)*a ≤ t*x*y) (z : e*x ≤ d^2) :
    x*|e| ≤ 16*M^2 := by
  have mx := pd.trans md
  have v : d^2-e*x ≤ 16*M^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos pk pa)
    calc
      _ = k*(d^2-e*x)*a := by ring
      _ ≤ t*x*y := h
      _ ≤ M*(2*k*M)*(8*a) := by
        have ty : y ≤ 8*a := by omega
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul mt (mul_le_mul xk ty (by omega) (by positivity))
          (mul_nonneg px.le (by omega)) mx
      _ = _ := by ring
  rcases le_total 0 e with l|l
  · rw [abs_of_nonneg l]; nlinarith
  · rw [abs_of_nonpos l]; nlinarith

lemma small {x M d e : ℤ} (pd : 0 ≤ d) (md : d ≤ M) (dx : d ≤ x)
    (size : 82*M^3 ≤ x^2) (bd : x*|e| ≤ 16*M^2) :
    4*d^3+6*x*|e| *d+4*|e| *d^2 ≤ 2*x^2 := by
  have a := mul_le_mul bd md pd (by positivity)
  have b := mul_le_mul_of_nonneg_right dx (show 0 ≤ |e| *d by positivity)
  have c := pow_le_pow_left₀ pd md 3
  linarith

def Good (X : ℕ → ℕ) (i : ℕ) := 0 < X i ∧ X i < X (i+1) ∧ X (i+1) ≤ 2*X i ∧
  X i*X (i+2) < X (i+1)^2 ∧ delta X i < delta X (i+1) ∧ 0 < F X i ∧
  X i < (X (i+1)-X i)^2

lemma good {b X : ℕ → ℕ} {n : ℕ} (p : path b X n)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (pos : ∀ᶠ i in atTop, 0 < F X i) : ∀ᶠ i in atTop, Good X i := by
  filter_upwards [CurveGrowth263.barrier p hb lim pos,pos,SignRigidity263.support p,
    (tendsto_add_atTop_nat 1).eventually (SignRigidity263.support p),eventually_ge_atTop n]
    with i h f u v l
  have a := (u.2.2.2.mpr f)
  unfold charge at a
  have r : 0 < rise X (i+1) := v.1
  have t := ((p i).2.2.2 i l (by omega)).2.2
  exact ⟨((p (i+1)).1.2 i l (by omega)).1,h.1,by omega,h.2.1,
    sub_pos.mp (pos_of_mul_pos_right ((sq_nonneg _).trans_lt (sub_pos.mp a))
      (show 0 ≤ 2*rise X (i+1) by positivity)),f,h.2.2⟩

variable {X : ℕ → ℕ} {m i : ℕ}

theorem window (g : ∀ j ≥ m, Good X j) (mi : m ≤ i) (big : 2*X m ≤ X i) :
    ∃ t, m ≤ t ∧ t ≤ i ∧ D X i ≤ D X t ∧
      (X i:ℤ)*|E X i| ≤ 16*D X t^2 := by
  let P := fun j => m ≤ j ∧ 2*X j ≤ X i
  let j := Nat.findGreatest P i
  have a : P j := Nat.findGreatest_spec mi (show P m from ⟨le_rfl,big⟩)
  have l : j ≤ i := Nat.findGreatest_le i
  obtain ⟨x,inc,band,conc,_⟩ := g i mi
  have jm := a.1
  have b := a.2
  have ji : j < i := by
    by_contra! no
    rw [show j = i by omega] at b
    omega
  have high : X i ≤ 4*X j := by
    have z : ¬ P (j+1) := Nat.findGreatest_is_greatest (by omega : j < j+1) ji
    have w := (g j jm).2.2.1
    unfold P at z
    omega
  obtain ⟨t,tb,best⟩ := Finset.exists_max_image (Finset.Icc j i) (D X)
    ⟨i,Finset.mem_Icc.mpr ⟨l,le_rfl⟩⟩
  have ct := Finset.mem_Icc.mp tb
  have md := best i (Finset.mem_Icc.mpr ⟨l,le_rfl⟩)
  have travel (k : ℕ) (jk : j ≤ k) (ki : k ≤ i) :
      (X k:ℤ)-X j ≤ ((k-j:ℕ):ℤ)*D X t := by
    induction k,jk using Nat.le_induction with
    | base => simp
    | succ k jk ih =>
      have q := best k (Finset.mem_Icc.mpr ⟨jk,by omega⟩)
      unfold D at q ⊢
      rw [Nat.succ_sub jk,Nat.cast_succ]
      unfold D at ih
      linarith [ih (by omega)]
  have w := travel i l le_rfl
  have c := curvature l (fun k jk => (g k (by omega)).2.2.2.2.1) x (g j jm).1 inc
  refine ⟨t,jm.trans ct.1,ct.2,md,estimate (by omega) (by exact_mod_cast (g j jm).1)
    (by omega) (by omega) (by omega) (by omega) (by rw [mul_assoc]; omega) md
    (best j (Finset.mem_Icc.mpr ⟨le_rfl,l⟩)) (by unfold D; omega) c ?_⟩
  have v : (X i:ℤ)*X (i+2) < (X (i+1):ℤ)^2 := by exact_mod_cast conc
  unfold E D
  linarith

theorem rounded (g : ∀ j ≥ m, Good X j) (mi : m ≤ i) (big : 2*X m ≤ X i)
    (cap : ∀ t ≥ m, t ≤ i → 82*D X t^3 ≤ (X i:ℤ)^2) :
    E X i ≤ E X (i+1) := by
  obtain ⟨t,tm,ti,md,bd⟩ := window g mi big
  obtain ⟨xp,inc,band,_,_,f,_⟩ := g i mi
  have s := small (by unfold D; omega) md (by unfold D; omega) (cap t tm ti) bd
  apply sub_nonneg.mp
  apply CurveCost263.rounding (by exact_mod_cast xp) (by unfold D; omega) s
  unfold E D
  unfold F at f
  convert f using 1
  ring

lemma grows (g : ∀ j ≥ m, Good X j) (mi : m ≤ i) :
    X m + (i-m) ≤ X i := by
  induction i,mi using Nat.le_induction with
  | base => simp
  | succ i mi ih => have := (g i mi).2.1; omega

theorem stable (h : ∀ᶠ i in atTop, Good X i)
    (cap : ∀ᶠ i in atTop, 82*D X i^3 ≤ (X i:ℤ)^2) :
    ∀ᶠ i in atTop, E X i ≤ E X (i+1) ∧ J X (i+1) ≤ J X i := by
  obtain ⟨m,l⟩ := eventually_atTop.1 (h.and cap)
  have g : ∀ j ≥ m, Good X j := fun j u => (l j u).1
  filter_upwards [eventually_ge_atTop (m+X m)] with i hi
  have v := grows g (show m ≤ i by omega)
  have r : E X i ≤ E X (i+1) := by
    refine rounded g (by omega) (by omega) fun t tm ti => (l t tm).2.trans ?_
    have q := grows (m := t) (fun j tj => g j (by omega)) ti
    exact pow_le_pow_left₀ (by positivity) (by omega) _
  exact ⟨r,decrease X i r⟩

#print axioms sumDrop
#print axioms curvature
#print axioms estimate
#print axioms small
#print axioms good
#print axioms window
#print axioms rounded
#print axioms grows
#print axioms stable
end PlateauBound263
