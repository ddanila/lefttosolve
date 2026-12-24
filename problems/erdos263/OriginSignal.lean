import PlateauResult

/-! A single rational denominator quantizes all four-input signals. -/
namespace OriginSignal263
open Filter Topology Orbit263 Plateau263 ReducedSeries263 CurveInput263

noncomputable def H (b : ℕ → ℕ) (i : ℕ) :=
  quotient b i * quotient b (i+1) * quotient b (i+2) -
  3*quotient b i*quotient b (i+1) + 3*quotient b i - 1

noncomputable def signal (b : ℕ → ℕ) (i : ℕ) := scaledPrefix b i * H b i
noncomputable def loss (b : ℕ → ℕ) (i : ℕ) :=
  max 0 (-signal b i) / repetition b i

def change (X : ℕ → ℕ) (i : ℕ) := E X (i+1) - E X i

theorem correction (b : ℕ → ℕ) (i : ℕ) :
    let a := quotient b i
    let d := quotient b (i+1) - a
    2*H b i = a*InputSign263.test b i + 2*(a-1)^3 + 6*a*(a-1)*d + 5*a*d^2 := by
  unfold H InputSign263.test InputSign263.form
  dsimp
  ring

theorem step {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) (i : ℕ) :
    scaledPrefix b (i+1) = scaledPrefix b i * quotient b i := by
  have v := hb i
  have w := hb (i+1)
  unfold scaledPrefix quotient
  rw [Finset.prod_range_succ,Nat.cast_mul]
  field_simp

theorem identity {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) (i : ℕ) :
    signal b i = second (scaledPrefix b) (i+1) - second (scaledPrefix b) i := by
  unfold signal H second
  rw [step hb (i+2),step hb (i+1),step hb i]
  ring

theorem weightPos {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) (i : ℕ) :
    0 < repetition b i := by
  have l : 0 < (Finset.range i).lcm b :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  exact div_pos (by exact_mod_cast Finset.prod_pos fun i _ => hb i) (by exact_mod_cast l)

structure Data (b : ℕ → ℕ) (q : ℕ) (X G : ℕ → ℕ) (R : ℕ → ℝ) : Prop where
  qp : 0 < (q:ℝ)
  approx : ∀ n, (X n:ℝ) = q * scaledPrefix b n + R n
  zero : Tendsto R atTop (𝓝 0)
  rp : ∀ i, 0 < R i
  gp : ∀ n, 0 < G n
  rep : ∀ n, repetition b n ≤ G n
  dv : ∀ n i, n ≤ i → G n ∣ X i
  jump : ∀ K N : ℕ, ∃ n ≥ N, X n + K < X (n+1)
  edge : ∀ n, b n^2*X n + X (n+2) = (b n + b (n+1))*X (n+1)

theorem data (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ q X G R, Data b q X G R := by
  obtain ⟨q,X,G,R,a,c,d,r,f,g,h,j,k⟩ := representation b hb lim rat
  exact ⟨q,X,G,R,a,c,d,r,f,g,h,j,k⟩

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
include o

theorem error (hb : ∀ i, 0 < b i) :
    Tendsto (fun i => (change X i:ℝ) - q*signal b i) atTop (𝓝 0) := by
  have t := o.zero
  have u := (((t.comp (tendsto_add_atTop_nat 3)).sub
    ((t.comp (tendsto_add_atTop_nat 2)).const_mul 3)).add
    ((t.comp (tendsto_add_atTop_nat 1)).const_mul 3)).sub t
  norm_num at u
  apply u.congr'
  filter_upwards with i
  rw [identity hb]
  unfold change E D second
  simp only [Int.cast_sub,Int.cast_natCast,o.approx]
  ring

theorem recover (hb : ∀ i, 0 < b i) :
    ∀ᶠ i in atTop, ∀ z : ℤ, |(z:ℝ)-q*signal b i| < 1/2 ↔ z = change X i := by
  filter_upwards [(error o hb).eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))]
    with i h
  rw [Real.dist_eq,sub_zero] at h
  intro z
  constructor
  · intro l
    rw [abs_lt] at h l
    have a : (z:ℝ) < (change X i:ℝ)+1 := by linarith
    have c : (change X i:ℝ) < (z:ℝ)+1 := by linarith
    have u : z < change X i+1 := by exact_mod_cast a
    have v : change X i < z+1 := by exact_mod_cast c
    omega
  · rintro rfl
    exact h

theorem divides (i : ℕ) : (G i:ℤ) ∣ E X i ∧ (G i:ℤ) ∣ change X i := by
  have t (j : ℕ) (h : i ≤ j) : (G i:ℤ) ∣ (X j:ℤ) := by exact_mod_cast o.dv i j h
  have e (j : ℕ) (h : i ≤ j) : (G i:ℤ) ∣ E X j := by
    unfold E D
    exact dvd_sub (dvd_sub (t _ (by omega)) (t _ (by omega))) (dvd_sub (t _ (by omega)) (t _ h))
  exact ⟨e i le_rfl,dvd_sub (e _ (by omega)) (e i le_rfl)⟩

theorem separation (hb : ∀ i, 0 < b i) :
    ∀ᶠ i in atTop,
      (change X i < 0 → signal b i < 0 ∧ 1/(2*(q:ℝ)) < loss b i) ∧
      (0 < change X i → 0 < signal b i) := by
  filter_upwards [recover o hb] with i h
  have r := (h _).mpr rfl
  rw [abs_lt] at r
  have qp := o.qp
  constructor
  · intro neg
    have a := (divides o i).2
    have v := Int.le_of_dvd (neg_pos.mpr neg) (dvd_neg.mpr a)
    have w : (G i:ℝ) ≤ -(change X i:ℝ) := by exact_mod_cast v
    have g : (1:ℝ) ≤ G i := by exact_mod_cast (show 1 ≤ G i from o.gp i)
    have m : signal b i < 0 := by
      by_contra! no
      linarith [mul_nonneg qp.le no]
    refine ⟨m,?_⟩
    unfold loss
    rw [max_eq_right (by linarith),div_lt_div_iff₀ (by positivity) (weightPos hb i)]
    linarith [o.rep i]
  · intro pos
    have a : (1:ℝ) ≤ change X i := by exact_mod_cast (show 1 ≤ change X i by omega)
    by_contra! no
    linarith [mul_nonpos_of_nonneg_of_nonpos qp.le no]

theorem stable (hb : ∀ i, 0 < b i) (flat : Tendsto (loss b) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, E X i ≤ E X (i+1) := by
  have := o.qp
  filter_upwards [separation o hb,flat.eventually (gt_mem_nhds
    (show (0:ℝ)<1/(2*(q:ℝ)) by positivity))] with i h a
  exact le_of_not_gt fun bad => (h.1 (sub_neg.mpr bad)).2.not_ge a.le

#print axioms correction
#print axioms step
#print axioms identity
#print axioms weightPos
#print axioms data
#print axioms error
#print axioms recover
#print axioms divides
#print axioms separation
#print axioms stable
end OriginSignal263
