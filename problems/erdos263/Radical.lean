import FiniteTarget

/-! A dyadically scaled nested radical determined by the observations alone.
The terminal value corresponds to X/2 in the unscaled geometric mean. -/
namespace Radical263
open Filter Topology ReducedSeries263 Seed263

noncomputable def cut (X : ℕ → ℕ) (i : ℕ) : ℕ → ℝ
  | 0 => A i * X i
  | k+1 => Real.sqrt (2 * X i * cut X (i+1) k)

noncomputable def R (X : ℕ → ℕ) (i : ℕ) := ⨆ k, cut X i k
def center (b X : ℕ → ℕ) (i : ℕ) : ℝ := 2*(b i:ℝ)*X i-X (i+1)

-- The exponents in the finite word are 2^(k-1), ..., 2, 1.
def word (X : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => X i ^ (2^k) * word X (i+1) k

variable {b X : ℕ → ℕ} {n i : ℕ}

lemma pos (X : ℕ → ℕ) (i k : ℕ) : 0 ≤ cut X i k := by
  cases k with
  | zero => rw [cut]; exact mul_nonneg (ap i).le (by positivity)
  | succ k => rw [cut]; exact Real.sqrt_nonneg _

lemma step (X : ℕ → ℕ) (i k : ℕ) :
    cut X i (k+1)^2 = 2*X i * cut X (i+1) k := by
  rw [cut,Real.sq_sqrt (mul_nonneg (by positivity) (pos _ _ _))]

theorem power (X : ℕ → ℕ) (i k : ℕ) :
    (cut X i k/(2*A i))^(2^k) = (word X i k:ℝ) * (X (i+k):ℝ)/2 := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,pow_one,cut,word,Nat.cast_one,one_mul,Nat.add_zero]
    have := ap i
    field_simp
  | succ k ih =>
    rw [pow_succ',pow_mul,div_pow,step,mul_pow,← square]
    have e : 2*(X i:ℝ)*cut X (i+1) k/(2^2*A (i+1)) =
        X i*(cut X (i+1) k/(2*A (i+1))) := by ring
    rw [e,mul_pow,ih,word,Nat.cast_mul,Nat.cast_pow,show i+1+k = i+(k+1) by omega]
    ring

structure Data (b X : ℕ → ℕ) (i : ℕ) : Prop where
  xp : 0 < (X i:ℝ)
  big : 16 ≤ A i
  band : 7*A i ≤ 8*(b i:ℝ) ∧ 8*(b i:ℝ) ≤ 9*A i
  slow : 7*(X i:ℝ) ≤ 8*X (i+1) ∧ 8*(X (i+1):ℝ) ≤ 9*X i
  edge : ((b i:ℝ)+b (i+1))*X (i+1) = (b i:ℝ)^2*X i+X (i+2)

lemma data (p : path b X n) (ni : n ≤ i) (late : 2 ≤ i) : Data b X i := by
  have w := p (i+1)
  have f := w.1.2 i ni (by omega)
  have g := w.2.2.2 i ni (by omega)
  refine ⟨by exact_mod_cast f.1,?_,w.1.1 i ni (by omega),?_,by exact_mod_cast f.2.2.2.2.2⟩
  · unfold A
    exact_mod_cast (show 16 ≤ (2:ℕ)^2^i from
      Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 2^2 ≤ (2:ℕ)^i from Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) late))
  exact_mod_cast g.2

lemma bounds (h : Data b X i) :
    A i * X i ≤ center b X i ∧ center b X i ≤ 3*A i * X i := by
  have a := mul_le_mul_of_nonneg_right h.band.1 h.xp.le
  have d := mul_le_mul_of_nonneg_right h.band.2 h.xp.le
  have e := mul_le_mul_of_nonneg_right h.big h.xp.le
  unfold center
  constructor <;> linarith [h.slow.2,show 0 ≤ (X (i+1):ℝ) by positivity]

lemma identity (h : Data b X i) :
    2*X i*center b X (i+1) = center b X i ^ 2 +
      (2*(X i:ℝ)*X (i+2)-(X (i+1):ℝ)^2) := by
  unfold center
  linear_combination 4*(X i:ℝ)*h.edge

lemma gap (h : Data b X i) (r : Data b X (i+1)) :
    (X i:ℝ)^2/4 ≤ 2*(X i:ℝ)*X (i+2)-(X (i+1):ℝ)^2 ∧
    4*(X i:ℝ)*X (i+2) ≤ 6*(X i:ℝ)^2 := by
  have x := h.xp
  have y := r.xp
  constructor
  · nlinarith [h.slow.1,h.slow.2,r.slow.1]
  · nlinarith [h.slow.2,r.slow.2]

variable (p : path b X n)
include p

lemma mono (ni : n ≤ i) : Monotone (cut X i) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing i with
  | zero =>
    have s : 7*(X i:ℝ) ≤ 8*X (i+1) := by
      exact_mod_cast ((p i).2.2.2 i ni (by omega)).2.1
    have t := mul_le_mul_of_nonneg_left (show (X i:ℝ) ≤ 2*X (i+1) by linarith)
      (show 0 ≤ A i ^2 * X i by positivity)
    rw [cut,cut,cut,square]
    apply Real.le_sqrt_of_sq_le
    linarith
  | succ k ih =>
    simp only [cut]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))

lemma upper (ni : n ≤ i) (late : 2 ≤ i) (k : ℕ) :
    cut X i k ≤ center b X i + X (i+1) := by
  induction k generalizing i with
  | zero =>
    rw [cut]
    exact (bounds (data p ni late)).1.trans (le_add_of_nonneg_right (by positivity))
  | succ k ih =>
    have h := data p ni late
    have r := data p (i := i+1) (by omega) (by omega)
    have l := (bounds h).1
    have u := mul_le_mul_of_nonneg_left (ih (i := i+1) (by omega) (by omega))
      (show 0 ≤ 2*(X i:ℝ) by positivity)
    have d := mul_le_mul_of_nonneg_right h.big h.xp.le
    have z := mul_le_mul_of_nonneg_left (show 12*(X i:ℝ) ≤ center b X i by linarith [h.xp])
      r.xp.le
    have t := mul_le_mul_of_nonneg_left h.slow.1 h.xp.le
    apply le_of_sq_le_sq _ (by linarith [h.xp,r.xp])
    rw [step]
    linarith [sq_nonneg (X i:ℝ),identity h,(gap h r).2,sq_nonneg (X (i+1):ℝ)]

omit p in
lemma compare (F : ℕ → ℝ)
    (base : ∀ j ≥ n, 2 ≤ j → F j ≤ 3*A j*X j)
    (move : ∀ j ≥ n, 2 ≤ j → F j ^ 2 ≤ 2*X j*F (j+1))
    (ni : n ≤ i) (late : 2 ≤ i) (k : ℕ) :
    F i ≤ (1+2/(2:ℝ)^k)*cut X i k := by
  induction k generalizing i with
  | zero =>
    rw [cut,pow_zero]
    linarith [base i ni late]
  | succ k ih =>
    have u := mul_le_mul_of_nonneg_left (ih (i := i+1) (by omega) (by omega))
      (show 0 ≤ 2*(X i:ℝ) by positivity)
    have e : 1+2/(2:ℝ)^k ≤ (1+2/(2:ℝ)^(k+1))^2 := by
      rw [pow_succ]
      field_simp
      rw [pow_succ (2:ℝ) k]; linarith [show 0 < (2:ℝ)^k by positivity]
    have f := pos X i (k+1)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,step]
    apply le_trans _ (mul_le_mul_of_nonneg_right e
      (mul_nonneg (by positivity) (pos X (i+1) k)))
    linarith [move i ni late]

lemma lower (ni : n ≤ i) (late : 2 ≤ i) (k : ℕ) :
    center b X i ≤ (1+2/(2:ℝ)^k)*cut X i k := by
  apply compare (center b X) (fun j nj lj => (bounds (data p nj lj)).2) _ ni late
  intro j nj lj
  have h := data p nj lj
  have r := data p (i := j+1) (by omega) (by omega)
  linarith [identity h,(gap h r).1,sq_nonneg (X j:ℝ)]

lemma limit (ni : n ≤ i) (late : 2 ≤ i) :
    Tendsto (cut X i) atTop (𝓝 (R X i)) :=
  tendsto_atTop_ciSup (mono p ni) ⟨center b X i + X (i+1),by rintro _ ⟨k,rfl⟩; exact upper p ni late k⟩

lemma enclosure (ni : n ≤ i) (late : 2 ≤ i) :
    center b X i ≤ R X i ∧ R X i ≤ center b X i + X (i+1) := by
  have t := limit p ni late
  have v := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have s := (tendsto_const_nhds (x := (2:ℝ))).div_atTop v
  have w := (s.const_add 1).mul t
  rw [add_zero,one_mul] at w
  exact ⟨ge_of_tendsto w (Eventually.of_forall (lower p ni late)),
    le_of_tendsto t (Eventually.of_forall (upper p ni late))⟩

theorem equation (ni : n ≤ i) (late : 2 ≤ i) :
    R X i ^ 2 = 2*X i*R X (i+1) := by
  have l := ((limit p ni late).comp (tendsto_add_atTop_nat 1)).pow 2
  have r := (limit p (i := i+1) (by omega) (by omega)).const_mul (2*(X i:ℝ))
  exact tendsto_nhds_unique (l.congr (step X i)) r

lemma topBound (ni : n ≤ i) (late : 2 ≤ i) : R X i ≤ 3*A i*X i := by
  have h := data p ni late
  have u := (enclosure p ni late).2
  unfold center at u
  linarith [mul_le_mul_of_nonneg_right h.band.2 h.xp.le,
    mul_pos (ap i) h.xp]

theorem truncate (ni : n ≤ i) (late : 2 ≤ i) (k : ℕ) :
    cut X i k ≤ R X i ∧ (2:ℝ)^k * (R X i - cut X i k) ≤ 6*A i*X i := by
  have a : cut X i k ≤ R X i := le_ciSup
    (show BddAbove (Set.range (cut X i)) from
      ⟨center b X i + X (i+1),by rintro _ ⟨j,rfl⟩; exact upper p ni late j⟩) k
  have c := compare (R X) (fun _ nj lj => topBound p nj lj)
    (fun _ nj lj => (equation p nj lj).le) ni late k
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)] at c
  exact ⟨a,by linarith [topBound p ni late]⟩

#print axioms truncate
#print axioms power
#print axioms lower
#print axioms limit
#print axioms equation
end Radical263
