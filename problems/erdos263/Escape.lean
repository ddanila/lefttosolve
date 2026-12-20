import Sparse

/-! A quantitative bound on consecutive outward steps in either direction.
The exponent k counts steps after the initial separation. -/
namespace Escape263
open Filter Topology Triples263 ReducedSeries263

def run (y : ℕ → ℝ) (n k : ℕ) : Prop :=
  1 ≤ y n ∧ ∀ j ≤ k, y (n+j)^2 ≤ y (n+j+1)

def high (b : ℕ → ℕ) (n k : ℕ) : Prop :=
  A n ≤ b n ∧ ∀ j ≤ k, b (n+j)^2 ≤ b (n+j+1)

def low (b : ℕ → ℕ) (n k : ℕ) : Prop :=
  (b n:ℝ) ≤ A n ∧ ∀ j ≤ k, b (n+j+1) ≤ b (n+j)^2

/-- An integer separation of the two observations forces a relative
separation in one of the two square comparisons. -/
theorem split {b c u p t : ℕ} (a : pair b c u p t) (ne : p ≠ u) :
    (2*p+1)*b^2 ≤ 2*p*c ∨ (2*p+1)*c ≤ 2*p*b^2 := by
  obtain ⟨_,hp,hb,_,ht,eq⟩ := a
  rcases lt_or_gt_of_ne ne with l | l
  · left
    have d := Nat.mul_le_mul_left (b^2) (show p+1 ≤ u by omega)
    have f := Nat.mul_le_mul_left b hb.le
    linarith
  · right
    have d := Nat.mul_le_mul_left (b^2) (show u+1 ≤ p by omega)
    have f := Nat.mul_le_mul_right p (show 2 ≤ b by omega)
    have r : c ≤ b^2 := by
      apply le_of_mul_le_mul_right _ hp
      linarith [Nat.zero_le (b^2)]
    linarith

theorem amplify (y : ℕ → ℝ) (n k : ℕ) (P : ℝ) (pp : 0 < P)
    (r : run y n k) (start : (P+1)*(y n)^2 ≤ P*y (n+1))
    (endpt : y (n+k+1) < 2) : (2:ℝ)^k < P := by
  have bound : ∀ i ≤ k, P + (2:ℝ)^i ≤ P*y (n+i+1) := by
    intro i
    induction i with
    | zero =>
      intro _
      have base : 1 ≤ y n ^ 2 := one_le_pow₀ r.1
      simp only [pow_zero,Nat.add_zero]
      linarith [mul_le_mul_of_nonneg_left base (show 0 ≤ P+1 by linarith)]
    | succ i ih =>
      intro hi
      have s := r.2 (i+1) hi
      rw [← Nat.add_assoc] at s ⊢
      rw [pow_succ]
      linarith [ih (by omega),mul_le_mul_of_nonneg_left s pp.le,
        mul_nonneg pp.le (sq_nonneg (y (n+i+1)-1))]
  linarith [bound k le_rfl,mul_lt_mul_of_pos_left endpt pp]

private theorem upperRun (b : ℕ → ℕ) (n k : ℕ) (h : high b n k) :
    run (fun i => (b i:ℝ)/A i) n k := by
  refine ⟨(one_le_div (ap n)).mpr h.1, ?_⟩
  intro j hj
  change ((b (n+j):ℝ)/A (n+j))^2 ≤ (b (n+j+1):ℝ)/A (n+j+1)
  rw [div_pow,square]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.2 j hj) (sq_nonneg _)

private theorem lowerRun (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (n k : ℕ) (h : low b n k) :
    run (fun i => A i/(b i:ℝ)) n k := by
  have p (i : ℕ) : (0:ℝ) < b i := by exact_mod_cast hb _
  refine ⟨(one_le_div (p n)).mpr h.1, ?_⟩
  intro j hj
  change (A (n+j)/(b (n+j):ℝ))^2 ≤ A (n+j+1)/(b (n+j+1):ℝ)
  rw [div_pow,square]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (p _) (by exact_mod_cast h.2 j hj)

/-- The first local witness bounds the outward run without any limit. -/
theorem finite (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (n k u p t : ℕ)
    (a : pair (b n) (b (n+1)) u p t) (ne : p ≠ u)
    (r : high b n k ∨ low b n k)
    (q : (b (n+k+1):ℝ)/A (n+k+1) < 2 ∧ A (n+k+1)/b (n+k+1) < 2) :
    (2:ℝ)^k < 2*p := by
  let P := 2*(p:ℝ)
  have pp : 0 < P := mul_pos (by norm_num) (by exact_mod_cast a.2.1)
  have z : (P+1)*(b n:ℝ)^2 ≤ P*b (n+1) ∨ (P+1)*b (n+1) ≤ P*(b n:ℝ)^2 := by
    unfold P
    exact_mod_cast split a ne
  have pos (i : ℕ) : (0:ℝ) < b i := by exact_mod_cast hb _
  rcases r with h | h
  · have c : (b n:ℝ)^2 ≤ b (n+1) := by exact_mod_cast h.2 0 (Nat.zero_le _)
    have f := z.resolve_right (by
      push Not
      linarith [mul_le_mul_of_nonneg_left c pp.le,pos (n+1)])
    apply amplify _ n k P pp (upperRun b n k h) _ q.1
    rw [square,div_pow,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right f (sq_nonneg _)
  · have c : (b (n+1):ℝ) ≤ (b n:ℝ)^2 := by exact_mod_cast h.2 0 (Nat.zero_le _)
    have f := z.resolve_left (by
      push Not
      linarith [mul_le_mul_of_nonneg_left c pp.le,pow_pos (pos n) 2])
    apply amplify _ n k P pp (lowerRun b hb n k h) _ q.2
    rw [square,div_pow,← mul_div_assoc,← mul_div_assoc]
    apply (div_le_div_iff₀ (pow_pos (pos n) 2) (pos (n+1))).mpr
    linarith [mul_le_mul_of_nonneg_right f (sq_nonneg (A n))]

theorem height (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (n k u v p t : ℕ)
    (num : b n*u = v+p) (cp : u.Coprime v) (nonunit : 1 < u)
    (center : 2*p ≤ 3*u)
    (a : pair (b n) (b (n+1)) u p t)
    (r : high b n k ∨ low b n k)
    (q : (b (n+k+1):ℝ)/A (n+k+1) < 2 ∧ A (n+k+1)/b (n+k+1) < 2) :
    2^k < 3*u := by
  have ne : p ≠ u := by
    intro e
    rw [e] at num
    have d := (Nat.dvd_add_left (dvd_refl u)).mp
      (show u ∣ v+u by rw [← num]; exact dvd_mul_left _ _)
    have one : u ∣ 1 := by rw [← show u.gcd v = 1 from cp]; exact Nat.dvd_gcd (dvd_refl _) d
    exact (Nat.not_dvd_of_pos_of_lt one_pos nonunit) one
  exact lt_of_lt_of_le (by exact_mod_cast finite b hb n k u p t a ne r q) center

theorem length (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) (L : ℝ) (hl : 1 < L) :
    ∀ᶠ n in atTop, ∀ k : ℕ, high b n k ∨ low b n k → (2:ℝ)^k < 2*L^n := by
  obtain ⟨X,xp,diff,ratio,ev,_⟩ := observations b hb lim rat
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have two : (1:ℝ) < 2 := by norm_num
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((inv.eventually (gt_mem_nhds two)).and (lim.eventually (gt_mem_nhds two)))
  filter_upwards [ev,diff,Sparse263.subexp X xp ratio L hl,eventually_ge_atTop N]
    with n a ne small hn
  intro k r
  have bound := finite b hb n k _ _ _ a ne r (hN (n+k+1) (by omega))
  linarith

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (L : ℝ) (hl : 1 < L)
    (runs : ∀ N, ∃ n ≥ N, ∃ k : ℕ, 2*L^n ≤ (2:ℝ)^k ∧ (high b n k ∨ low b n k)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨N,hN⟩ := eventually_atTop.1 (length b hb lim rat L hl)
  obtain ⟨n,hn,k,big,r⟩ := runs N
  exact (hN n hn k r).not_ge big

#print axioms split
#print axioms amplify
#print axioms finite
#print axioms height
#print axioms length
#print axioms irrational
end Escape263
