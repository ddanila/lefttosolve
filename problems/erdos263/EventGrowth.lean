import EventSpread
import OrbitBudget
import FlatMinor

/-! A necessary cubic jump when the determinants stay bounded. -/
namespace EventGrowth263
open Filter Topology EventRank263 EventSpread263

variable {x : ℕ → ℤ}

lemma shifts (pos : ∀ i, 0 < x i)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1)) (j : ℕ) :
    Tendsto (fun i => (x (i+j):ℝ)/x i) atTop (𝓝 1) := by
  induction j with
  | zero =>
    convert (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))) using 1
    funext i
    exact div_self (by exact_mod_cast (pos i).ne')
  | succ j ih =>
    have q := (ratio.comp (tendsto_add_atTop_nat j)).mul ih
    rw [one_mul] at q
    apply q.congr'
    filter_upwards with i
    simp only [Function.comp_apply]
    have a : (x (i+j):ℝ) ≠ 0 := by exact_mod_cast (pos _).ne'
    rw [div_mul_div_cancel₀ a, add_assoc]

lemma bounds (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (K : ℤ) (j : ℕ) :
    ∀ᶠ i in atTop, (x i ≤ 2*x (i+j) ∧ x (i+j) ≤ 2*x i) ∧
      4096*cost K*(|M x (i+j)|+64*K) < x i^2 := by
  have h := shifts pos ratio
  have l : Tendsto (fun i => (M x (i+j):ℝ)/(x i:ℝ)^2) atTop (𝓝 0) := by
    have q := ((h j).mul (h (j+2))).sub ((h (j+1)).pow 2)
    norm_num at q
    apply q.congr'
    filter_upwards with i
    simp only [M,Int.cast_sub,Int.cast_mul,Int.cast_pow,add_assoc]
    rw [div_mul_div_comm,div_pow,sq (x i:ℝ),sub_div]
  have z := (l.abs.add (tendsto_const_nhds.div_atTop
    (esc.atTop_mul_atTop₀ esc) (a := (64:ℝ)*K))).const_mul (4096*(cost K:ℝ))
  simp only [← sq] at z
  simp only [abs_zero,add_zero,mul_zero] at z
  filter_upwards [(h j).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    (h j).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    z.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i a b c
  have p : 0 < (x i:ℝ) := by exact_mod_cast pos i
  constructor
  · have u := (lt_div_iff₀ p).mp a
    have v := (div_lt_iff₀ p).mp b
    exact_mod_cast (show (x i:ℝ) ≤ 2*x (i+j) ∧ (x (i+j):ℝ) ≤ 2*x i by constructor <;> linarith)
  · change 4096*(cost K:ℝ)*(|(M x (i+j):ℝ)/(x i:ℝ)^2|+(64:ℝ)*K/(x i:ℝ)^2) < 1 at c
    rw [abs_div,abs_of_pos (pow_pos p 2),← add_div,← mul_div_assoc,
      div_lt_iff₀ (pow_pos p 2),one_mul] at c
    exact_mod_cast c

theorem cubic (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (nz : ∀ᶠ i in atTop, M x i ≠ 0)
    (jump : ∀ t : ℤ, ∃ᶠ i in atTop, t < x (i+1)-x i)
    (ban : ∀ n : ℕ, ∀ A B C : ℤ, ¬ ∀ i : ℕ, 2*x (n+i) = A*i^2+B*i+C)
    (K : ℕ) (bd : ∀ᶠ i in atTop, (d x i).natAbs ≤ K) :
    ∃ᶠ i in atTop, x i^2 < 128*|x (i+1)-x i|^3 := by
  intro no
  apply EventSign263.defects pos esc ratio nz jump ban K bd
  have all := (eventually_all_finset (Finset.range 9)).mpr
    (fun j _ => bounds pos esc ratio K j)
  obtain ⟨n,h⟩ := eventually_atTop.1
    (all.and ((bd.and no).and ((esc.eventually (eventually_gt_atTop ((4096*(K:ℤ):ℤ):ℝ))).and
      (esc.eventually (eventually_gt_atTop ((32*cost K:ℤ):ℝ))))))
  filter_upwards [eventually_ge_atTop (n+2)] with m hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_right_comm n 2 i]
  obtain ⟨w,_,a,b⟩ := h (n+i) (by omega)
  have q (j : ℕ) (u : j ≤ 8) := w j (Finset.mem_range.mpr (by omega))
  apply not_not.mpr
  refine window x (n+i) (T := x (n+i)) (K := K) (by positivity)
    (by exact_mod_cast a) (by exact_mod_cast b) (fun j u => (q j u).1)
    ?_ (fun j u => (q j u).2) ?_
  · intro j u
    have p := (h (n+i+j) (by omega)).2.1.1
    simpa only [Int.natCast_natAbs] using (show ((d x (n+i+j)).natAbs:ℤ) ≤ K by exact_mod_cast p)
  · intro j u
    have p := le_of_not_gt (h (n+i+j) (by omega)).2.1.2
    nlinarith only [p, pow_le_pow_left₀ (pos (n+i+j)).le (q j (by omega)).1.2 2]

open Joint263 HankelOrbit263 OrbitBudget263 ReducedSeries263

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem regular (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, M (profile g u) i ≠ 0 := by
  obtain ⟨n,ok⟩ := eventually_atTop.1 ((pairs h hb lim).and
    (((limit h).eventually (lt_mem_nhds (show (7:ℝ)/8 < 1 by norm_num))).and
      ((limit h).eventually (gt_mem_nhds (show (1:ℝ) < 9/8 by norm_num)))))
  filter_upwards [eventually_ge_atTop n] with i hi
  have ne : X g u (i+1) ≠ X g u i := by
    intro eq
    have same (j : ℕ) (hj : i ≤ j) : X g u (j+1) = X g u j := by
      induction j, hj using Nat.le_induction with
      | base => exact eq
      | succ j hj ih =>
        have p := (ok j (by omega)).1
        have dvd := SignedSeed263.row p
        rw [← ih, Nat.gcd_self] at dvd
        obtain ⟨m,e⟩ := dvd
        have t := p.2.2.2.2.1
        rw [e,mul_comm 2] at t
        have k := Nat.lt_of_mul_lt_mul_left t
        have l := xp h (j+2)
        rw [e] at l
        have := Nat.pos_of_mul_pos_left l
        rw [e,show m = 1 by omega,mul_one]
    apply jump h 0
    filter_upwards [eventually_ge_atTop i] with j hj
    simp [lift,same j hj]
  have p : 0 < (X g u i:ℝ) := by exact_mod_cast xp h i
  have lo := (lt_div_iff₀ p).mp (ok i hi).2.1
  have up := (div_lt_iff₀ p).mp (ok i hi).2.2
  unfold lift at lo up
  have a : 7*X g u i ≤ 8*X g u (i+1) := by
    exact_mod_cast (show 7*(X g u i:ℝ) ≤ 8*X g u (i+1) by linarith)
  have c : 8*X g u (i+1) ≤ 9*X g u i := by
    exact_mod_cast (show 8*(X g u (i+1):ℝ) ≤ 9*X g u i by linarith)
  unfold M profile
  exact sub_ne_zero.mpr (by exact_mod_cast FlatMinor263.regular (ok i hi).1 ne a c)

theorem orbit (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (ban : ∀ n : ℕ, ∀ A B C : ℤ, ¬ ∀ i : ℕ, 2*profile g u (n+i) = A*i^2+B*i+C)
    (K : ℕ) (bd : ∀ᶠ i in atTop, (d (profile g u) i).natAbs ≤ K) :
    ∃ᶠ i in atTop, profile g u i^2 < 128*|profile g u (i+1)-profile g u i|^3 := by
  have esc : Tendsto (X g u) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (u i) (gp h i)) h.escape
  refine cubic (fun i => by unfold profile; exact_mod_cast xp h i) ?_ ?_ (regular h hb lim) ?_ ban K bd
  · simpa only [profile,Int.cast_natCast,Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp esc
  · simpa only [profile,Int.cast_natCast,lift] using limit h
  · intro t
    refine (jump h t).mono ?_
    intro i e
    unfold lift at e
    unfold profile
    apply lt_sub_iff_add_lt.mpr
    rw [add_comm]
    exact_mod_cast e

#print axioms shifts
#print axioms bounds
#print axioms cubic
#print axioms regular
#print axioms orbit
end EventGrowth263
