import EventBarrier

/-! A square-root determinant or a two-thirds power jump on a scaled orbit. -/
namespace EventPower263
open Filter Topology EventRank263 EventSpread263 EventBarrier263 EventGrowth263
open Joint263 HankelOrbit263 OrbitBudget263 ReducedSeries263

variable {x : ℕ → ℤ}

lemma geometric (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (sd : ∀ᶠ i in atTop, small x i)
    (sj : ∀ᶠ i in atTop, 128*|x (i+1)-x i|^3 ≤ x i^2) :
    ∀ᶠ i in atTop, d x i*d x (i+2) = d x (i+1)^2 := by
  have all := (eventually_all_finset (Finset.range 5)).mpr
    (fun j _ => bounds pos esc ratio 1 j)
  obtain ⟨n,h⟩ := eventually_atTop.1 (all.and ((barrier pos esc ratio sd).and (sd.and sj)))
  filter_upwards [eventually_ge_atTop n] with i hi
  by_contra ne
  let T := x i
  have band (j : ℕ) (u : j ≤ 4) : T ≤ 2*x (i+j) ∧ x (i+j) ≤ 2*T :=
    ((h i hi).1 j (Finset.mem_range.mpr (by omega))).1
  have sqd (j : ℕ) (u : j ≤ 4) : 1048576*|d x (i+j)|^2 ≤ 2*T := by
    rw [sq_abs]
    exact (h (i+j) (by omega)).2.2.1.trans (band j u).2
  have mid : 262144*|M x (i+2)| ≤ T := by
    have r : |M x (i+2)| ≤ |d x i*d x (i+2)-d x (i+1)^2| := by
      simpa only [M,Int.natCast_natAbs] using (Int.ofNat_le.mpr (gap x i ne))
    have v := r.trans (abs_sub _ _)
    rw [abs_mul,abs_pow] at v
    have a := sqd 0 (by decide)
    rw [Nat.add_zero] at a
    nlinarith only [v,a,sqd 1 (by decide),sqd 2 (by decide),
      sq_nonneg (|d x i|-|d x (i+2)|)]
  have left (j : ℕ) (u : j ≤ 4) : 1024*|M x (i+j)| < 2048*|M x (i+j+1)|+2*T := by
    have e := (h (i+j) (by omega)).2.1.2
    unfold steep at e
    linarith only [e,(band j u).2]
  have right (j : ℕ) (u : j ≤ 3) : 1024*|M x (i+j+1)| < 2048*|M x (i+j)|+2*T := by
    have e := (h (i+j) (by omega)).2.1.1
    unfold steep at e
    have a := (band (j+1) (by omega)).2
    rw [← add_assoc] at a
    linarith only [e,a]
  have t : 0 < T := pos i
  have m : 32*|M x (i+2)| < T := by linarith
  have l : 32*|M x (i+1)| < T := by linarith! only [left 1 (by decide),mid,t]
  have ll : 32*|M x i| < T := by linarith! only [left 0 (by decide),left 1 (by decide),mid,t]
  have r : 32*|M x (i+3)| < T := by linarith! only [right 2 (by decide),mid,t]
  have rr : 32*|M x (i+4)| < T := by linarith! only [right 3 (by decide),right 2 (by decide),mid,t]
  have slow (j : ℕ) (u : j ≤ 4) : 32*|x (i+j+1)-x (i+j)|^3 ≤ T^2 := by
    nlinarith only [(h (i+j) (by omega)).2.2.2,pow_le_pow_left₀ (pos (i+j)).le (band j u).2 2]
  have step (j : ℕ) (u : j ≤ 3) := lock (x := x) (i := i+j) t
    (band j (by omega)).1 (band j (by omega)).2
    (by simpa only [add_assoc] using (band (j+1) (by omega)).1)
    (e := slow j (by omega)) (f := by simpa only [add_assoc] using slow (j+1) (by omega))
  have a := step 0 (by decide) ll l
  have b := step 1 (by decide) l m
  have c := step 2 (by decide) m r
  have e := step 3 (by decide) r rr
  apply ne
  rw [flat (i := i) a b,flat (i := i+2) c e,flat (i := i+1) b c]
  change cur x (i+2) = cur x (i+1) at b
  change cur x (i+1) = cur x i at a
  rw [b,a]; ring

theorem power (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (nz : ∀ᶠ i in atTop, M x i ≠ 0)
    (jump : ∀ t : ℤ, ∃ᶠ i in atTop, t < x (i+1)-x i)
    (ban : ∀ n : ℕ, ∀ A B C : ℤ, ¬ ∀ i : ℕ, 2*x (n+i) = A*i^2+B*i+C) :
    ∃ᶠ i in atTop, x i < 1048576*(d x i)^2 ∨ x i^2 < 128*|x (i+1)-x i|^3 := by
  intro no
  simp only [not_or,not_lt] at no
  have geo := geometric pos esc ratio (no.mono fun _ e => e.1) (no.mono fun _ e => e.2)
  obtain ⟨K,bd⟩ := bounded pos esc ratio geo
  exact EventSign263.defects pos esc ratio nz jump ban K bd (by simpa using geo)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h
theorem events (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (ban : ∀ n : ℕ, ∀ A B C : ℤ, ¬ ∀ i : ℕ, 2*profile g u (n+i) = A*i^2+B*i+C) :
    ∃ᶠ i in atTop, profile g u i < 1048576*(d (profile g u) i)^2 ∨
      profile g u i^2 < 128*|profile g u (i+1)-profile g u i|^3 := by
  have esc : Tendsto (X g u) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (u i) (gp h i)) h.escape
  refine power (fun i => by unfold profile; exact_mod_cast xp h i) ?_ ?_ (regular h hb lim) ?_ ban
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

#print axioms geometric
#print axioms power
#print axioms events
end EventPower263
