import ErrorPair

/-! A true error chain must allow strict simultaneous gains over one and two steps. -/
namespace PairRise263
open Filter Topology Joint263 PrefixScale263 ReducedSeries263 PrefixTrap263 ErrorPair263

theorem rises {f : ℕ → ℕ} (esc : Tendsto f atTop atTop) :
    ∃ᶠ i in atTop, f i < f (i+1) ∧ f i < f (i+2) := by
  intro no
  obtain ⟨N,h⟩ := eventually_atTop.1 no
  have step (m : ℕ) : ∃ j, N+m ≤ j ∧ f j ≤ f N := by
    induction m with
    | zero => exact ⟨N,by omega,le_rfl⟩
    | succ m ih =>
      obtain ⟨j,hj,low⟩ := ih
      have t := h j (by omega)
      by_cases up : f j < f (j+1)
      · exact ⟨j+2,by omega,(le_of_not_gt fun l => t ⟨up,l⟩).trans low⟩
      exact ⟨j+1,by omega,(le_of_not_gt up).trans low⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 (esc.eventually (eventually_gt_atTop (f N)))
  obtain ⟨j,hj,low⟩ := step m
  exact low.not_gt (hm j (by omega))

def possible (b : ℕ → ℕ) (K i : ℕ) : Prop :=
  ∃ x y : ℤ, 0 < x ∧ y ≠ 0 ∧ 0 < x+y ∧
    member (D b i) ((b i:ℤ)-1) ((b i:ℤ)*(b (i+1)-1 : ℤ)) x y ∧
    (K:ℝ)*max |(x:ℝ)| |(y:ℝ)| * b i < D b i

variable {b u v g U : ℕ → ℕ} (hb : ∀ i, 0 < b i)
  (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (o : Orbit b u v g U)
include hb lim o

theorem gain : ∀ᶠ i in atTop, err b (v 0) i =
    (cancel b i:ℤ)*guess b (v 0) (i+1)-guess b (v 0) i := by
  filter_upwards [consecutive hb lim o] with i t
  zify at t
  unfold err
  linear_combination -t

theorem escape : Tendsto (guess b (v 0)) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [recover hb lim o,o.escape.eventually (eventually_ge_atTop n)] with i hi hu
  obtain ⟨_,e,t,_⟩ := normalize hb o i
  have hp := Nat.pos_of_mul_pos_right (show 0 < H b (u 0) (v 0) i*v i by
    rw [t]; exact Nat.mul_pos (o.data 0).2.1 (reduced hb i).1)
  rw [hi.1,← e]
  exact hu.trans (Nat.le_mul_of_pos_left _ hp)

theorem frequent (K : ℕ) : ∃ᶠ i in atTop, possible b K i := by
  have cp (i : ℕ) : 0 < cancel b i :=
    Nat.pos_of_mul_pos_right (show 0 < cancel b i * D b (i+1) by
      rw [(update hb i).1]; exact Nat.mul_pos (hb i) (reduced hb i).1)
  have ev := gain hb lim o
  intro no
  apply rises (escape hb lim o)
  filter_upwards [no,ev,(tendsto_add_atTop_nat 1).eventually ev,pair hb lim o,tinyPair hb lim o K,
    (tendsto_add_atTop_nat 1).eventually (displacement hb lim o)] with i bad a c m s e
  rintro ⟨h,j⟩
  apply bad
  refine ⟨_,_,?_,mul_ne_zero (by exact_mod_cast (cp i).ne') e.1,?_,m.1,s⟩
  · rw [a]
    exact sub_pos.mpr (by exact_mod_cast h.trans_le (Nat.le_mul_of_pos_left _ (cp i)))
  rw [a,c]
  have lt : (guess b (v 0) i:ℤ) < (cancel b i:ℤ)*(cancel b (i+1):ℤ)*guess b (v 0) (i+2) := by
    exact_mod_cast j.trans_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos (cp i) (cp (i+1))))
  linarith

omit o in
theorem irrational (K : ℕ) (block : ∀ᶠ i in atTop, ¬ possible b K i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨_,_,_,_,h⟩ := Joint263.necessary b hb lim rat
  exact frequent hb lim h K block

omit hb lim o in
theorem obstruction (i K M : ℕ) (md : M ∣ D b i)
    (inv : (M:ℤ) ∣ (b i:ℤ)*b (i+1)-1) (big : D b i ≤ K*M*b i) :
    ¬ possible b (2*K) i := by
  rintro ⟨x,y,_,_,pos,⟨t,m,n,ex,ey⟩,small⟩
  have dv : (M:ℤ) ∣ x+y := by
    obtain ⟨w,hw⟩ := inv
    obtain ⟨r,hr⟩ := md
    refine ⟨w*t+(r:ℤ)*(m+n),?_⟩
    rw [ex,ey,hr,Nat.cast_mul]
    linear_combination t*hw
  have lr : (M:ℝ) ≤ (x:ℝ)+y := by exact_mod_cast Int.le_of_dvd pos dv
  have l := le_abs_self (x:ℝ) |>.trans (le_max_left _ |(y:ℝ)|)
  have r := le_abs_self (y:ℝ) |>.trans (le_max_right |(x:ℝ)| _)
  have bd : (M:ℝ) ≤ 2*max |(x:ℝ)| |(y:ℝ)| := by linarith
  have br : (D b i:ℝ) ≤ (K:ℝ)*M*b i := by exact_mod_cast big
  push_cast at small
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α := ℝ) K))
    (Nat.cast_nonneg (α := ℝ) (b i))]

#print axioms escape
#print axioms rises
#print axioms gain
#print axioms frequent
#print axioms irrational
#print axioms obstruction
end PairRise263
