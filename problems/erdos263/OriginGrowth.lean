import OriginSignal

/-! Quadratic growth from the negative part of the corrected four-input signal. -/
namespace OriginGrowth263
open Filter Topology Orbit263 Plateau263 PlateauResult263 OriginSignal263 ReducedSeries263

noncomputable def size (b : ℕ → ℕ) (i : ℕ) := scaledPrefix b i / (i:ℝ)^2

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
include o

theorem positive {m : ℕ} (fixed : ∀ i ≥ m, E X i = E X m) : 0 < E X m := by
  obtain ⟨i,l,h⟩ := o.jump (X (m+1)) m
  have t := (run (m := m) (L := i-m+1) (fun j _ => fixed (m+j) (by omega))
    (i-m) (by omega)).2
  rw [Nat.add_sub_of_le l] at t
  by_contra! no
  have e := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (i-m)) no
  unfold D at t
  omega

omit o in
theorem polynomial {m : ℕ} (fixed : ∀ i ≥ m, E X i = E X m) :
    ∀ k : ℕ, 2*(X (m+k):ℤ) = E X m*k^2+(2*D X m-E X m)*k+2*X m := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have u := (run (m := m) (L := k+1) (fun j _ => fixed (m+j) (by omega)) k (by omega)).2
    rw [← Nat.add_assoc]
    push_cast
    unfold D at u ih ⊢
    linarith

theorem limit {m : ℕ} (fixed : ∀ i ≥ m, E X i = E X m) :
    Tendsto (size b) atTop (𝓝 ((E X m:ℝ)/(2*q))) := by
  have inf : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have u := (tendsto_const_nhds (x := (1:ℝ))).div_atTop inf
  have z := (tendsto_const_nhds (x := (m:ℝ))).div_atTop inf
  have a := (tendsto_const_nhds (x := (1:ℝ))).sub z
  have qp := o.qp
  have v := (((((a.pow 2).const_mul (E X m:ℝ)).add
    ((a.mul u).const_mul (2*(D X m:ℝ)-E X m))).add
    ((u.pow 2).const_mul (2*(X m:ℝ)))).sub
    ((o.zero.mul (u.pow 2)).const_mul 2)).div_const (2*(q:ℝ))
  norm_num at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with i l hi
  have h := polynomial fixed (i-m)
  rw [Nat.add_sub_of_le l] at h
  have w := congrArg (Int.cast : ℤ → ℝ) h
  push_cast [Nat.cast_sub l] at w
  rw [o.approx] at w
  unfold size
  field_simp
  linarith

theorem fast (mon : ∀ᶠ i in atTop, E X i ≤ E X (i+1))
    (large : ¬ ∃ B : ℤ, ∀ᶠ i in atTop, E X i ≤ B) : Fast X := by
  obtain ⟨m,l⟩ := eventually_atTop.1 mon
  intro C
  let a := 16*((C:ℤ)+1)
  have f : ∃ᶠ i in atTop, a < E X i := by
    intro no
    exact large ⟨a,no.mono fun _ t => le_of_not_gt t⟩
  obtain ⟨r,mr,t⟩ := frequently_atTop.1 f m
  have bound (i : ℕ) (ri : r ≤ i) : a ≤ E X i := by
    induction i,ri using Nat.le_induction with
    | base => exact t.le
    | succ i ri ih => exact ih.trans (l i (by omega))
  obtain ⟨s,rs,u⟩ := o.jump 0 r
  have d : 0 ≤ D X s := by unfold D; omega
  filter_upwards [eventually_ge_atTop (2*s+4)] with i hi
  let k := i-s
  have h := (integrated (m := s) (fun j sj => bound j (by omega)) k).2
  rw [show s+k = i by unfold k; omega] at h
  have l1 : (i:ℤ) ≤ 2*k := by unfold k; omega
  have l2 : (2:ℤ) ≤ k := by unfold k; omega
  have z : (i:ℤ)^2 ≤ 8*k*((k:ℤ)-1) := by nlinarith
  have w := mul_le_mul_of_nonneg_left z (Int.natCast_nonneg C)
  unfold a at h
  nlinarith [mul_nonneg d (Int.natCast_nonneg k)]

theorem escape (h : Fast X) : Tendsto (size b) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  obtain ⟨C,c⟩ := exists_nat_gt ((q:ℝ)*a+1)
  filter_upwards [h C,o.zero.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_gt_atTop 0] with i t r hi
  have v : (C:ℝ)*(i:ℝ)^2 < X i := by exact_mod_cast t
  rw [o.approx] at v
  have u : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i from hi)
  unfold size
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ o.qp
  nlinarith [mul_lt_mul_of_pos_right c (show 0 < (i:ℝ)^2 by positivity)]

omit o in
theorem necessary (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (lim : Tendsto (fun n => A n / c n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / c n))
    (flat : Tendsto (loss c) atTop (𝓝 0)) :
    Tendsto (size c) atTop atTop ∨
    ∃ a q : ℕ, 0 < a ∧ 0 < q ∧ Tendsto (size c) atTop (𝓝 ((a:ℝ)/(2*q))) ∧
      ∀ᶠ i in atTop, repetition c i ≤ a := by
  obtain ⟨q,Y,g,r,h⟩ := data c hc lim rat
  have mon := stable h hc flat
  by_cases sm : ∃ B : ℤ, ∀ᶠ i in atTop, E Y i ≤ B
  · obtain ⟨B,bd⟩ := sm
    obtain ⟨m,w⟩ := PlateauTail263.freeze (mon.and bd)
    have a := positive h w
    have e : ((E Y m).toNat:ℤ) = E Y m := Int.toNat_of_nonneg a.le
    refine Or.inr ⟨(E Y m).toNat,q,by omega,by exact_mod_cast h.qp,?_,?_⟩
    · have eq : ((E Y m).toNat:ℝ) = (E Y m:ℝ) := by exact_mod_cast e
      rw [eq]
      exact limit h w
    filter_upwards [eventually_ge_atTop m] with i l
    have d := (divides h i).1
    rw [w i l] at d
    have u := Int.le_of_dvd a d
    exact (h.rep i).trans (by exact_mod_cast (show g i ≤ (E Y m).toNat by omega))
  exact Or.inl (escape h (fast h mon sm))

omit o in
theorem irrational (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (lim : Tendsto (fun n => A n / c n) atTop (𝓝 1))
    (flat : Tendsto (loss c) atTop (𝓝 0))
    (low : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, size c i < ε) :
    Irrational (∑' n, (1:ℝ) / c n) := by
  by_contra rat
  rcases necessary c hc lim rat flat with h | ⟨a,k,ap,kp,t,_⟩
  · exact (low 1 one_pos) (h.eventually (eventually_ge_atTop 1) |>.mono fun _ v => not_lt.mpr v)
  · let z := (a:ℝ)/(2*k)
    have zp : 0 < z := by unfold z; positivity
    exact (low (z/2) (by positivity)) ((t.eventually (lt_mem_nhds
      (show z/2 < (a:ℝ)/(2*k) by change z/2 < z; linarith))).mono fun _ v => not_lt.mpr v.le)

omit o in
theorem unbounded (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (lim : Tendsto (fun n => A n / c n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / c n))
    (flat : Tendsto (loss c) atTop (𝓝 0))
    (high : ∀ K : ℕ, ∃ᶠ i in atTop, (K:ℝ) < repetition c i) :
    Tendsto (size c) atTop atTop := by
  rcases necessary c hc lim rat flat with h | ⟨a,_,_,_,_,v⟩
  · exact h
  · exact False.elim (high a (v.mono fun _ l => not_lt.mpr l))

#print axioms positive
#print axioms polynomial
#print axioms limit
#print axioms fast
#print axioms escape
#print axioms necessary
#print axioms irrational
#print axioms unbounded
end OriginGrowth263
