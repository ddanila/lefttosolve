import CriticalPrime

/-! A moving-order sign condition on overlapping windows forces a fixed polynomial tail. -/
namespace MovingRigidity263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263
open AdaptiveWeighted263 OriginScale263

theorem positive (g : ℕ → ℤ) (n i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+7*n → 0 ≤ g j) : 0 ≤ boxes g 8 n i := by
  induction n generalizing i with
  | zero => exact h i le_rfl (by omega)
  | succ n ih =>
    rw [boxes,window]
    apply sum_nonneg
    intro k hk
    have := mem_range.mp hk
    exact ih _ (fun j u v => h j (by omega) (by omega))

theorem center (g : ℕ → ℤ) (n i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+14*n → 0 ≤ g j) :
    8^n*g (i+7*n) ≤ boxes g 8 (2*n) i := by
  induction n generalizing i with
  | zero => simp [boxes]
  | succ n ih =>
    rw [Nat.mul_succ 2,boxes,window,pow_succ',mul_assoc]
    have w : ∀ k ∈ range 8, (8:ℤ)^n*g (i+7*(n+1)) ≤ boxes g 8 (2*n+1) (i+k) := by
      intro k hk
      have a := mem_range.mp hk
      rw [boxes,window]
      have r : 7-k ∈ range 8 := mem_range.mpr (by omega)
      apply le_trans _ (single_le_sum (f := fun t => boxes g 8 (2*n) (i+k+t)) ?_ r)
      · rw [show i+k+(7-k) = i+7 by omega,show i+7*(n+1) = i+7+7*n by omega]
        exact ih _ (fun j u v => h j (by omega) (by omega))
      · intro t ht
        have := mem_range.mp ht
        exact positive _ _ _ (fun j u v => h j (by omega) (by omega))
    simpa using sum_le_sum w

theorem upper (g : ℕ → ℤ) (n i : ℕ) {M : ℤ}
    (h : ∀ j, i ≤ j → j ≤ i+8*n → |g j| ≤ M) :
    |diff g 8 n i| ≤ 2^n*M := by
  induction n generalizing i with
  | zero => simpa [diff] using h i le_rfl (by omega)
  | succ n ih =>
    rw [diff,span,pow_succ]
    apply (abs_sub _ _).trans
    linarith [ih i (fun j u v => h j u (by omega)),
      ih (i+8) (fun j u v => h j (by omega) (by omega))]

theorem vanish (g : ℕ → ℤ) (n i : ℕ)
    (small : ∀ j, i ≤ j → j ≤ i+16*n → |g j| < 2^n)
    (h : ∀ j, i ≤ j → j ≤ i+14*n → 0 ≤ diff g 1 (2*n) j) :
    diff g 1 (2*n) (i+7*n) = 0 := by
  have t := center _ n i h
  rw [← scales] at t
  have w := upper g (2*n) i (M := 2^n-1) (fun j u v => by
    have := small j u (by omega)
    omega)
  have e : (2:ℤ)^(2*n)*2^n = 8^n := by rw [pow_mul,← mul_pow]; norm_num
  have l := h (i+7*n) (by omega) (by omega)
  by_contra ne
  have d := mul_le_mul_of_nonneg_left
    (show (1:ℤ) ≤ diff g 1 (2*n) (i+7*n) by omega) (show (0:ℤ) ≤ 8^n by positivity)
  linarith [le_abs_self (diff g 8 (2*n) i),show (0:ℤ)<2^(2*n) by positivity]

theorem overlap (g : ℕ → ℤ) (N : ℕ)
    (h : ∀ n ≥ N, ∀ j, 8*n ≤ j → j ≤ 8*n+9 → diff g 1 (2*n) j = 0)
    (j n : ℕ) (hn : N ≤ n) (hj : 8*n ≤ j) : diff g 1 (2*n) j = 0 := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    by_cases sm : j ≤ 8*n+9
    · exact h n hn j hj sm
    have t := ih (j-2) (by omega) (n+1) (by omega) (by omega)
    rw [Nat.mul_succ 2,diff,span,diff,span,span,show j-2+1+1=j by omega,
      ih (j-2+1) (by omega) n hn (by omega),ih (j-2) (by omega) n hn (by omega)] at t
    omega

#print axioms positive
#print axioms center
#print axioms upper
#print axioms vanish
#print axioms overlap

open MovingOrder263

theorem flip (g : ℕ → ℤ) (r i : ℕ) :
    diff (-g) 1 r i = -diff g 1 r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [diff,diff,span,span,ih,ih]; ring

theorem evenOrder (g : ℕ → ℤ) (n i : ℕ) :
    mixed g (List.replicate (2*n) 1) i = diff g 1 (2*n) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ 2,List.replicate_succ,List.replicate_succ]
    simp only [mixed,ih,diff,span]
    ring

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

noncomputable def sample (b : ℕ → ℕ) (n j : ℕ) :=
  mixed (scaledPrefix b) (List.replicate (2*n) 1) j

def Quiet (b : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in atTop,
    (∀ j, n ≤ j → j ≤ 15*n+9 → -repetition b j < k*sample b n j) ∨
    (∀ j, n ≤ j → j ≤ 15*n+9 → k*sample b n j < repetition b j)

private theorem room (n : ℕ) (hn : 16 ≤ n) : 16*n ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; omega

include o hb lim

theorem tail (quiet : Quiet b) :
    ∃ N : ℕ, ∀ j ≥ 8*N, diff (fun t => (X t:ℤ)) 1 (2*N) j = 0 := by
  let g := fun t => (X t:ℤ)
  have sm : ∀ᶠ y : ℝ in 𝓝[>] 1, y^26 < 2 :=
    ((continuousAt_id.pow 26).continuousWithinAt).eventually (gt_mem_nhds (by simp))
  have hi : ∀ᶠ y : ℝ in 𝓝[>] 1, 1 < y := self_mem_nhdsWithin
  obtain ⟨L,hL,pL⟩ := (hi.and sm).exists
  change 1 < L at hL
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (Sparse263.subexp X (OriginPath263.pos o hb) (OriginPath263.ratioLimit o hb lim) L hL)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (CriticalPrime263.tiny o hb lim)
  obtain ⟨u,hu⟩ := eventually_atTop.1 (quiet (2*q))
  let N := m+a+u+16
  refine ⟨N,fun j hj => overlap g N ?_ j N le_rfl hj⟩
  intro n hn j lo up
  have hn' : 16 ≤ n := by unfold N at hn; omega
  have small : ∀ t, j-7*n ≤ t → t ≤ j-7*n+16*n → |g t| < 2^n := by
    intro t l r
    have v := hm (t-1) (by unfold N at hn; omega)
    rw [Nat.sub_add_cancel (by omega)] at v
    have e := v.trans_le (pow_le_pow_right₀ hL.le (show t-1 ≤ 26*n by omega))
    rw [pow_mul] at e
    simp only [g,Int.abs_natCast]
    exact_mod_cast e.trans_le (pow_le_pow_left₀ (by positivity) pL.le n)
  have bound (t : ℕ) (nt : n ≤ t) : 8*((2*n:ℕ):ℝ) ≤ A t := by
    have p := room n hn'
    have bnd := p.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (nt.trans (Nat.lt_two_pow_self (n := t)).le))
    unfold A
    exact_mod_cast (show 8*(2*n) ≤ 2^2^t by omega)
  have est (t : ℕ) (nt : n ≤ t) :
      0 < (diff g 1 (2*n) t:ℝ) - q*sample b n t ∧
        (diff g 1 (2*n) t:ℝ) - q*sample b n t < 1/2 := by
    have z := ha t (by unfold N at hn; omega) (List.replicate (2*n) 1)
      (by simp) (by simpa using bound t nt)
    unfold sample g
    rw [← evenOrder,decomposition o,add_sub_cancel_left]
    exact z
  have key (t : ℕ) (nt : n ≤ t) (nz : diff g 1 (2*n) t ≠ 0) :
      (G t:ℝ) ≤ |(diff g 1 (2*n) t:ℝ)| := by
    apply CriticalOrder263.gap _ nz
    rw [← evenOrder]
    exact lattice o _ _ _ le_rfl
  rw [← show j-7*n+7*n=j by omega]
  rcases hu n (by unfold N at hn; omega) with lower|higher
  · apply vanish _ _ _ small
    intro t l r
    have v := lower t (by omega) (by omega)
    push_cast at v
    by_contra! h
    have w := key t (by omega) h.ne
    rw [abs_of_neg (by exact_mod_cast h : (diff g 1 (2*n) t:ℝ) < 0)] at w
    have e := est t (by omega)
    have a1 : (1:ℝ) ≤ G t := by exact_mod_cast (show 1 ≤ G t from o.gp _)
    linarith [e.1,o.rep t]
  · have s : ∀ t, j-7*n ≤ t → t ≤ j-7*n+16*n → |(-g) t| < 2^n :=
      fun t l r => by simpa using small t l r
    have h := vanish _ _ _ s
    rw [flip,neg_eq_zero] at h
    apply h
    intro t l r
    rw [flip,neg_nonneg]
    have v := higher t (by omega) (by omega)
    push_cast at v
    by_contra! h
    have w := key t (by omega) h.ne'
    rw [abs_of_pos (by exact_mod_cast h : (0:ℝ) < diff g 1 (2*n) t)] at w
    have a1 : (1:ℝ) ≤ G t := by exact_mod_cast (show 1 ≤ G t from o.gp _)
    linarith [(est t (by omega)).2,o.rep t]

#print axioms flip
#print axioms evenOrder
#print axioms tail

theorem normalized (quiet : Quiet b) :
    ∃ n, Tendsto (fun j => sample b n j / (scaledPrefix b (j+1)/b j)) atTop (𝓝 (-1)) := by
  obtain ⟨n,h⟩ := tail o hb lim quiet
  let L := List.replicate (2*n) 1
  have sm (r : ℝ) : Tendsto (fun j => r/A j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero] using
      CriticalOrder263.large.inv_tendsto_atTop.const_mul r
  have t := CriticalOrder263.transition o hb lim (f := id) (L := fun _ => L)
    tendsto_id (by simp [L]) (sm L.length) (sm (L.count 1))
  have v := t.neg.div (CriticalOrder263.scale o hb lim) one_ne_zero
  norm_num at v
  refine ⟨n,v.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (8*n)] with j hj
  have e := decomposition o L j
  unfold L at e
  rw [evenOrder,h j hj,Int.cast_zero] at e
  have w : -mixed R L j = q*sample b n j := by unfold L sample; linarith
  change -(mixed R L j / R j) / ((q:ℝ)*(scaledPrefix b (j+1)/b j)/R j) = _
  rw [← neg_div,w]
  have := o.qp
  have r := o.rp j
  field_simp

omit o in
theorem irrational (quiet : Quiet b)
    (miss : ∀ n, ¬ Tendsto (fun j => sample b n j / (scaledPrefix b (j+1)/b j))
      atTop (𝓝 (-1))) : Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,t,h⟩ := data b hb lim rat
  obtain ⟨n,v⟩ := normalized h hb lim quiet
  exact miss n v

#print axioms normalized
#print axioms irrational

omit o hb lim in
theorem lastOrder (g : ℕ → ℤ) (pos : ∀ i, 0 < g i) (m r : ℕ)
    (zero : ∀ i ≥ m, diff g 1 r i = 0) :
    ∃ k, diff g 1 k m ≠ 0 ∧ ∀ i ≥ m, diff g 1 k i = diff g 1 k m := by
  induction r with
  | zero => exact ((pos m).ne' (zero m le_rfl)).elim
  | succ r ih =>
    have c (i : ℕ) (mi : m ≤ i) : diff g 1 r i = diff g 1 r m := by
      induction i,mi using Nat.le_induction with
      | base => rfl
      | succ i mi h =>
        have t := zero i mi
        rw [diff,span] at t
        exact (sub_eq_zero.mp t).trans h
    by_cases h : diff g 1 r m = 0
    · exact ih (fun i mi => (c i mi).trans h)
    · exact ⟨r,h,c⟩

theorem bounded (quiet : Quiet b) :
    ∃ B : ℝ, ∀ᶠ i in atTop, repetition b i ≤ B := by
  obtain ⟨n,h⟩ := tail o hb lim quiet
  let g := fun t => (X t:ℤ)
  obtain ⟨k,ne,c⟩ := lastOrder g (fun i => by unfold g; exact_mod_cast OriginPath263.pos o hb i)
    (8*n) (2*n) h
  refine ⟨|(diff g 1 k (8*n):ℝ)|,?_⟩
  filter_upwards [eventually_ge_atTop (8*n)] with i hi
  apply (o.rep i).trans
  apply CriticalOrder263.gap _ ne
  rw [← c i hi]
  have dvd (r j : ℕ) (ij : i ≤ j) : (G i:ℤ) ∣ diff g 1 r j := by
    induction r generalizing j with
    | zero => rw [diff]; unfold g; exact_mod_cast o.dv i j ij
    | succ r ih =>
      rw [diff,span]
      exact dvd_sub (ih _ (by omega)) (ih _ ij)
  exact dvd _ _ le_rfl

omit o in
theorem repeats (quiet : Quiet b) (growth : ∀ B : ℝ, ∃ᶠ i in atTop, B < repetition b i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,t,h⟩ := data b hb lim rat
  obtain ⟨B,hB⟩ := bounded h hb lim quiet
  exact growth B (hB.mono fun _ e => e.not_gt)

#print axioms lastOrder
#print axioms bounded
#print axioms repeats
end MovingRigidity263
