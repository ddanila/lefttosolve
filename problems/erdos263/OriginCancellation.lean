import OriginWeighted

/-! Simultaneous equal-size subset collisions and their arithmetic cost. -/
namespace OriginCancellation263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263

def Pivot (X : ℕ → ℕ) (d : ℕ) (s : Finset ℕ) (i : ℕ) : Prop :=
  ∃ a b : Finset ℕ, a ⊆ s ∧ b ⊆ s ∧ i ∈ a ∧ (∀ j ∈ a, i ≤ j) ∧
    (∀ j ∈ b, i < j) ∧ a.card = b.card ∧
    ∀ k < d, ∑ j ∈ a, X (j+k) = ∑ j ∈ b, X (j+k)

theorem density {X : ℕ → ℕ} {d B : ℕ} {s t : Finset ℕ} (ht : t ⊆ s)
    (bound : ∀ i ∈ t, ∀ k < d, X (i+k) ≤ B)
    (bad : ∀ i ∈ t, ¬ Pivot X d s i) :
    2^t.card ≤ (t.card+1)*(t.card*B+1)^d := by
  classical
  let code (u : ↥t.powerset) : Fin (t.card+1) × (Fin d → Fin (t.card*B+1)) :=
    (⟨u.val.card,Nat.lt_succ_of_le (card_le_card (mem_powerset.mp u.property))⟩,
      fun k => ⟨∑ j ∈ u.val, X (j+k.val),Nat.lt_succ_of_le (by
        have sub := mem_powerset.mp u.property
        exact (sum_le_card_nsmul _ _ B (fun i l => bound i (sub l) _ k.isLt)).trans
          (by simpa using Nat.mul_le_mul_right B (card_le_card sub)))⟩)
  have inj : Function.Injective code := by
    intro u v eq
    have hu := mem_powerset.mp u.property
    have hv := mem_powerset.mp v.property
    have size : u.val.card = v.val.card := congrArg (fun z => z.1.val) eq
    have same (k : ℕ) (l : k < d) :
        ∑ j ∈ u.val, X (j+k) = ∑ j ∈ v.val, X (j+k) :=
      congrArg (fun z => (z.2 ⟨k,l⟩).val) eq
    apply Subtype.ext
    by_contra ne
    let a := u.val \ v.val
    let b := v.val \ u.val
    have suba : a ⊆ t := sdiff_subset.trans hu
    have subb : b ⊆ t := sdiff_subset.trans hv
    have ca : a.card = b.card := by
      unfold a b
      rw [card_sdiff_comm size]
    have sums (k : ℕ) (l : k < d) :
        ∑ j ∈ a, X (j+k) = ∑ j ∈ b, X (j+k) := by
      have p := sum_sdiff (f := fun j => X (j+k)) (inter_subset_left (s₁ := u.val) (s₂ := v.val))
      have q := sum_sdiff (f := fun j => X (j+k)) (inter_subset_right (s₁ := u.val) (s₂ := v.val))
      rw [sdiff_inter_self_left] at p
      rw [sdiff_inter_self_right] at q
      exact Nat.add_right_cancel (p.trans ((same k l).trans q.symm))
    have non : (a ∪ b).Nonempty := by
      by_contra! h
      simp only [union_eq_empty, a,b,sdiff_eq_empty_iff_subset] at h
      exact ne (Subset.antisymm h.1 h.2)
    let i := (a ∪ b).min' non
    have lo (j : ℕ) (hj : j ∈ a ∪ b) : i ≤ j := min'_le _ j hj
    have dis : Disjoint a b := by
      exact disjoint_left.mpr fun _ l r => (mem_sdiff.mp l).2 (mem_sdiff.mp r).1
    rcases mem_union.mp (min'_mem _ non) with l|l
    · exact bad i (suba l) ⟨a,b,suba.trans ht,subb.trans ht,l,
        fun j h => lo j (mem_union_left _ h),
        fun j h => lt_of_le_of_ne (lo j (mem_union_right _ h))
          (fun e => disjoint_left.mp dis l (by subst j; exact h)),ca,sums⟩
    · exact bad i (subb l) ⟨b,a,subb.trans ht,suba.trans ht,l,
        fun j h => lo j (mem_union_right _ h),
        fun j h => lt_of_le_of_ne (lo j (mem_union_left _ h))
          (fun e => disjoint_left.mp dis (by subst j; exact h) l),ca.symm,
        fun k h => (sums k h).symm⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

theorem collision {X : ℕ → ℕ} {d B : ℕ} {s : Finset ℕ}
    (bound : ∀ i ∈ s, ∀ k < d, X (i+k) ≤ B)
    (many : (s.card+1)*(s.card*B+1)^d < 2^s.card) :
    ∃ i ∈ s, Pivot X d s i := by
  by_contra! bad
  exact many.not_ge (density (Subset.refl s) bound bad)

#print axioms density
#print axioms collision

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

theorem tail (r : ℕ → ℝ) (i : ℕ) (pos : ∀ j, 0 < r j)
    (down : ∀ j ≥ i, 8*r (j+1) ≤ r j)
    (s : Finset ℕ) (late : ∀ j ∈ s, i < j) : 7*∑ j ∈ s, r j ≤ r i := by
  let n := i+1+s.sup id
  have sub : s ⊆ Ico (i+1) n := by
    intro j h
    have u : j ≤ s.sup id := le_sup (f := id) h
    exact mem_Ico.mpr ⟨late _ h,by unfold n; omega⟩
  have w : 7*∑ j ∈ s, r j ≤ ∑ j ∈ Ico (i+1) n, (r (j-1)-r j) := by
    rw [mul_sum]
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => by have := pos j; positivity))
    apply sum_le_sum
    intro j h
    have u := (mem_Ico.mp h).1
    have l := down (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at l
    linarith
  have tel := sum_Ico_sub (fun k => -r (k-1)) (show i+1 ≤ n by unfold n; omega)
  simp only [Nat.add_sub_cancel,neg_sub_neg] at tel
  linarith [pos (n-1)]

include o hb lim

theorem gap : ∀ᶠ i in atTop, ∀ a c : Finset ℕ, i ∈ a → (∀ j ∈ a, i ≤ j) →
    (∀ j ∈ c, i < j) → ∑ j ∈ a, X j = ∑ j ∈ c, X j →
    let z := (q:ℝ)*((∑ j ∈ c, scaledPrefix b j) - ∑ j ∈ a, scaledPrefix b j)
    6*R i ≤ 7*z ∧ 7*z ≤ 8*R i := by
  have small : ∀ᶠ i in atTop, 8*R (i+1) ≤ R i := by
    filter_upwards [OriginFloor263.shrink o hb lim] with i h
    rw [OriginFloor263.remainder o hb lim,OriginFloor263.remainder o hb lim]
    exact h
  obtain ⟨m,hm⟩ := eventually_atTop.1 small
  filter_upwards [eventually_ge_atTop m] with i mi
  intro a c h u v e
  have p := tail R i o.rp (fun j l => hm j (by omega))
  have g := p (a.erase i) (by
    intro j hj
    obtain ⟨ne,l⟩ := mem_erase.mp hj
    exact lt_of_le_of_ne (u _ l) ne.symm)
  have f : ∀ s : Finset ℕ, 0 ≤ ∑ j ∈ s, R j :=
    fun s => sum_nonneg fun j _ => (o.rp j).le
  have z := congrArg (Nat.cast : ℕ → ℝ) e
  simp only [Nat.cast_sum,o.approx,sum_add_distrib,← mul_sum] at z
  dsimp only
  constructor <;> linarith [sum_erase_add a R h,p c v,f c,f (a.erase i)]

def stride (b : ℕ → ℕ) (i j : ℕ) : ℤ := ∏ k ∈ Ico i j, (b k:ℤ)
def modulus (b : ℕ → ℕ) (q i : ℕ) : ℤ := q * ∏ k ∈ range i, (b k:ℤ)

theorem transport (i j : ℕ) (l : i ≤ j) :
    modulus b q i ∣ stride b i j * X i - X j := by
  induction j,l using Nat.le_induction with
  | base => simp [stride]
  | succ j l ih =>
    have e := OriginFloor263.origin o j
    rw [OriginFloor263.exactOrigin o hb lim,Nat.cast_prod] at e
    have g : modulus b q i ∣ (b j:ℤ)*X j - X (j+1) := by
      rw [e]
      exact mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ (range_mono l))
    unfold stride at *
    rw [prod_Ico_succ_top l]
    have d := dvd_add (dvd_mul_of_dvd_right ih (b j:ℤ)) g
    ring_nf at d ⊢
    exact d

theorem congruence (i : ℕ) (a c : Finset ℕ)
    (u : ∀ j ∈ a, i ≤ j) (v : ∀ j ∈ c, i ≤ j)
    (e : ∑ j ∈ a, X j = ∑ j ∈ c, X j) :
    modulus b q i ∣ ((∑ j ∈ a, stride b i j) - ∑ j ∈ c, stride b i j) * X i := by
  have t (s : Finset ℕ) (l : ∀ j ∈ s, i ≤ j) :
      modulus b q i ∣ ∑ j ∈ s, (stride b i j * X i - X j) :=
    Finset.dvd_sum fun j h => transport o hb lim i j (l j h)
  have z := dvd_sub (t a u) (t c v)
  simp only [sum_sub_distrib,← sum_mul,← Nat.cast_sum,e,sub_sub_sub_cancel_right] at z
  rwa [sub_mul]

#print axioms tail
#print axioms gap
#print axioms transport
#print axioms congruence

/-- With n as the scale and K arbitrary, only O(d*n) positions can fail
to begin a simultaneous collision in any subset of [n,K*n). -/
theorem sparse (K d : ℕ) :
    ∀ᶠ n in atTop, ∀ s t : Finset ℕ, s ⊆ Ico n (K*n) → t ⊆ s →
      (∀ i ∈ t, ¬ Pivot X d s i) → t.card ≤ (1+2*d)*n := by
  have sm : ∀ᶠ y : ℝ in 𝓝[>] 1, y^(K+1) < 2 :=
    ((continuousAt_id.pow (K+1)).continuousWithinAt).eventually
      (gt_mem_nhds (by simp))
  have hi : ∀ᶠ y : ℝ in 𝓝[>] 1, 1 < y := self_mem_nhdsWithin
  obtain ⟨L,hL,pL⟩ := (hi.and sm).exists
  change 1 < L at hL
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (Sparse263.subexp X (OriginPath263.pos o hb) (OriginPath263.ratioLimit o hb lim) L hL)
  have p := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ)<2 by norm_num)
  filter_upwards [eventually_ge_atTop (m+K+d+1),p.eventually
    (gt_mem_nhds zero_lt_one)] with n hn pn
  intro s t hs ht bad
  have bd (i : ℕ) (u : i ∈ t) (j : ℕ) (l : j < d) : X (i+j) ≤ 2^n := by
    obtain ⟨a,b⟩ := mem_Ico.mp (hs (ht u))
    have v := hm (i+j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at v
    have r : i+j-1 ≤ (K+1)*n := by rw [Nat.add_mul,one_mul]; omega
    have e := v.le.trans (pow_le_pow_right₀ hL.le r)
    rw [pow_mul] at e
    exact_mod_cast e.trans (pow_le_pow_left₀ (by positivity) pL.le n)
  have small : n^2 < 2^n := by
    change (n:ℝ)^2/2^n < 1 at pn
    rw [div_lt_iff₀ (by positivity),one_mul] at pn
    exact_mod_cast pn
  have c := card_le_card (ht.trans hs)
  rw [Nat.card_Ico] at c
  have sz : t.card+1 ≤ 2^n := by
    have := Nat.mul_le_mul_right n (show K ≤ n by omega)
    rw [sq] at small
    omega
  have w : t.card*2^n+1 ≤ 2^(2*n) := by
    rw [two_mul,pow_add]
    have v := Nat.mul_le_mul_right (2^n) sz
    rw [Nat.add_mul,one_mul] at v
    have : 0 < 2^n := by positivity
    omega
  have z := (density ht bd bad).trans (Nat.mul_le_mul sz (Nat.pow_le_pow_left w d))
  rw [← pow_mul,← pow_add] at z
  apply le_of_not_gt
  intro g
  apply z.not_gt
  apply pow_lt_pow_right₀ (by decide)
  nlinarith

#print axioms sparse

def Near (b : ℕ → ℕ) (s : Finset ℕ) (i : ℕ) : Prop :=
  ∃ a c : Finset ℕ, a ⊆ s ∧ c ⊆ s ∧ i ∈ a ∧ (∀ j ∈ a, i ≤ j) ∧
    (∀ j ∈ c, i < j) ∧ a.card = c.card ∧
    let x := (b i:ℝ)*((∑ j ∈ c, scaledPrefix b j) - ∑ j ∈ a, scaledPrefix b j)
    6*scaledPrefix b (i+1) ≤ 7*x ∧ 7*x ≤ 16*scaledPrefix b (i+1)

theorem input : ∀ᶠ i in atTop, ∀ s, Pivot X 1 s i → Near b s i := by
  filter_upwards [gap o hb lim,(tendsto_add_atTop_nat 1).eventually
    (o.zero.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))] with i g r
  rintro s ⟨a,c,sa,sc,h,u,v,e,t⟩
  refine ⟨a,c,sa,sc,h,u,v,e,?_⟩
  have z := g a c h u v (by simpa using t 0 (by decide))
  dsimp only at z ⊢
  have l := mul_le_mul_of_nonneg_left z.1 (Nat.cast_nonneg (α := ℝ) (b i))
  have w := mul_le_mul_of_nonneg_left z.2 (Nat.cast_nonneg (α := ℝ) (b i))
  have hR : (b i:ℝ)*R i = X (i+1) := by
    rw [OriginFloor263.remainder o hb lim]
    unfold OriginFloor263.tailError
    have := hb i
    field_simp
  have xp : (1:ℝ) ≤ X (i+1) := by exact_mod_cast OriginPath263.pos o hb (i+1)
  have ex := o.approx (i+1)
  change R (i+1) < 1/2 at r
  constructor <;> apply le_of_mul_le_mul_left _ o.qp <;> linarith [o.rp (i+1)]

theorem necessary (K : ℕ) :
    ∀ᶠ n in atTop, ∀ s t : Finset ℕ, s ⊆ Ico n (K*n) → t ⊆ s →
      (∀ i ∈ t, ¬ Near b s i) → t.card ≤ 3*n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (input o hb lim)
  filter_upwards [eventually_ge_atTop m,sparse o hb lim K 1] with n mn r
  intro s t hs ht bad
  exact r s t hs ht fun i h p => bad i h (hm i (mn.trans (mem_Ico.mp (hs (ht h))).1) s p)

omit o in
theorem irrational (K : ℕ) (no : ∃ᶠ n in atTop, ∃ s t : Finset ℕ, s ⊆ Ico n (K*n) ∧
    t ⊆ s ∧ (∀ i ∈ t, ¬ Near b s i) ∧ 3*n < t.card) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,r,h⟩ := data b hb lim rat
  apply no
  filter_upwards [necessary h hb lim K] with n p
  rintro ⟨s,t,hs,ht,bad,sz⟩
  exact sz.not_ge (p s t hs ht bad)

#print axioms input
#print axioms necessary
#print axioms irrational
end OriginCancellation263
