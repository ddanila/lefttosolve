import ErrorPair

/-! Count allowable next residues without assuming that either multiplier is a unit. -/
namespace PairSieve263
open Finset ErrorPair263

def rep (d x : ℤ) := (x-1)%d+1

def hits (d a : ℤ) (B : ℕ) : Finset ℤ :=
  (Ico 0 d).filter fun n => rep d (a*n) ≤ B

private theorem residue (d x : ℤ) : rep d x ≡ x [ZMOD d] := by
  simpa only [rep,sub_add_cancel] using (Int.mod_modEq (x-1) d).add_right 1

private theorem hit {d a n x : ℤ} {B : ℕ} (dp : 0 < d)
    (lo : 0 < x) (hi : x ≤ B) (rel : a*n ≡ x [ZMOD d]) : n%d ∈ hits d a B := by
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ dp.ne',Int.emod_lt_of_pos _ dp⟩,?_⟩
  have t := (((Int.mod_modEq n d).mul_left a).trans rel).sub_right 1
  unfold rep
  rw [t.eq]
  have := Int.emod_add_ediv_mul (x-1) d
  have := mul_nonneg (Int.ediv_nonneg (show 0 ≤ x-1 by omega) dp.le) dp.le
  omega

/-- Each kernel fibre is charged to a disjoint interval ending at its
positive representative. Excluding zero is essential. -/
theorem hitCount {d : ℤ} (dp : 0 < d) (a : ℤ) (B : ℕ) : (hits d a B).card ≤ B := by
  let g : ℤ := Int.gcd a d
  have ga : g ∣ a := Int.gcd_dvd_left _ _
  have gd : g ∣ d := Int.gcd_dvd_right _ _
  have gp : 0 < g := lt_of_le_of_ne (by unfold g; positivity) (Ne.symm (ne_zero_of_dvd_ne_zero dp.ne' gd))
  let rank := fun n : ℤ => g*n/d
  let val := fun n : ℤ => rep d (a*n)
  have div (n : ℤ) : g ∣ val n := by
    have t := gd.trans (Int.modEq_iff_dvd.mp (residue d (a*n)).symm)
    exact (dvd_sub_left (dvd_mul_of_dvd_left ga n)).mp t
  have bounds (n : ℤ) (h : n ∈ hits d a B) :
      0 ≤ rank n ∧ rank n < g ∧ g ≤ val n ∧ val n ≤ B := by
    obtain ⟨hn,top⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_Ico.mp hn
    refine ⟨Int.ediv_nonneg (mul_nonneg gp.le l) dp.le,
      (Int.ediv_lt_iff_lt_mul dp).mpr (mul_lt_mul_of_pos_left r gp),?_,top⟩
    exact Int.le_of_dvd (by unfold val rep; have := Int.emod_nonneg (a*n-1) dp.ne'; omega) (div n)
  have count : (hits d a B).card ≤ (Ico (0:ℤ) B).card := by
    apply card_le_card_of_injOn (fun n => val n - 1 - rank n)
    · intro n hn
      obtain ⟨l,r,s,t⟩ := bounds n hn
      exact mem_Ico.mpr (by dsimp only; omega)
    intro n hn m hm eq
    change val n - 1 - rank n = val m - 1 - rank m at eq
    obtain ⟨l,r,_,_⟩ := bounds n hn
    obtain ⟨p,q,_,_⟩ := bounds m hm
    have ve : val n = val m := by
      rcases lt_trichotomy (val n) (val m) with h|h|h
      · have := Int.le_of_dvd (sub_pos.mpr h) (dvd_sub (div m) (div n))
        omega
      · exact h
      have := Int.le_of_dvd (sub_pos.mpr h) (dvd_sub (div n) (div m))
      omega
    have re : g*n/d = g*m/d := by change rank n = rank m; omega
    have rel : a*n ≡ a*m [ZMOD d] :=
      (residue d (a*n)).symm.trans (by change val n ≡ a*m [ZMOD d]; rw [ve]; exact residue _ _)
    have same : g*n ≡ g*m [ZMOD d] := by
      obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp rel
      apply Int.modEq_iff_dvd.mpr
      refine ⟨Int.gcdA a d*w + Int.gcdB a d*(m-n),?_⟩
      unfold g
      rw [Int.gcd_eq_gcd_ab]
      linear_combination Int.gcdA a d * hw
    apply mul_left_cancel₀ gp.ne'
    have h := Int.emod_add_ediv_mul (g*n) d
    rw [same.eq,re,Int.emod_add_ediv_mul] at h
    exact h.symm
  simpa only [Int.card_Ico,sub_zero,Int.toNat_natCast] using count

def allowed (d a b : ℤ) (B : ℕ) : Finset ℤ :=
  (hits d a B).biUnion fun t => hits d (b*t) B ∪ hits d (-(b*t)) B

theorem capacity {d : ℤ} (dp : 0 < d) (a b : ℤ) (B : ℕ) :
    (allowed d a b B).card ≤ 2*B^2 := by
  unfold allowed
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _t ∈ hits d a B, (B+B) := by
      apply sum_le_sum
      intro t _
      exact (card_union_le _ _).trans (Nat.add_le_add (hitCount dp _ _) (hitCount dp _ _))
    _ = (hits d a B).card*(B+B) := by simp
    _ ≤ B*(B+B) := Nat.mul_le_mul_right _ (hitCount dp _ _)
    _ = _ := by ring

private theorem oriented {d a b c x y t m n : ℤ} {B : ℕ} (dp : 0 < d)
    (xp : 0 < x) (yn : y ≠ 0) (bx : x ≤ B) (by' : |y| ≤ B)
    (ex : x = a*t+d*m) (ey : y = b*c*t+d*n) : c%d ∈ allowed d a b B := by
  have tx := hit dp xp bx (show a*t ≡ x [ZMOD d] from Int.modEq_iff_add_fac.mpr ⟨m,ex⟩)
  refine mem_biUnion.mpr ⟨t%d,tx,mem_union.mpr ?_⟩
  have ty : b*(t%d)*c ≡ y [ZMOD d] := by
    refine (((Int.mod_modEq t d).mul_left b).mul_right c).trans ?_
    exact Int.modEq_iff_add_fac.mpr ⟨n,by rw [ey]; ring⟩
  rcases lt_or_gt_of_ne yn with h|h
  · right
    apply hit dp (neg_pos.mpr h) ((neg_le_abs y).trans by')
    rw [neg_mul]
    exact ty.neg
  exact Or.inl (hit dp h ((le_abs_self y).trans by') ty)

theorem survives {d a b c x y : ℤ} {B : ℕ} (dp : 0 < d)
    (mem : member d a (b*c) x y) (xn : x ≠ 0) (yn : y ≠ 0)
    (bx : |x| ≤ B) (by' : |y| ≤ B) : c%d ∈ allowed d a b B := by
  obtain ⟨t,m,n,ex,ey⟩ := mem
  rcases lt_or_gt_of_ne xn with h|h
  · exact oriented (t := -t) (m := -m) (n := -n) dp (neg_pos.mpr h) (neg_ne_zero.mpr yn)
      ((neg_le_abs x).trans bx) (by rwa [abs_neg]) (by rw [ex]; ring) (by rw [ey]; ring)
  exact oriented dp h yn ((le_abs_self x).trans bx) by' ex ey

open Filter Topology PrefixScale263 ReducedSeries263

def candidates (b : ℕ → ℕ) (i : ℕ) :=
  allowed (D b i) ((b i:ℤ)-1) (b i) (D b i / b i)

theorem sparse {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) (i : ℕ) :
    (candidates b i).card ≤ 2*(D b i / b i)^2 :=
  capacity (by exact_mod_cast (reduced hb i).1) _ _ _

/-- The box is eventually thin enough to force a single direction.
This uses only the input asymptotic, even for an irrational total. -/
theorem thin {b : ℕ → ℕ} (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (K : ℕ) :
    ∀ᶠ i in atTop, K*(D b i / b i)^2 < D b i := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (lim.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)))
  have cap (i : ℕ) (hi : N ≤ i) : D b i ≤ D b N * 2^i * 2^2^i := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    | succ i hi ih =>
      have t := (lt_div_iff₀ (by exact_mod_cast hb i : (0:ℝ) < b i)).mp (hN i hi)
      have bound : b i ≤ 2*2^2^i := by
        have r : (b i:ℝ) ≤ 2*A i := by linarith
        unfold A at r
        exact_mod_cast r
      have cp := Nat.pos_of_mul_pos_right (show 0 < cancel b i * D b (i+1) by
        rw [(update hb i).1]; exact Nat.mul_pos (hb i) (reduced hb i).1)
      calc
        _ ≤ cancel b i * D b (i+1) := Nat.le_mul_of_pos_left _ cp
        _ = b i * D b i := (update hb i).1
        _ ≤ (2*2^2^i)*(D b N * 2^i * 2^2^i) := Nat.mul_le_mul bound ih
        _ = _ := by rw [pow_succ 2 i,pow_mul]; ring
  filter_upwards [eventually_ge_atTop N,PrefixTrap263.dominate hb lim (K*D b N*2),
    lim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))] with i hi big near
  have up : 2^2^i < 2*b i := by
    unfold A at near
    exact_mod_cast (div_lt_iff₀ (by exact_mod_cast hb i : (0:ℝ) < b i)).mp near
  have bound : K*D b i < b i^2 := calc
    _ ≤ K*(D b N * 2^i * (2*b i)) :=
      Nat.mul_le_mul_left _ ((cap i hi).trans (Nat.mul_le_mul_left _ up.le))
    _ = K*D b N*2*2^i*b i := by ring
    _ < _ := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right big (hb i)
  apply Nat.lt_of_mul_lt_mul_right (a := b i^2)
  calc
    _ = K*((D b i / b i)*b i)^2 := by rw [mul_assoc,mul_pow]
    _ ≤ K*D b i^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)
    _ = D b i*(K*D b i) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left bound (reduced hb i).1

theorem density {b : ℕ → ℕ} (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (K : ℕ) :
    ∀ᶠ i in atTop, K*(candidates b i).card < D b i := by
  filter_upwards [thin hb lim (K*2)] with i hi
  rw [mul_assoc] at hi
  exact (Nat.mul_le_mul_left K (sparse hb i)).trans_lt hi

theorem radius {x y : ℤ} {b d : ℕ} (bp : 0 < b)
    (h : ((1:ℕ):ℝ)*max |(x:ℝ)| |(y:ℝ)| * b < d) :
    |x| ≤ ((d/b:ℕ):ℤ) ∧ |y| ≤ ((d/b:ℕ):ℤ) := by
  rw [Nat.cast_one,one_mul] at h
  have bound (z : ℤ) (le : |(z:ℝ)| ≤ max |(x:ℝ)| |(y:ℝ)|) :
      |z| ≤ ((d/b:ℕ):ℤ) := by
    have r := (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) b)).trans h.le
    have t : z.natAbs * b ≤ d := by
      exact_mod_cast (show (z.natAbs:ℝ) * b ≤ d by simpa using r)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le bp).mpr t
  exact ⟨bound x (le_max_left _ _),bound y (le_max_right _ _)⟩

theorem irrational {b : ℕ → ℕ} (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (miss : ∃ᶠ i in atTop, ((b (i+1):ℤ)-1) % D b i ∉ candidates b i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  apply ErrorPair263.irrational hb lim 1
  apply miss.mono
  intro i bad x y xn yn m
  by_contra! h
  obtain ⟨l,r⟩ := radius (hb i) h
  exact bad (survives (by exact_mod_cast (reduced hb i).1) m xn yn l r)

#print axioms radius
#print axioms thin
#print axioms density
#print axioms sparse
#print axioms irrational
#print axioms hitCount
#print axioms capacity
#print axioms survives
end PairSieve263
