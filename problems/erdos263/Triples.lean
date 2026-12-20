import Orbit

/-! A test on three successive input integers. Witnesses in different
windows are independent. Uniqueness forces agreement on overlaps. -/
namespace Triples263
open Filter Topology ReducedSeries263 OMA.R_Erdos263_erdos_263_parts_i_R2

def pair (b c u p t : ℕ) : Prop :=
  0 < u ∧ 0 < p ∧ 2*p < b ∧ 0 < t ∧ t < 2*p ∧ (b+c)*p = b^2*u+t

def good (b c d : ℕ) : Prop :=
  ∃ u p t s : ℕ, pair b c u p t ∧ pair c d p t s ∧ t < 2*s ∧ 2*s < 3*t

theorem unique (b c u p t v q w : ℕ) (h : pair b c u p t) (k : pair b c v q w) :
    u*q = v*p := by
  obtain ⟨_,hp,hb,_,ht,he⟩ := h
  obtain ⟨_,hq,kb,_,kw,ke⟩ := k
  have eq : b^2*(u*q)+t*q = b^2*(v*p)+w*p := by
    linear_combination (norm := ring) p*ke - q*he
  have a : t*q < b^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have f : w*p < b^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  rcases lt_trichotomy (u*q) (v*p) with l | l | l
  · have := Nat.mul_le_mul_left (b^2) (show u*q+1 ≤ v*p by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  · exact l
  · have := Nat.mul_le_mul_left (b^2) (show v*p+1 ≤ u*q by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega

private lemma ratio (b : ℕ → ℕ) (T : ℕ → ℝ)
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (prodT : Tendsto (fun i : ℕ => ((2 ^ 2 ^ i : ℕ) : ℝ) * T i) atTop (𝓝 1)) :
    Tendsto (fun i => (b i : ℝ) * T (i+1) / T i) atTop (𝓝 1) := by
  have h := (lim.mul (prodT.comp (tendsto_add_atTop_nat 1))).div prodT one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply, Function.comp_apply, pow_succ (2 : ℕ) i, pow_mul, Nat.cast_pow]
  field_simp

theorem observations (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ X : ℕ → ℕ, (∀ n, 0 < X n) ∧
      (∀ᶠ n in atTop, X (n+1) ≠ X n) ∧
      Tendsto (fun n => (X (n+1):ℝ)/X n) atTop (𝓝 1) ∧
      (∀ᶠ i in atTop, pair (b i) (b (i+1)) (X i) (X (i+1)) (X (i+2))) ∧
      (∀ᶠ i in atTop, X i < 2*X (i+1) ∧ 2*X (i+1) < 3*X i) := by
  obtain ⟨r,hr⟩ := not_not.mp (show ¬ ¬ ∃ r : ℚ, (r:ℝ) = ∑' n, (1:ℝ) / b n from rat)
  have hq : 0 < r.den := r.pos
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  let T (n : ℕ) := ∑' k : ℕ, (1:ℝ) / (b (n+k) : ℝ)
  let P (n : ℕ) := ∏ k ∈ Finset.range n, b k
  let D (n : ℕ) := r.den * P n
  have pt (n : ℕ) : 0 < T n := by
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n+k) : ℝ)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hsum
    exact hs.tsum_pos (fun _ => by positivity) 0 (div_pos one_pos (by exact_mod_cast hb _))
  have rt (n : ℕ) : T n = (1:ℝ) / b n + T (n+1) := by
    simpa [T,Nat.add_assoc] using Erdos263P1Lcm.tail_eq hsum n
  have t0 : T 0 = (r.num:ℝ) / r.den := by simpa [T,Rat.cast_def] using hr.symm
  have dp (n : ℕ) : 0 < D n :=
    Nat.mul_pos hq (Finset.prod_pos fun i _ => hb i)
  have pd (i n : ℕ) (hi : i < n) : b i ∣ P n :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  have ints (n : ℕ) : ∃ x : ℕ, (x:ℝ) = D n * T n := by
    obtain ⟨z,hz⟩ := Erdos263Integrality.y_int (L := P) hb pd rt hq t0 n
    have e : (D n : ℝ)*T n = z := by unfold D; rw [Nat.cast_mul]; exact hz
    have zp : (0:ℝ) < z := e ▸ mul_pos (by exact_mod_cast dp n) (pt n)
    refine ⟨z.toNat,?_⟩
    rw [e]
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast zp.le)
  choose X hx using ints
  have rd (n : ℕ) : D (n+1) = D n*b n := by simp [D,P,Finset.prod_range_succ,mul_assoc]
  have pc (i : ℕ) : 0 < (D i:ℝ) := by exact_mod_cast dp _
  have px (i : ℕ) : 0 < X i := by
    exact_mod_cast (show 0 < (X i:ℝ) by rw [hx]; exact mul_pos (pc _) (pt _))
  have step (i : ℕ) : b i * X i = D i + X (i+1) := by
    have pb : (0:ℝ) < b i := by exact_mod_cast hb i
    suffices (b i:ℝ)*X i = D i + (X (i+1):ℝ) by exact_mod_cast this
    rw [hx,hx,rd,rt i]
    push_cast
    field_simp
  have tail := OMA263B.a_mul_T_tendsto_one b hb lim hsum
  have zero := Orbit263.remainder (fun i => b i) (fun i => D i) T pc pt
    (fun i => by rw [rd,Nat.cast_mul]) inv tail
  have upper : ∀ᶠ i in atTop, X (i+1) < 2*X i := by
    filter_upwards [(ratio b T inv tail).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))]
      with i hi
    suffices (X (i+1):ℝ) < 2*X i by exact_mod_cast this
    rw [hx,hx,rd,Nat.cast_mul]
    linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ (pt i)).mp hi) (pc i)]
  have ev : ∀ᶠ i in atTop, pair (b i) (b (i+1)) (X i) (X (i+1)) (X (i+2)) := by
    filter_upwards [zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      (tendsto_add_atTop_nat 1).eventually upper] with i hi hu
    refine ⟨px _,px _,?_,px _,hu,?_⟩
    · suffices 2*(X (i+1):ℝ) < b i by exact_mod_cast this
      rw [hx,rd,Nat.cast_mul]
      linarith [mul_lt_mul_of_pos_left hi (show (0:ℝ) < b i by exact_mod_cast hb i)]
    · linear_combination step (i+1) - (b i)*step i + rd i
  have center : ∀ᶠ i in atTop, X i < 2*X (i+1) ∧ 2*X (i+1) < 3*X i := by
    have r := ratio b T inv tail
    filter_upwards [r.eventually (gt_mem_nhds (show (1:ℝ) < 3/2 by norm_num)),
      r.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with i a f
    suffices (X i:ℝ) < 2*X (i+1) ∧ 2*(X (i+1):ℝ) < 3*X i by exact_mod_cast this
    rw [hx,hx,rd,Nat.cast_mul (D i) (b i)]
    constructor
    · linarith [mul_lt_mul_of_pos_left ((lt_div_iff₀ (pt i)).mp f) (pc i)]
    · linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ (pt i)).mp a) (pc i)]
  have diff : ∀ᶠ n in atTop, X (n+1) ≠ X n := by
    filter_upwards [Prefix263.gap b T hb pt rt inv tail] with i hi
    have hp := hi (D i) (dp i) (X i) (by simpa using (hx i).symm)
    intro eq
    have he : (X (i+1):ℝ) = X i := by exact_mod_cast eq
    rw [hx,hx,rd,Nat.cast_mul (D i) (b i)] at he
    have e : (b i:ℝ)*T (i+1) = T i := by
      apply mul_left_cancel₀ (pc i).ne'
      rw [← mul_assoc,he]
    rw [e,div_self (pt i).ne',sub_self,abs_zero,mul_zero] at hp
    norm_num at hp
  refine ⟨X,px,diff,?_,ev,center⟩
  apply (ratio b T inv tail).congr'
  filter_upwards with i
  rw [hx,hx,rd,Nat.cast_mul (D i) (b i)]
  have a := pc i
  have t := pt i
  field_simp

private theorem forward (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∀ᶠ n in atTop, good (b n) (b (n+1)) (b (n+2)) := by
  obtain ⟨X,_,_,_,ev,center⟩ := observations b hb lim rat
  filter_upwards [ev,(tendsto_add_atTop_nat 1).eventually ev,
    (tendsto_add_atTop_nat 2).eventually center] with i h k l
  exact ⟨_,_,_,_,h,k,l⟩

noncomputable def value (b u p : ℕ) : ℝ := (u:ℝ) / (b*u-(p:ℝ))

private theorem pos {b c u p t : ℕ} (h : pair b c u p t) :
    (0:ℝ) < (b:ℝ)*u-p := by
  obtain ⟨hu,_,hb,_⟩ := h
  have lb := Nat.le_mul_of_pos_right b hu
  exact sub_pos.mpr (by exact_mod_cast (show p < b*u by omega))

theorem glue {b c d u p t s v q w : ℕ}
    (h : pair b c u p t) (k : pair c d p t s) (l : pair c d v q w) :
    value b u p = 1/(b:ℝ) + value c v q := by
  have a := pos h
  have f := pos k
  have e := pos l
  have same : value c v q = value c p t := by
    unfold value
    rw [div_eq_div_iff e.ne' f.ne']
    have hv : (p:ℝ)*q = (v:ℝ)*t := by exact_mod_cast unique _ _ _ _ _ _ _ _ k l
    linarith
  rw [same]
  obtain ⟨_,_,hb,_,_,eq⟩ := h
  have ep : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he : ((b:ℝ)+c)*p = (b:ℝ)^2*u+t := by exact_mod_cast eq
  unfold value
  rw [show (c:ℝ)*p-t = (b:ℝ)*(b*u-p) by linarith]
  generalize hz : (b:ℝ)*u-p = z at a ⊢
  field_simp [a.ne']
  linarith

private theorem bounds {b c u p t : ℕ} (h : pair b c u p t) :
    0 ≤ value b u p ∧ value b u p ≤ 2/(b:ℝ) := by
  have a := pos h
  obtain ⟨hu,_,hb,_⟩ := h
  have ep : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  unfold value
  refine ⟨div_nonneg (by positivity) a.le, (div_le_div_iff₀ a ep).mpr ?_⟩
  have hp : 2*(p:ℝ) < (b:ℝ)*u := by exact_mod_cast hb.trans_le (Nat.le_mul_of_pos_right _ hu)
  linarith

theorem criterion (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    ¬ Irrational (∑' n, (1:ℝ) / b n) ↔
      ∀ᶠ n in atTop, good (b n) (b (n+1)) (b (n+2)) := by
  refine ⟨forward b hb lim, ?_⟩
  intro ev
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  have witnesses (i : ℕ) : ∃ u p t s : ℕ, N ≤ i →
      pair (b i) (b (i+1)) u p t ∧ pair (b (i+1)) (b (i+2)) p t s ∧ t < 2*s ∧ 2*s < 3*t := by
    by_cases h : N ≤ i
    · obtain ⟨u,p,t,s,hp⟩ := hN i h
      exact ⟨u,p,t,s,fun _ => hp⟩
    · exact ⟨0,0,0,0,fun j => (h j).elim⟩
  choose u p t s hw using witnesses
  let V (i : ℕ) := value (b i) (u i) (p i)
  have recV (i : ℕ) (h : N ≤ i) : V i = 1/(b i:ℝ)+V (i+1) :=
    glue (hw i h).1 (hw i h).2.1 (hw (i+1) (by omega)).1
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  let T (n : ℕ) := ∑' k : ℕ, (1:ℝ) / (b (n+k) : ℝ)
  have rt (n : ℕ) : T n = (1:ℝ) / b n + T (n+1) := by
    simpa [T,Nat.add_assoc] using Erdos263P1Lcm.tail_eq hsum n
  have big : Tendsto A atTop atTop := by
    unfold A
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have large : Tendsto (fun i => (b i:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun C => ?_
    filter_upwards [lim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
      big.eventually (eventually_ge_atTop (2*C))] with i l r
    linarith [(div_lt_iff₀ (by exact_mod_cast hb i : (0:ℝ)<b i)).mp l]
  have vz : Tendsto V atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop large) ?_ ?_
    · exact eventually_atTop.2 ⟨N,fun i hi => (bounds (hw i hi).1).1⟩
    · exact eventually_atTop.2 ⟨N,fun i hi => (bounds (hw i hi).1).2⟩
  have tz : Tendsto T atTop (𝓝 0) := by
    simpa [T,Nat.add_comm] using (tendsto_sum_nat_add (f := fun i : ℕ => (1:ℝ)/b i))
  have same (i : ℕ) (hi : N ≤ i) : T i - V i = T N - V N := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [rt i,recV i hi] at ih; linarith
  have eq : T N = V N := by
    have hz := tz.sub vz
    rw [sub_zero] at hz
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
      (hz.congr' (eventually_atTop.2 ⟨N,same⟩)))
  have rational : ∀ m : ℕ, (∃ r:ℚ,(r:ℝ)=T m) → ∃ r:ℚ,(r:ℝ)=T 0 := by
    intro m
    induction m with
    | zero => exact fun x => x
    | succ m ih =>
      rintro ⟨r,hr⟩
      apply ih
      refine ⟨1/(b m:ℚ)+r,?_⟩
      push_cast
      rw [rt m,hr]
  obtain ⟨r,hr⟩ := rational N ⟨(u N:ℚ)/(b N*u N-(p N:ℚ)), by
    rw [eq]
    push_cast
    rfl⟩
  intro irr
  exact irr ⟨r,by simpa [T] using hr⟩

/-- A passing pair has at most one continuation to a passing triple. -/
theorem deterministic (b c d e : ℕ) (g : good b c d) (h : good b c e) : d = e := by
  obtain ⟨u,p,t,s,H,K,L,M⟩ := g
  obtain ⟨v,q,w,r,I,J,A,B⟩ := h
  have cross := unique _ _ _ _ _ _ _ _ H I
  obtain ⟨_,_,_,ht,_,hp⟩ := H
  obtain ⟨_,_,_,hw,_,hq⟩ := I
  have eq : t*q = w*p := by
    linear_combination p*hq - q*hp - b^2*cross
  have next : d*(t*w) + r*t = e*(t*w) + s*w := by
    linear_combination w*K.2.2.2.2.2 - t*J.2.2.2.2.2 - c^2*eq
  have a := Nat.mul_lt_mul_of_pos_right L hw
  have f := Nat.mul_lt_mul_of_pos_right M hw
  have j := Nat.mul_lt_mul_of_pos_right A ht
  have k := Nat.mul_lt_mul_of_pos_right B ht
  rcases lt_trichotomy d e with l | l | l
  · have := Nat.mul_le_mul_right (t*w) (show d+1 ≤ e by omega)
    linarith
  · exact l
  · have := Nat.mul_le_mul_right (t*w) (show e+1 ≤ d by omega)
    linarith

#print axioms observations
#print axioms unique
#print axioms glue
#print axioms criterion
#print axioms deterministic
end Triples263
