import ReducedSeries
import Cumulative

/-! A one-sided test on the second differences of a finite prefix expression.
The hypothesis is on b alone. Cumulative cancellation is retained in the proof. -/
namespace Orbit263
open Filter Topology ReducedSeries263 OMA.R_Erdos263_erdos_263_parts_i_R2

noncomputable def scaledPrefix (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((∏ i ∈ Finset.range n, b i : ℕ) : ℝ) / b n

def second (Z : ℕ → ℝ) (n : ℕ) : ℝ :=
  Z (n+2) - 2*Z (n+1) + Z n

theorem acceleration (X : ℕ → ℕ)
    (jump : ∀ K N : ℕ, ∃ n ≥ N, X n + K < X (n+1)) (N : ℕ) :
    ∃ n ≥ N, X (n+1)+X (n+1) < X (n+2)+X n := by
  by_contra! h
  have bound : ∀ j ≥ N, X (j+1) ≤ X j + X (N+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => omega
    | succ j hj ih => have := h j hj; change X (j+2) ≤ X (j+1) + X (N+1); omega
  obtain ⟨j,hj,big⟩ := jump (X (N+1)) N
  exact big.not_ge (bound j hj)

/-- Even when reduced numerators jump by only a bounded amount, each
large cancellation multiplies the size of every later upward step. -/
theorem jumps (u G g : ℕ → ℕ) (pos : ∀ n, 0 < G n)
    (inc : Monotone G) (step : ∀ n, G (n+1) = G n*g n)
    (rise : ∀ N, ∃ j ≥ N, u j + 1 < u (j+1))
    (alt : ∀ K N, (∃ n ≥ N, u n + K < u (n+1)) ∨ ∃ n ≥ N, K < g n) :
    ∀ K N, ∃ n ≥ N, G n*u n + K < G (n+1)*u (n+1) := by
  intro K N
  suffices ∃ n ≥ N, G n*u n + K < G n*u (n+1) by
    obtain ⟨n,hn,h⟩ := this
    exact ⟨n,hn,h.trans_le (Nat.mul_le_mul_right _ (inc (Nat.le_succ n)))⟩
  rcases alt K N with ⟨n,hn,h⟩ | ⟨m,hm,h⟩
  · exact ⟨n,hn,by nlinarith [Nat.mul_le_mul_left (G n) h, pos n]⟩
  obtain ⟨n,hn,hup⟩ := rise (m+1)
  have big := inc hn
  rw [step] at big
  have : K < G n := by nlinarith [pos m]
  exact ⟨n,by omega,by nlinarith [Nat.mul_le_mul_left (G n) hup]⟩

theorem remainder (b D T : ℕ → ℝ)
    (dp : ∀ i, 0 < D i) (tp : ∀ i, 0 < T i)
    (recD : ∀ i, D (i+1) = D i*b i)
    (lim : Tendsto (fun n => b n / A n) atTop (𝓝 1))
    (tail : Tendsto (fun n => A n*T n) atTop (𝓝 1)) :
    Tendsto (fun n => D n*T (n+1)) atTop (𝓝 0) := by
  have big : Tendsto A atTop atTop := by
    unfold A
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
  filter_upwards [lim.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    (tail.comp (tendsto_add_atTop_nat 1)).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    (tail.comp (tendsto_add_atTop_nat 2)).eventually
      (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    big.eventually (eventually_ge_atTop 16)] with n h l r a
  change 1/2 < A (n+1)*T (n+1) at l
  change A (n+2)*T (n+2) < 2 at r
  rw [show A (n+2) = A n ^ 4 by rw [square,square]; ring] at r
  rw [square] at l
  have high := (div_lt_iff₀ (ap n)).mp h
  have comp : 2*A n*T (n+2) ≤ 1/2*T (n+1) := by
    apply le_of_mul_le_mul_left _ (pow_pos (ap n) 3)
    linarith [mul_lt_mul_of_pos_left l (ap n)]
  rw [Real.norm_of_nonneg (mul_pos (dp _) (tp _)).le,
      Real.norm_of_nonneg (mul_pos (dp _) (tp _)).le, recD]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    (mul_le_mul_of_nonneg_left ((mul_lt_mul_of_pos_right high (tp (n+2))).le.trans comp) (dp n).le)

noncomputable def repetition (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((∏ i ∈ Finset.range n, b i : ℕ) : ℝ) / (((Finset.range n).lcm b : ℕ) : ℝ)

/-- Observations shared by the second-difference and quadratic tests. -/
theorem representation (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ (q : ℕ) (X G : ℕ → ℕ) (R : ℕ → ℝ), 0 < (q:ℝ) ∧
      (∀ n, (X n:ℝ) = q * scaledPrefix b n + R n) ∧ Tendsto R atTop (𝓝 0) ∧
      (∀ n, 0 < R n) ∧ (∀ n, 0 < G n) ∧ (∀ n, repetition b n ≤ G n) ∧
      (∀ n i, n ≤ i → G n ∣ X i) ∧
      (∀ K N : ℕ, ∃ n ≥ N, X n + K < X (n+1)) ∧
      ∀ n, b n^2*X n + X (n+2) = (b n + b (n+1))*X (n+1) := by
  obtain ⟨u,v,g,hv,hg,esc,rise,alt⟩ := necessary b hb lim rat
  let G (n : ℕ) := ∏ j ∈ Finset.range n, g j
  let X (n : ℕ) := G n * u n
  let D (n : ℕ) := G n * v n
  let T (n : ℕ) := ∑' k : ℕ, (1:ℝ) / (b (n+k) : ℝ)
  have gp (n : ℕ) : 0 < G n := Finset.prod_pos fun i _ => (hg i).1
  have gs (n : ℕ) : G (n+1) = G n*g n := Finset.prod_range_succ _ _
  have gi : Monotone G := monotone_nat_of_le_succ (fun i => by
    rw [gs]; exact Nat.le_mul_of_pos_right _ (hg i).1)
  have jump : ∀ K N : ℕ, ∃ n ≥ N, X n + K < X (n+1) := by
    apply jumps u G g gp gi gs rise
    intro K N
    rcases alt K N with j | ⟨n,hn,p,pk,_,_,_,_,d⟩
    · exact Or.inl j
    have := Nat.le_of_dvd (hg n).1 d
    exact Or.inr ⟨n,hn,by nlinarith⟩
  have rd (n : ℕ) : D (n+1) = D n*b n := by
    unfold D
    rw [gs,mul_assoc,← (hg n).2.2]
    ring
  have formula (n : ℕ) : D n = v 0 * ∏ i ∈ Finset.range n, b i := by
    induction n with
    | zero => simp [D,G]
    | succ i ih => rw [rd, ih, Finset.prod_range_succ,mul_assoc]
  have dp (n : ℕ) : 0 < (D n:ℝ) := by exact_mod_cast Nat.mul_pos (gp n) (hv n).1
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  have pt (n : ℕ) : 0 < T n := by
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n+k) : ℝ)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hsum
    exact hs.tsum_pos (fun _ => by positivity) 0 (div_pos one_pos (by exact_mod_cast hb _))
  have rt (n : ℕ) : T n = (1:ℝ) / b n + T (n+1) := by
    simpa [T,Nat.add_assoc] using Erdos263P1Lcm.tail_eq hsum n
  let R (n : ℕ) := (D n : ℝ)*T (n+1)
  have zero : Tendsto R atTop (𝓝 0) :=
    remainder (fun i => b i) (fun i => D i) T dp pt
      (fun i => by rw [rd,Nat.cast_mul]) inv (OMA263B.a_mul_T_tendsto_one b hb lim hsum)
  have approx (n : ℕ) : (X n:ℝ) = v 0 * scaledPrefix b n + R n := by
    have x : (X n:ℝ) = (D n:ℝ)*T n := by
      unfold X D
      rw [Nat.cast_mul,Nat.cast_mul,(hv n).2.2,mul_assoc]
    rw [x,rt,mul_add]
    unfold R scaledPrefix
    rw [formula, Nat.cast_mul]
    ring
  have rep (n : ℕ) : repetition b n ≤ G n := by
    let L := (Finset.range n).lcm b
    have pl : 0 < L := Nat.pos_of_ne_zero
      (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
    have dv : v n ∣ v 0 * L := by
      apply (Cumulative263.prefixDiv b u v g n (fun i => (hv i).2.1)
        (fun i => (hg i).2.1) (fun i => (hg i).2.2) (fun i => (hg i).1)).trans
      apply Finset.lcm_dvd
      rintro (_|i) h
      · exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (Finset.dvd_lcm (f := b) (Finset.mem_range.mpr
          (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp h)))) _
    have le := Nat.mul_le_mul_left (G n) (Nat.le_of_dvd (Nat.mul_pos (hv 0).1 pl) dv)
    have h : (∏ i ∈ Finset.range n, b i) ≤ G n * L := by
      apply Nat.le_of_mul_le_mul_left _ (hv 0).1
      rw [← formula]
      exact le.trans_eq (by ring)
    apply (div_le_iff₀ (show (0:ℝ) < L by exact_mod_cast pl)).mpr; exact_mod_cast h
  have rx (n : ℕ) : b n * X n = D n + X (n+1) := by
    unfold X D
    rw [gs,mul_left_comm, (hg n).2.1]
    ring
  refine ⟨v 0,X,G,R,by exact_mod_cast (hv 0).1,approx,zero,fun n => mul_pos (dp _) (pt _),
    gp,rep,fun n i hi => dvd_mul_of_dvd_left
      (Finset.prod_dvd_prod_of_subset _ _ g (Finset.range_mono hi)) _,jump,?_⟩
  intro n
  linear_combination b n*rx n - rx (n+1) - rd n

/-- Rationality forces arbitrarily late positive curvature of a fixed size.
The test only looks at a finite prefix at each index. -/
theorem weighted (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (flat : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, second (scaledPrefix b) n ≤ ε * repetition b n) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨q,X,G,R,vp,approx,zero,pr,gp,rep,dv,jump,_⟩ := representation b hb lim rat
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((flat (1/2/q) (by positivity)).and
      (zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))))
  obtain ⟨n,hn,big⟩ := acceleration X jump N
  have div (i : ℕ) (hi : n ≤ i) : G n ∣ X i := by
    exact dv n i hi
  have amount := Nat.le_of_dvd (Nat.sub_pos_of_lt big)
    (Nat.dvd_sub (dvd_add (div (n+2) (by omega)) (div n le_rfl))
      (dvd_add (div (n+1) (by omega)) (div (n+1) (by omega))))
  have gap : (X (n+1):ℝ)+X (n+1)+G n ≤ X (n+2)+(X n:ℝ) := by
    exact_mod_cast (show X (n+1)+X (n+1)+G n ≤ X (n+2)+X n by omega)
  rw [approx,approx,approx] at gap
  have bound := (hN n hn).1.trans (mul_le_mul_of_nonneg_left (rep n)
    (by positivity : 0 ≤ (1:ℝ)/2/q))
  rw [div_mul_eq_mul_div,le_div_iff₀ vp] at bound
  unfold second at bound
  have rp : 0 < R (n+1) := pr _
  have one : (1:ℝ) ≤ G n := by exact_mod_cast (gp n)
  linarith [(hN n hn).2, (hN (n+2) (by omega)).2]

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (flat : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, second (scaledPrefix b) n ≤ ε) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  apply weighted b hb lim
  intro ε ep
  filter_upwards [flat ε ep] with n h
  apply h.trans
  apply le_mul_of_one_le_right ep.le
  have lp : 0 < (Finset.range n).lcm b := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  unfold repetition
  apply (one_le_div (by exact_mod_cast lp : (0:ℝ) < (Finset.range n).lcm b)).mpr
  exact_mod_cast Nat.le_of_dvd (Finset.prod_pos fun i _ => hb i)
    (Finset.lcm_dvd fun i hi => Finset.dvd_prod_of_mem b hi)

noncomputable def ratio (b : ℕ → ℕ) (n : ℕ) : ℝ := (b n : ℝ)^2 / b (n+1)

private lemma harmonic_step (x H c : ℝ) (xp : 0 < x) (hp : 0 ≤ H) (cl : c < 2)
    (big : 2/(2-c) ≤ H) :
    (1+c/x)*(H+1/(x+1))*x^2 ≤ (x+1)^2 * H := by
  have bound : 2 ≤ H*(2-c) := (div_le_iff₀ (by linarith : 0 < 2-c)).mp big
  have aux : (x+c)*x/(x+1) ≤ 2*x := by
    rw [div_le_iff₀ (by positivity : 0 < x+1)]
    nlinarith
  calc
    _ = x^2*H+c*x*H + (x+c)*x/(x+1) := by field_simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right bound xp.le]

private theorem subquadratic (Z : ℕ → ℝ) (zp : ∀ i, 0 < Z i) (c : ℝ) (cl : c < 2)
    (step : ∀ᶠ n in atTop, Z (n+1) ≤ Z n*(1+c/n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Z n ≤ ε*(n:ℝ)^2 := by
  let H (n : ℕ) := ∑ i ∈ Finset.range n, (1/((i:ℝ)+1))
  have inf : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((step.and (inf.eventually (eventually_ge_atTop (2/(2-c))))).and (eventually_gt_atTop 0))
  let C := Z N*H N/(N:ℝ)^2
  have bound : ∀ n ≥ N, Z n*H n ≤ C*(n:ℝ)^2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have : (0:ℝ) < N := by exact_mod_cast (hN N le_rfl).2
      unfold C
      rw [div_mul_cancel₀ _ (by positivity)]
    | succ n hn ih =>
      obtain ⟨⟨s,h⟩,p⟩ := hN n hn
      have pn : (0:ℝ) < n := by exact_mod_cast p
      have pos (j : ℕ) : 0 ≤ H j := by unfold H; positivity
      have e : H (n+1) = H n + 1/((n:ℝ)+1) := Finset.sum_range_succ _ _
      have t := harmonic_step n (H n) c pn (pos n) cl h
      rw [← e] at t
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_right _ (pow_pos pn 2)
      calc
        _ ≤ Z n*(1+c/n)*H (n+1)*(n:ℝ)^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s (pos _)) (sq_nonneg _)
        _ ≤ Z n*((n:ℝ)+1)^2*H n := by linarith [mul_le_mul_of_nonneg_left t (zp n).le]
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ih (sq_nonneg ((n:ℝ)+1))]
  intro ε ep
  filter_upwards [eventually_ge_atTop N, inf.eventually (eventually_gt_atTop (C/ε))] with n hn high
  have e := (div_lt_iff₀ ep).mp high
  have pos : 0 < H n := lt_of_lt_of_le (div_pos (by norm_num) (by linarith : 0 < 2-c)) (hN n hn).1.2
  apply le_of_mul_le_mul_right _ pos
  linarith [bound n hn,mul_le_mul_of_nonneg_right e.le (sq_nonneg (n:ℝ))]

/-- A three-denominator test. The square ratios can exceed 1+1/n.
Only an upper bound on the weighted second difference is required. -/
theorem three (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (c K : ℝ) (cl : c < 2) (kp : 0 < K)
    (grow : ∀ᶠ n in atTop, ratio b n ≤ 1 + c/n)
    (bend : ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 *
      (ratio b n * ratio b (n+1) - 2*ratio b n + 1) ≤ K) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  have zp (i : ℕ) : 0 < scaledPrefix b i := div_pos
    (by exact_mod_cast Finset.prod_pos fun i _ => hb i) (by exact_mod_cast hb i)
  have step (i : ℕ) : scaledPrefix b (i+1) = scaledPrefix b i*ratio b i := by
    have p : 0 < (b i:ℝ) := by exact_mod_cast hb i
    unfold scaledPrefix ratio
    rw [Finset.prod_range_succ,Nat.cast_mul]
    field_simp
  have growth : ∀ᶠ n in atTop, scaledPrefix b (n+1) ≤ scaledPrefix b n*(1+c/n) := by
    filter_upwards [grow] with n h
    rw [step]
    exact mul_le_mul_of_nonneg_left h (zp n).le
  apply irrational b hb lim
  intro ε ep
  filter_upwards [subquadratic _ zp c cl growth (ε/K) (div_pos ep kp),bend,
    eventually_gt_atTop 0] with n low high hn
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have lo : scaledPrefix b n * K ≤ ε*(n:ℝ)^2 := by
    rw [div_mul_eq_mul_div] at low
    exact (le_div_iff₀ kp).mp low
  unfold second
  rw [show scaledPrefix b (n+2) = _ from step (n+1),step n]
  apply le_of_mul_le_mul_right _ (pow_pos pn 2)
  linarith [mul_le_mul_of_nonneg_left high (zp n).le]

#print axioms weighted
#print axioms irrational
#print axioms three
end Orbit263
