import OMAReductions.R_Erdos263_erdos_263_parts_i_R4_H1_R1
import Crossing

/-! Erdős 263(i) with a one-sided logarithmic rate. Uses the merged R4
tail estimates, the R2 integrality argument and Prefix263.irrational
from R4.H1.R1. The proof uses the full product for all observations. -/

namespace LogSeries263
open Filter Topology OMA.R_Erdos263_erdos_263_parts_i_R2

def A (n : ℕ) : ℝ := ((2 ^ 2 ^ n : ℕ) : ℝ)
lemma ap (n : ℕ) : 0 < A n := by unfold A; positivity
lemma square (n : ℕ) : A (n+1) = A n ^ 2 := by
  unfold A
  rw [OMA263B.a_succ, Nat.cast_mul, sq]

/-- Include M in the prefix LCM. If every late denominator shares a
factor with M, the normalized augmented LCM is eventually decreasing. -/
private theorem coprime_term (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) (M : ℕ) (hm : 0 < M) :
    ∃ i, 1 < b i ∧ M.Coprime (b i) := by
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have big : Tendsto A atTop atTop := by
    unfold A
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((inv.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))).and
      (lim.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)))).and
      (big.eventually (eventually_ge_atTop 2)))
  by_contra! h
  let L (n : ℕ) := (Finset.range n).lcm b
  let F (n : ℕ) := Nat.lcm M (L n)
  have fpos (i : ℕ) : 0 < F i := Nat.lcm_pos hm (Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne')))
  have step (i : ℕ) (hi : N ≤ i) : (F (i+1) : ℝ) ≤ A i * F i := by
    obtain ⟨⟨u,v⟩,w⟩ := hN i hi
    have bi : 0 < (b i : ℝ) := by exact_mod_cast hb i
    have bz : 1 < b i := by
      exact_mod_cast (show (1:ℝ) < b i by linarith [(div_lt_iff₀ bi).mp v])
    have g : 2 ≤ Nat.gcd (F i) (b i) := by
      have ne : Nat.gcd (F i) (b i) ≠ 1 :=
        fun e => h i bz (Nat.Coprime.of_dvd_left (Nat.dvd_lcm_left _ _) e)
      have := Nat.gcd_pos_of_pos_left (b i) (fpos i)
      omega
    have dv : F (i+1) ∣ Nat.lcm (F i) (b i) := by
      unfold F L
      rw [Finset.range_add_one, Finset.lcm_insert]
      exact Nat.lcm_dvd ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
        (Nat.lcm_dvd (Nat.dvd_lcm_right _ _)
          ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)))
    have mul : 2 * F (i+1) ≤ F i * b i :=
      (Nat.mul_le_mul g (Nat.le_of_dvd (Nat.lcm_pos (fpos i) (hb i)) dv)).trans_eq
        (Nat.gcd_mul_lcm _ _)
    have mc : 2 * (F (i+1) : ℝ) ≤ (F i : ℝ) * b i := by exact_mod_cast mul
    linarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ (ap i)).mp u).le
      (Nat.cast_nonneg (α := ℝ) (F i))]
  have fp : (0:ℝ) < F N := by exact_mod_cast fpos N
  apply rat
  apply Prefix263.irrational b hb lim (F N / A N) (div_pos fp (ap N))
  intro B
  have bound (i : ℕ) (hi : N ≤ i) : (F i : ℝ) ≤ F N / A N * A i := by
    induction i, hi using Nat.le_induction with
    | base => rw [div_mul_cancel₀ _ (ap N).ne']
    | succ i hi ih =>
      rw [square]
      exact (step i hi).trans ((mul_le_mul_of_nonneg_left ih (ap i).le).trans_eq (by ring))
  let j := max B N
  have l : L j ≤ F j := Nat.le_of_dvd (fpos j) (Nat.dvd_lcm_right _ _)
  exact ⟨j,le_max_left _ _,(show (L j : ℝ) ≤ F j by exact_mod_cast l).trans (bound j (le_max_right _ _))⟩

/-- The Taylor remainder and the scaled next tail together are at most
one at every sufficiently late rising step. -/
private lemma errors (n y v a t : ℝ)
    (pn : 0 < n) (py : 0 < y) (rise : y < v) (pt : 0 ≤ t)
    (h : v ≤ y * (1 + 1/n + 1/(n*Real.log n))) (log : 1 ≤ Real.log n)
    (small : 8*y ≤ n^2) (large : n^2 ≤ a) (tail : a^2*t ≤ 2) :
    (v-y)^2/v + (y*a)*t ≤ 1 := by
  have pa : 0 < a := by linarith
  have pv : 0 < v := py.trans rise
  have d : 1/(n*Real.log n) ≤ 1/n :=
    one_div_le_one_div_of_le pn (le_mul_of_one_le_right pn.le log)
  have st : v-y ≤ 2*y/n := by
    have e := mul_le_mul_of_nonneg_left d py.le
    have e' : 2*y/n = 2*(y*(1/n)) := by ring
    rw [e']
    linarith
  have low : (v-y)^2/v ≤ 1/2 := by
    apply (div_le_iff₀ pv).mpr
    apply (pow_le_pow_left₀ (sub_nonneg.mpr rise.le) st 2).trans
    rw [div_pow]
    apply (div_le_iff₀ (by positivity : 0 < n^2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left small py.le,
      mul_le_mul_of_nonneg_right rise.le (sq_nonneg n)]
  have up : y*a*t ≤ 1/2 := by
    have m := mul_le_mul_of_nonneg_right (small.trans large) (mul_nonneg pa.le pt)
    nlinarith
  linarith


private theorem residues (X D b : ℕ → ℕ)
    (divides : ∀ i n, i < n → b i ∣ D n)
    (recX : ∀ n, X (n+1) + D n = b n * X n)
    (terms : ∀ M : ℕ, 0 < M → ∃ i, 1 < b i ∧ M.Coprime (b i)) :
    ∀ M : ℕ, 0 < M → ∃ d a N : ℕ, 0 < d ∧ M.Coprime d ∧
      ∀ n ≥ N, ¬ (X n ≡ a [MOD d]) := by
  intro M hm
  obtain ⟨i,hi,cop⟩ := terms M hm
  by_cases hit : ∃ j > i, b i ∣ X j
  · obtain ⟨j,hj,h⟩ := hit
    have persist (n : ℕ) (hn : j ≤ n) : b i ∣ X n := by
      induction n, hn using Nat.le_induction with
      | base => exact h
      | succ n hn ih =>
        rw [← Nat.dvd_add_left (divides i n (hj.trans_le hn)),recX]
        exact dvd_mul_of_dvd_right ih _
    refine ⟨b i,1,j,by omega,cop,?_⟩
    intro n hn eq
    have u := Nat.modEq_zero_iff_dvd.mpr (persist n hn)
    exact hi.not_ge (Nat.le_of_dvd one_pos (Nat.modEq_zero_iff_dvd.mp (eq.symm.trans u)))
  · exact ⟨b i,0,i+1,by omega,cop,fun n hn eq =>
      hit ⟨n,hn,Nat.modEq_zero_iff_dvd.mp eq⟩⟩

private theorem estimates (Y T : ℕ → ℝ) (N : ℕ) (hn : 2 ≤ N)
    (rate : ∀ n ≥ N, Y (n+1) ≤ Y n * (1 + 1/(n:ℝ) + 1/((n:ℝ)*Real.log n)))
    (tail : Tendsto (fun n => A n * T n) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ 8*Y n ≤ (n:ℝ)^2 ∧
      (n:ℝ)^2 ≤ A n ∧ A n ^ 2 * T (n+1) ≤ 2 := by
  obtain ⟨K,bnd⟩ := TailCrossing.logBound Y N hn rate
  have lg : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have sm := lg.const_mul (8*(K:ℝ))
  rw [mul_zero] at sm
  have pow := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop N,sm.eventually (gt_mem_nhds zero_lt_one),
    pow.eventually (gt_mem_nhds zero_lt_one),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    (tail.comp (tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with i hi a p l t
  have ip : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  refine ⟨l,?_,?_,?_⟩
  · change 8*(K:ℝ)*(Real.log i / i) < 1 at a
    rw [← mul_div_assoc,div_lt_iff₀ ip] at a
    nlinarith [mul_le_mul_of_nonneg_right a.le ip.le,bnd i hi]
  · have u := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^i)).mp p
    rw [one_mul] at u
    exact u.le.trans (OMA263B.cast_a_ge_two_pow i)
  · rw [← square]
    exact le_of_lt t

/-- The extra upper rate is required only eventually. The asymptotic
hypothesis is the one in Erdős 263(i), with no lower rate assumption. -/
theorem irrational (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (lim : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1))
    (upper : ∀ᶠ n : ℕ in atTop, (b n : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ) ≤
      1 + 1/(n:ℝ) + 1/((n:ℝ)*Real.log n)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨r,hr⟩ := not_not.mp (show ¬ ¬ ∃ r : ℚ, (r:ℝ) = ∑' n, (1:ℝ) / b n from rat)
  have hq : 0 < r.den := r.pos
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  let T (n : ℕ) := ∑' k : ℕ, (1:ℝ) / (b (n+k) : ℝ)
  let P (n : ℕ) := ∏ k ∈ Finset.range n, b k
  let D (n : ℕ) := r.den * P n
  let Y (n : ℕ) := (D n : ℝ) / A n
  have pt (n : ℕ) : 0 < T n := by
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n+k) : ℝ)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hsum
    exact hs.tsum_pos (fun _ => by positivity) 0 (div_pos one_pos (by exact_mod_cast hb _))
  have rt (n : ℕ) : T n = (1:ℝ) / b n + T (n+1) := by
    simpa [T,Nat.add_assoc] using Erdos263P1Lcm.tail_eq hsum n
  have t0 : T 0 = (r.num:ℝ) / r.den := by simpa [T,Rat.cast_def] using hr.symm
  have dp (n : ℕ) : 0 < D n :=
    Nat.mul_pos hq (Finset.prod_pos fun i _ => hb i)
  have rd (n : ℕ) : D (n+1) = D n * b n := by simp [D,P,Finset.prod_range_succ,mul_assoc]
  have pd (i n : ℕ) (hi : i < n) : b i ∣ P n :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  have dd (i n : ℕ) (hi : i < n) : b i ∣ D n := dvd_mul_of_dvd_right (pd i n hi) _
  have ints (n : ℕ) : ∃ x : ℕ, (x:ℝ) = D n * T n := by
    obtain ⟨z,hz⟩ := Erdos263Integrality.y_int (L := P) hb pd rt hq t0 n
    have e : (D n : ℝ)*T n = z := by unfold D; rw [Nat.cast_mul]; exact hz
    have zp : (0:ℝ) < z := e ▸ mul_pos (by exact_mod_cast dp n) (pt n)
    refine ⟨z.toNat,?_⟩
    rw [e]
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast zp.le)
  choose X hx using ints
  have rx (n : ℕ) : X (n+1) + D n = b n * X n := by
    have bp : (0:ℝ) < b n := by exact_mod_cast hb n
    suffices (X (n+1):ℝ) + D n = (b n:ℝ)*X n by exact_mod_cast this
    rw [hx,hx,rd,Nat.cast_mul,rt n]
    field_simp
    ring
  have fresh := residues X D b dd rx (coprime_term b hb lim rat)
  have yp (n : ℕ) : 0 < Y n := div_pos (by exact_mod_cast dp n) (ap n)
  have ry (n : ℕ) : Y (n+1) = Y n * ((b n : ℝ) / A n) := by
    unfold Y
    rw [rd,Nat.cast_mul,square,div_mul_div_comm,sq]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (upper.and (eventually_ge_atTop 2))
  have rate (n : ℕ) (h : N ≤ n) :
      Y (n+1) ≤ Y n * (1 + 1/(n:ℝ) + 1/((n:ℝ)*Real.log n)) := by
    rw [ry]
    exact mul_le_mul_of_nonneg_left (hN n h).1 (yp n).le
  have asy : Tendsto (fun n => A n * T n) atTop (𝓝 1) :=
    OMA263B.a_mul_T_tendsto_one b hb lim hsum
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    ((estimates Y T N (hN N le_rfl).2 rate asy).and (eventually_ge_atTop N))
  have jn : N ≤ J := (hJ J le_rfl).2
  have obs (n : ℕ) (hn : J ≤ n) (rise : Y n < Y (n+1)) :
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 ∧ (X n : ℝ) = 2*Y n - Y (n+1) + R := by
    obtain ⟨⟨l,s,g,t⟩,h⟩ := hJ n hn
    have sn := (hN n h).2
    have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have pa := ap n
    have py := yp n
    have pv := yp (n+1)
    have pt' := pt (n+1)
    refine ⟨_,by positivity,errors _ _ _ _ _ pn py rise pt'.le (rate n h) l s g t,?_⟩
    rw [← TailCrossing.expandError _ _ _ pv,hx,rt n,ry]
    have bp : (0:ℝ) < b n := by exact_mod_cast hb n
    have dp' : (0:ℝ) < D n := by exact_mod_cast dp n
    unfold Y
    field_simp
  obtain ⟨U,F,bound⟩ := TailCrossing.endpoint X Y J (hN J jn).2 fresh
    (fun n hn => rate n (jn.trans hn)) obs
  apply rat
  apply Prefix263.irrational b hb lim ((U:ℝ)+1) (by positivity)
  intro B
  let i := max B F
  have dv : (Finset.range i).lcm b ∣ D i :=
    Finset.lcm_dvd fun k hk => dd k i (Finset.mem_range.mp hk)
  have le : (((Finset.range i).lcm b : ℕ):ℝ) ≤ D i := by
    exact_mod_cast Nat.le_of_dvd (dp i) dv
  have h := (div_lt_iff₀ (ap i)).mp (bound i (le_max_right _ _))
  refine ⟨i,le_max_left _ _,le.trans ?_⟩
  change (D i:ℝ) ≤ ((U:ℝ)+1)*A i
  linarith [ap i]

#print axioms irrational
end LogSeries263
