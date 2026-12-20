import Sparse
import History
import Jump

/-! A common subexponential budget for reduced losses and repeated input factors. -/
namespace Density263
open Filter Topology Finset ReducedSeries263 Orbit263 OMA.R_Erdos263_erdos_263_parts_i_R2

def count (g : ℕ → ℕ) (n : ℕ) := ((range n).filter fun i => 1 < g i).card

theorem charge (g : ℕ → ℕ) (gp : ∀ i, 0 < g i) (n : ℕ) :
    2 ^ count g n ≤ ∏ i ∈ range n, g i := by
  induction n with
  | zero => simp [count]
  | succ i ih =>
    rw [prod_range_succ]
    by_cases h : 1 < g i
    · have eq : count g (i+1) = count g i + 1 := by
        simp [count,range_add_one,filter_insert,h]
      rw [eq,pow_succ]
      exact Nat.mul_le_mul ih h
    · have eq : count g (i+1) = count g i := by
        simp [count,range_add_one,filter_insert,h]
      rw [eq]
      exact ih.trans (Nat.le_mul_of_pos_right _ (gp i))

theorem sparse (g X : ℕ → ℕ) (gp : ∀ i, 0 < g i) (xp : ∀ i, 0 < X i)
    (bound : ∀ n, (∏ i ∈ range n, g i) ≤ X n)
    (ratio : Tendsto (fun n => (X (n+1):ℝ)/X n) atTop (𝓝 1)) (k : ℕ) :
    ∀ᶠ n in atTop, count g n * k < n := by
  have r : Tendsto (fun n => ((X (n+1)^k:ℕ):ℝ)/((X n^k:ℕ):ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_pow,div_pow,one_pow] using ratio.pow k
  filter_upwards [Sparse263.subexp (fun i => X i ^ k) (fun i => pow_pos (xp i) k)
    r 2 (by norm_num)] with i hi
  have h : X (i+1)^k < 2^i := by exact_mod_cast hi
  have l : 2^(count g i*k) < 2^i := by
    rw [pow_mul]
    apply lt_of_le_of_lt _ h
    exact Nat.pow_le_pow_left ((charge g gp i).trans ((Nat.le_mul_of_pos_right _ (gp i)).trans
      (by rw [← prod_range_succ]; exact bound _))) k
  exact lt_of_not_ge (fun e => l.not_ge (Nat.pow_le_pow_right (by decide) e))

def shared (b : ℕ → ℕ) (n : ℕ) := Nat.gcd ((range n).lcm b) (b n)

theorem overlap (b : ℕ → ℕ) (n : ℕ) :
    (∏ i ∈ range n, shared b i) * (range n).lcm b = ∏ i ∈ range n, b i := by
  induction n with
  | zero => simp
  | succ i ih =>
    have e : (range (i+1)).lcm b = Nat.lcm ((range i).lcm b) (b i) := by
      rw [range_add_one,lcm_insert,Nat.lcm_comm ((range i).lcm b)]; rfl
    rw [prod_range_succ, prod_range_succ, e, mul_assoc, shared, Nat.gcd_mul_lcm, ← mul_assoc, ih]
private lemma ratio (b : ℕ → ℕ) (T : ℕ → ℝ)
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (prodT : Tendsto (fun i : ℕ => ((2 ^ 2 ^ i : ℕ) : ℝ) * T i) atTop (𝓝 1)) :
    Tendsto (fun i => (b i : ℝ) * T (i+1) / T i) atTop (𝓝 1) := by
  have h := (lim.mul (prodT.comp (tendsto_add_atTop_nat 1))).div prodT one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply, Function.comp_apply, pow_succ (2 : ℕ) i, pow_mul, Nat.cast_pow]
  field_simp


theorem necessary (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ u v g : ℕ → ℕ, (∀ n, (u n).Coprime (v n) ∧ 0 < v n ∧
      (u n:ℝ) = v n * (∑' j : ℕ, (1:ℝ) / b (n+j))) ∧
      (∀ n, 0 < g n ∧ b n*u n = v n + g n*u (n+1) ∧ b n*v n = g n*v (n+1)) ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, (count g n + count (shared b) n)*k < n := by
  obtain ⟨u,v,g,hv,hg,esc,rise,alt⟩ := ReducedSeries263.necessary b hb lim rat
  let G (n : ℕ) := ∏ j ∈ Finset.range n, g j
  let X (n : ℕ) := G n * u n
  let D (n : ℕ) := G n * v n
  let T (n : ℕ) := ∑' k : ℕ, (1:ℝ) / (b (n+k) : ℝ)
  have gp (n : ℕ) : 0 < G n := Finset.prod_pos fun i _ => (hg i).1
  have gs (n : ℕ) : G (n+1) = G n*g n := Finset.prod_range_succ _ _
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
  have hx (n : ℕ) : (X n:ℝ) = (D n:ℝ)*T n := by
    unfold X D
    rw [Nat.cast_mul,Nat.cast_mul,(hv n).2.2,mul_assoc]
  have xp (n : ℕ) : 0 < X n := by
    exact_mod_cast (show (0:ℝ) < X n by rw [hx]; exact mul_pos (dp _) (pt _))
  have xr : Tendsto (fun i => (X (i+1):ℝ)/X i) atTop (𝓝 1) := by
    apply (ratio b T inv (OMA263B.a_mul_T_tendsto_one b hb lim hsum)).congr'
    filter_upwards with i
    rw [hx,hx,rd,Nat.cast_mul (D i) (b i)]
    have a := dp i
    have t := pt i
    field_simp
  have gx (n : ℕ) : G n ≤ X n := Nat.le_of_dvd (xp _) (dvd_mul_right _ _)
  have sx (n : ℕ) : (∏ i ∈ range n, shared b i) ≤ X n := by
    apply le_trans _ (gx n)
    have pl : 0 < (((range n).lcm b : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
    have e := rep n
    unfold repetition at e
    rw [← overlap b n, Nat.cast_mul,mul_div_cancel_right₀ _ pl.ne'] at e
    exact_mod_cast e
  refine ⟨u,v,g,fun i => ⟨(hv i).2.1,(hv i).1,(hv i).2.2⟩,hg,fun k => ?_⟩
  filter_upwards [sparse g X (fun i => (hg i).1) xp gx xr (2*k),
    sparse (shared b) X (fun i => Nat.gcd_pos_of_pos_right _ (hb i)) xp sx xr (2*k)]
    with n a d
  nlinarith

#print axioms charge
#print axioms sparse
#print axioms overlap
#print axioms necessary
end Density263

namespace Density263
open Filter Topology Finset ReducedSeries263

lemma more (g : ℕ → ℕ) {m n i : ℕ} (a : m ≤ i) (d : i < n) (h : 1 < g i) :
    count g m < count g n := by
  apply Finset.card_lt_card
  constructor
  · exact filter_subset_filter _ (range_mono (by omega))
  · intro l
    have := l (show i ∈ (range n).filter (fun j => 1 < g j) from
      mem_filter.mpr ⟨mem_range.mpr d,h⟩)
    exact (mem_range.mp (mem_filter.mp this).1).not_ge a

theorem clean (g f : ℕ → ℕ)
    (thin : ∀ k : ℕ, ∀ᶠ n in atTop, (count g n + count f n)*k < n)
    (N L : ℕ) : ∃ a ≥ N, ∀ i, a ≤ i → i < a+L → g i ≤ 1 ∧ f i ≤ 1 := by
  by_contra! h
  have bound (j : ℕ) :
      j ≤ count g (N+j*L) + count f (N+j*L) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [Nat.succ_mul, ← add_assoc]
      obtain ⟨i,u,v,w⟩ := h (N+j*L) (by omega)
      have mono (z : ℕ → ℕ) : count z (N+j*L) ≤ count z (N+j*L+L) :=
        card_le_card (filter_subset_filter _ (range_mono (by omega)))
      by_cases e : 1 < g i
      · have := more g u v e
        have := mono f
        omega
      · have := more f u v (w (by omega))
        have := mono g
        omega
  obtain ⟨M,hM⟩ := eventually_atTop.1 (thin (L+1))
  have lp : 0 < L := by
    obtain ⟨i,u,v,_⟩ := h N le_rfl
    omega
  have j := Nat.le_mul_of_pos_right (M+N) lp
  have bad := (Nat.mul_le_mul_right (L+1) (bound (M+N))).trans_lt
    (hM (N+(M+N)*L) (by omega))
  nlinarith

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (many : ∃ k : ℕ, ∀ N, ∃ n ≥ N, n ≤ count (shared b) n*k) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨u,v,g,_,_,thin⟩ := necessary b hb lim rat
  obtain ⟨k,h⟩ := many
  obtain ⟨N,r⟩ := eventually_atTop.1 (thin k)
  obtain ⟨n,d,e⟩ := h N
  exact (r n d).not_ge (e.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

#print axioms clean
#print axioms irrational
end Density263

namespace Density263
open Filter Topology ReducedSeries263

/-- All lengths use one sequence of reduced states. The divisibility and
character tests hold on the same intervals with the same observations. -/
theorem simultaneous (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ u v : ℕ → ℕ, (∀ n, (u n).Coprime (v n) ∧ 0 < v n ∧
      (u n:ℝ) = v n * (∑' j : ℕ, (1:ℝ) / b (n+j))) ∧ ∀ N L : ℕ, ∃ a ≥ N, ∀ i, a ≤ i → i < a+L →
      shared b i = 1 ∧ b i*u i = v i + u (i+1) ∧ v (i+1) = b i*v i ∧
      b i ^ 2 ∣ v (i+1)+b i*u (i+1) ∧
      (∀ m : ℕ, m ∣ u (i+1) →
        jacobiSym ((u (i+2):ℤ)-u (i+1)) m = jacobiSym ((u (i+1):ℤ)-u i) m) := by
  obtain ⟨u,v,g,cp,step,thin⟩ := necessary b hb lim rat
  refine ⟨u,v,cp,fun N L => ?_⟩
  obtain ⟨a,ha,ok⟩ := clean g (shared b) thin N (L+1)
  have one (i : ℕ) (l : a ≤ i) (r : i < a+(L+1)) : g i = 1 := by
    have := (ok i l r).1
    have := (step i).1
    omega
  refine ⟨a,ha,fun i l r => ?_⟩
  obtain ⟨_,e,f⟩ := step i
  have t := (step (i+1)).2.1
  rw [one i l (by omega),one_mul] at e f
  rw [one (i+1) (by omega) (by omega),one_mul] at t
  have sp : 0 < shared b i := Nat.gcd_pos_of_pos_right _ (hb i)
  have sl := (ok i l (by omega)).2
  refine ⟨by omega,e,f.symm,⟨u i,by rw [← f, ← mul_add, ← e]; ring⟩,?_⟩
  intro m dm
  have unit : (b i).Coprime m := ((cp (i+1)).1.symm.of_dvd_left
    (show b i ∣ v (i+1) from ⟨v i,f.symm⟩)).of_dvd_right dm
  have eq : b i^2*u i+u (i+2) = (b i+b (i+1))*u (i+1) := by
    linear_combination b i*e - t + f
  apply Jump263.jacobi (b i) (b (i+1)) (u i) (u (i+2)) (u (i+1)) m dm
  · exact_mod_cast eq
  · simpa [Int.gcd] using (show Nat.gcd (b i) m = 1 from unit)

#print axioms simultaneous
end Density263
