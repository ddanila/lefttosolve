import Orbit

/-! A finite-prefix target equivalent to the original question for a fixed b.
One multiplier must work on an entire tail. -/
namespace Compatibility263
open Filter Topology ReducedSeries263 OMA.R_Erdos263_erdos_263_parts_i_R2

def prodB (b : ℕ → ℕ) (n : ℕ) := ∏ j ∈ Finset.range n, b j

/-- Distance, before taking absolute values, of the predicted quantity
to a chosen multiple of b n. -/
noncomputable def defect (b : ℕ → ℕ) (q : ℕ) (J : ℕ → ℤ) (n : ℕ) : ℝ :=
  (q:ℝ)*prodB b n*(1+(b n:ℝ)/b (n+1)) - b n*(J n:ℝ)

private theorem rigidity (b D : ℕ → ℕ) (J : ℕ → ℤ) (U : ℕ → ℝ)
    (hb : ∀ i, 0 < b i) (large : Tendsto (fun i => (b i:ℝ)) atTop atTop)
    (recU : ∀ i, (b i:ℝ)*U i = D i+U (i+1))
    (c : ℝ) (_cp : 0 < c) (cl : c < 1)
    (bound : ∀ᶠ n in atTop, |(b n:ℝ)*(U n-J n)| ≤ c) :
    ∃ n, U n = J n := by
  let e (i : ℕ) := U i-(J i:ℝ)
  have zero : Tendsto (fun i => |e i|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_const_nhds (x := c)).div_atTop large)
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [bound] with i hi
    have pos : 0 < (b i:ℝ) := by exact_mod_cast hb i
    rw [abs_mul,abs_of_pos pos,mul_comm] at hi
    exact (le_div_iff₀ pos).mpr hi
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (bound.and ((zero.comp (tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (sub_pos.mpr cl))))
  have mono : ∀ i ≥ N, |e i| ≤ |e (i+1)| := by
    intro i hi
    obtain ⟨x,y⟩ := hN i hi
    change |e (i+1)| < 1-c at y
    let z : ℤ := D i+J (i+1)-(b i:ℤ)*J i
    have eq : (z:ℝ) = b i*e i-e (i+1) := by
      unfold z e
      push_cast
      linarith [recU i]
    have close : |(z:ℝ)| < 1 := by
      rw [eq]
      exact (abs_sub _ _).trans_lt (by unfold e at *; linarith)
    rw [abs_lt] at close
    have lo : -1 < z := by exact_mod_cast close.1
    have up : z < 1 := by exact_mod_cast close.2
    rw [show z = 0 by omega,Int.cast_zero] at eq
    rw [← sub_eq_zero.mp eq.symm,abs_mul,abs_of_pos (by exact_mod_cast hb i : (0:ℝ) < b i)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hb i)
  have low : ∀ i ≥ N, |e N| ≤ |e i| := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (mono i hi)
  have := ge_of_tendsto zero (eventually_atTop.2 ⟨N,low⟩)
  exact ⟨N,sub_eq_zero.mp (abs_nonpos_iff.mp this)⟩

theorem criterion (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    ¬ Irrational (∑' n, (1:ℝ) / b n) ↔
      ∃ (q : ℕ) (J : ℕ → ℤ) (c : ℝ), 0 < q ∧ 0 < c ∧ c < 1 ∧
        ∀ᶠ i in atTop, |defect b q J i| ≤ c := by
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  let T (n : ℕ) := ∑' k : ℕ, (1:ℝ) / (b (n+k) : ℝ)
  have pt (n : ℕ) : 0 < T n := by
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n+k) : ℝ)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hsum
    exact hs.tsum_pos (fun _ => by positivity) 0 (div_pos one_pos (by exact_mod_cast hb _))
  have rt (n : ℕ) : T n = (1:ℝ) / b n + T (n+1) := by
    simpa [T,Nat.add_assoc] using Erdos263P1Lcm.tail_eq hsum n
  let D (q n : ℕ) := q * prodB b n
  let U (q n : ℕ) := (D q n:ℝ)*T n
  let R (q n : ℕ) := (D q n:ℝ)*T (n+1)
  have dp (q : ℕ) (hq : 0 < q) (n : ℕ) : 0 < D q n :=
    Nat.mul_pos hq (Finset.prod_pos fun i _ => hb i)
  have rd (q n : ℕ) : D q (n+1) = D q n*b n := by
    simp [D,prodB,Finset.prod_range_succ,mul_assoc]
  have zero (q : ℕ) (hq : 0 < q) : Tendsto (R q) atTop (𝓝 0) :=
    Orbit263.remainder (fun i => b i) (fun i => D q i) T (fun i => by exact_mod_cast dp q hq i) pt
      (fun i => by rw [rd,Nat.cast_mul]) inv (OMA263B.a_mul_T_tendsto_one b hb lim hsum)
  have recU (q i : ℕ) : (b i:ℝ)*U q i = D q i+U q (i+1) := by
    have pb : (0:ℝ)<b i := by exact_mod_cast hb i
    unfold U
    rw [rd,rt i]
    push_cast
    field_simp
  have identity (q : ℕ) (J : ℕ → ℤ) (i : ℕ) :
      (b i:ℝ)*(U q i-J i) = defect b q J i + R q (i+1) := by
    rw [mul_sub,recU]
    unfold U R defect
    rw [rt (i+1),rd]
    unfold D
    push_cast
    ring
  constructor
  · intro rat
    obtain ⟨r,hr⟩ := not_not.mp (show ¬ ¬ ∃ r : ℚ, (r:ℝ) = ∑' n, (1:ℝ) / b n from rat)
    have hq : 0 < r.den := r.pos
    have t0 : T 0 = (r.num:ℝ) / r.den := by simpa [T,Rat.cast_def] using hr.symm
    have pd (i n : ℕ) (hi : i<n) : b i ∣ prodB b n :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    have ints (n : ℕ) : ∃ z : ℤ, U r.den n = (z:ℝ) := by
      obtain ⟨z,hz⟩ := Erdos263Integrality.y_int (L := prodB b) hb pd rt hq t0 n
      refine ⟨z,?_⟩
      unfold U D
      rw [Nat.cast_mul]
      exact hz
    choose J hj using ints
    refine ⟨r.den,J,1/2,hq,by norm_num,by norm_num,?_⟩
    filter_upwards [Metric.tendsto_nhds.mp ((zero _ hq).comp (tendsto_add_atTop_nat 1))
      (1/2) (by norm_num)] with i hi
    have e := identity r.den J i
    rw [hj,sub_self,mul_zero] at e
    rw [show defect b r.den J i = -R r.den (i+1) by linarith,abs_neg]
    simpa [Real.dist_eq] using hi.le
  · rintro ⟨q,J,c,hq,cp,cl,h⟩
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
    have bound : ∀ᶠ i in atTop, |(b i:ℝ)*(U q i-J i)| ≤ (1+c)/2 := by
      filter_upwards [h,Metric.tendsto_nhds.mp ((zero q hq).comp (tendsto_add_atTop_nat 1))
        ((1-c)/2) (by linarith)] with i a e
      simp only [Function.comp_apply,Real.dist_eq,sub_zero] at e
      rw [identity]
      exact (abs_add_le _ _).trans (by linarith)
    obtain ⟨n,hn⟩ := rigidity b (D q) J (U q) hb large (recU q) _
      (by linarith) (by linarith) bound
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
    have dn : (D q n:ℝ) ≠ 0 := by exact_mod_cast (dp q hq n).ne'
    obtain ⟨r,hr⟩ := rational n ⟨(J n:ℚ)/(D q n:ℚ),by
      push_cast
      rw [← hn]
      unfold U
      field_simp⟩
    intro irr
    exact irr ⟨r,by simpa [T] using hr⟩

#print axioms criterion
end Compatibility263
