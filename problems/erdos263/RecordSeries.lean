import Records
import Orbit

/-! Transfer from rational tails to the clipped LCM record inequality. -/
namespace RecordSeries263
open Filter Topology ReducedSeries263 Records263 OMA.R_Erdos263_erdos_263_parts_i_R2

def lcmB (b : ℕ → ℕ) (n : ℕ) := (Finset.range n).lcm b
noncomputable def W (b : ℕ → ℕ) (n : ℕ) : ℝ := (lcmB b n:ℝ)/b n

private lemma ratio (b : ℕ → ℕ) (T : ℕ → ℝ)
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (prodT : Tendsto (fun i : ℕ => ((2 ^ 2 ^ i : ℕ) : ℝ) * T i) atTop (𝓝 1)) :
    Tendsto (fun i => (b i : ℝ) * T (i+1) / T i) atTop (𝓝 1) := by
  have h := (lim.mul (prodT.comp (tendsto_add_atTop_nat 1))).div prodT one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply, Function.comp_apply, pow_succ (2 : ℕ) i, pow_mul, Nat.cast_pow]
  field_simp

theorem nearLast (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ (q : ℕ) (U : ℕ → ℕ), 0 < q ∧ Tendsto U atTop atTop ∧
      Tendsto (fun i => (U i:ℝ)-q*W b i) atTop (𝓝 0) ∧
      (∀ i, (U i:ℝ) = (q:ℝ)*lcmB b i*(∑' k : ℕ, (1:ℝ)/b (i+k))) ∧
      ∀ B : ℕ, (∃ C : ℕ, ∀ᶠ N in atTop, ∃ i ≥ N, U i ≤ U N+C ∧ U i+B < U (i+1) ∧ ∀ j > i, U i < U j) ∧
        ∃ m P, B < P ∧ (∀ a ≥ m, ∀ n ≥ a, ∀ Y,
        min Y (peak U n) ≤ peak U a + P+B + P * score U B Y a n) ∧
        ∀ a ≥ m, ∀ n ≥ a, U n ≤ U a + P+B +
        P * score (fun i => U (max a i)) B (U n) a n := by
  obtain ⟨r,hr⟩ := not_not.mp (show ¬ ¬ ∃ r : ℚ, (r:ℝ) = ∑' n, (1:ℝ) / b n from rat)
  have hq : 0 < r.den := r.pos
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  let T (n : ℕ) := ∑' k : ℕ, (1:ℝ) / (b (n+k) : ℝ)
  let P := lcmB b
  let D (n : ℕ) := r.den * P n
  have pt (n : ℕ) : 0 < T n := by
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n+k) : ℝ)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hsum
    exact hs.tsum_pos (fun _ => by positivity) 0 (div_pos one_pos (by exact_mod_cast hb _))
  have rt (n : ℕ) : T n = (1:ℝ) / b n + T (n+1) := by
    simpa [T,Nat.add_assoc] using Erdos263P1Lcm.tail_eq hsum n
  have t0 : T 0 = (r.num:ℝ) / r.den := by simpa [T,Rat.cast_def] using hr.symm
  have pp (n : ℕ) : 0 < P n := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have dp (n : ℕ) : 0 < D n := Nat.mul_pos hq (pp _)
  have pd (i n : ℕ) (hi : i < n) : b i ∣ P n := Erdos263P1Lcm.b_dvd_L hi
  have ints (n : ℕ) : ∃ x : ℕ, (x:ℝ) = D n * T n := by
    obtain ⟨z,hz⟩ := Erdos263Integrality.y_int (L := P) hb pd rt hq t0 n
    have e : (D n : ℝ)*T n = z := by unfold D; rw [Nat.cast_mul]; exact hz
    have zp : (0:ℝ) < z := e ▸ mul_pos (by exact_mod_cast dp n) (pt n)
    refine ⟨z.toNat,?_⟩
    rw [e]
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast zp.le)
  choose U hx using ints
  have tail : Tendsto (fun n => A n * T n) atTop (𝓝 1) :=
    OMA263B.a_mul_T_tendsto_one b hb lim hsum
  have escape : Tendsto U atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    have small := Metric.tendsto_nhds.mp (ratio b T inv tail) (1/((K:ℝ)+1)) (by positivity)
    filter_upwards [small,Prefix263.gap b T hb pt rt inv tail] with n hn gap
    rw [Real.dist_eq,lt_div_iff₀ (by positivity : (0:ℝ) < K+1)] at hn
    have bound := gap (D n) (dp n) (U n) (by simpa using (hx n).symm)
    push_cast at bound
    by_contra! h
    have lt : (U n:ℝ) < K := by exact_mod_cast h
    nlinarith [abs_nonneg ((b n:ℝ)*T (n+1)/T n - 1)]
  have pe (i : ℕ) : P (i+1) = Nat.lcm (P i) (b i) := by
    simp [P,lcmB,Finset.range_add_one,Finset.lcm_insert,Nat.lcm_comm]
    rfl
  let g := fun i => Nat.gcd (P i) (b i)
  have de (i : ℕ) : g i*D (i+1) = D i*b i := by
    unfold D
    rw [pe,mul_left_comm,show g i * Nat.lcm (P i) (b i) = _ from Nat.gcd_mul_lcm _ _,mul_assoc]
  have pb (i : ℕ) : (0:ℝ) < b i := by exact_mod_cast hb i
  have up (i : ℕ) : (0:ℝ) < D i := by exact_mod_cast dp i
  have eq (i : ℕ) : (g i:ℝ)*U (i+1) = D i*(b i:ℝ)*T (i+1) := by
    rw [hx,← mul_assoc,← Nat.cast_mul,de,Nat.cast_mul]
  have rise : ∀ᶠ i in atTop, U i < U (i+1) →
      (P i).Coprime (b i) ∧ ∀ d, d ∣ P i → d ∣ U i → d ∣ U (i+1) := by
    filter_upwards [(ratio b T inv tail).eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))]
      with i small h
    have low : g i*U (i+1) < 2*U i := by
      suffices (g i:ℝ)*U (i+1) < 2*U i by exact_mod_cast this
      rw [eq,hx]
      linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ (pt i)).mp small) (up i)]
    have one : g i = 1 := by
      have hp : 0 < g i := Nat.gcd_pos_of_pos_left _ (pp _)
      by_contra ne
      have := Nat.mul_le_mul_right (U (i+1)) (show 2 ≤ g i by omega)
      omega
    refine ⟨one,?_⟩
    intro d dh du
    have E : D i + U (i+1) = b i * U i := by
      have e := eq i
      rw [one,Nat.cast_one,one_mul] at e
      suffices (D i:ℝ)+U (i+1) = b i*(U i:ℝ) by exact_mod_cast this
      rw [e,hx,rt i]
      have := pb i
      field_simp
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right dh r.den)).mp
      (E.symm ▸ dvd_mul_of_dvd_right du (b i))
  have large : Tendsto b atTop atTop := by
    have big : Tendsto A atTop atTop := by
      unfold A
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
    refine tendsto_atTop.2 fun C => ?_
    filter_upwards [lim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
      big.eventually (eventually_ge_atTop (2*(C:ℝ)))] with i l r
    exact_mod_cast (show (C:ℝ) ≤ b i by linarith [(div_lt_iff₀ (pb i)).mp l])
  have chain (i j : ℕ) (ij : i ≤ j) : P i ∣ P j :=
    Finset.lcm_dvd fun x hx => pd x j ((Finset.mem_range.mp hx).trans_le ij)
  refine ⟨r.den,U,hq,escape,?_,?_,Records263.nearLast P U b chain
    (fun i => pd i _ (by omega)) pp large escape rise⟩
  · let Q (n : ℕ) := r.den * ∏ j ∈ Finset.range n, b j
    have qp (i : ℕ) : 0 < (Q i:ℝ) := by
      exact_mod_cast Nat.mul_pos hq (Finset.prod_pos (s := Finset.range i) (f := b) fun j _ => hb j)
    have z := Orbit263.remainder (fun i => b i) (fun i => Q i) T qp pt
      (fun i => by simp [Q,Finset.prod_range_succ,mul_assoc]) inv tail
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
    all_goals
      filter_upwards with i
      have iden : (U i:ℝ)-r.den*W b i = D i*T (i+1) := by
        rw [hx,rt i]
        unfold W D P
        push_cast
        ring
      rw [iden]
    · exact (mul_pos (up _) (pt _)).le
    · have d : P i ∣ ∏ j ∈ Finset.range i, b j :=
        Finset.lcm_dvd fun _ h => Finset.dvd_prod_of_mem _ h
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.mul_le_mul_left r.den (Nat.le_of_dvd (Finset.prod_pos fun j _ => hb j) d) : D i ≤ Q i)) (pt _).le
  · intro i
    rw [hx]
    unfold D P T
    rw [Nat.cast_mul]

theorem withLast (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ (q : ℕ) (U : ℕ → ℕ), 0 < q ∧ Tendsto U atTop atTop ∧
      Tendsto (fun i => (U i:ℝ)-q*W b i) atTop (𝓝 0) ∧
      (∀ i, (U i:ℝ) = (q:ℝ)*lcmB b i*(∑' k : ℕ, (1:ℝ)/b (i+k))) ∧
      ∀ B : ℕ, (∀ N : ℕ, ∃ i ≥ N, U i + B < U (i+1) ∧ (∀ j > i, U i < U j)) ∧
        ∃ m P, B < P ∧ (∀ a ≥ m, ∀ n ≥ a, ∀ Y,
        min Y (peak U n) ≤ peak U a + P+B + P * score U B Y a n) ∧
        ∀ a ≥ m, ∀ n ≥ a, U n ≤ U a + P+B +
        P * score (fun i => U (max a i)) B (U n) a n := by
  obtain ⟨q,U,p,e,z,f,h⟩ := nearLast b hb lim rat
  refine ⟨q,U,p,e,z,f,fun B => ⟨fun n => ?_,(h B).2⟩⟩
  obtain ⟨_,near⟩ := (h B).1
  obtain ⟨a,ha,i,hi,_,jump,last⟩ := ((eventually_ge_atTop n).and near).exists
  exact ⟨i,ha.trans hi,jump,last⟩

theorem necessary (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ (q : ℕ) (U : ℕ → ℕ), 0 < q ∧ Tendsto U atTop atTop ∧
      Tendsto (fun i => (U i:ℝ)-q*W b i) atTop (𝓝 0) ∧
      (∀ i, (U i:ℝ) = (q:ℝ)*lcmB b i*(∑' k : ℕ, (1:ℝ)/b (i+k))) ∧
      ∀ B : ℕ, ∃ m P, B < P ∧ (∀ a ≥ m, ∀ n ≥ a, ∀ Y,
        min Y (peak U n) ≤ peak U a + P+B + P * score U B Y a n) ∧
        ∀ a ≥ m, ∀ n ≥ a, U n ≤ U a + P+B +
        P * score (fun i => U (max a i)) B (U n) a n := by
  obtain ⟨q,U,p,e,z,f,h⟩ := withLast b hb lim rat
  exact ⟨q,U,p,e,z,f,fun B => (h B).2⟩

#print axioms nearLast
#print axioms withLast
#print axioms necessary
end RecordSeries263
