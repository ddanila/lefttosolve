import CenterDivisor
import Horizon

/-! Exact integer trap using just the reduced partial sum and next input. -/
namespace PrefixTrap263
open Filter Topology Finset Joint263 PrefixScale263 ReducedSeries263
  OMA.R_Erdos263_erdos_263_parts_i_R2

def guess (b : ℕ → ℕ) (q i : ℕ) := q*D b i / b i + 1
def pass (b : ℕ → ℕ) (q i : ℕ) :=
  b i ≤ q*D b i ∧ D b i ∣ q*P b i + guess b q i

variable {b u v g U : ℕ → ℕ} (hb : ∀ i, 0 < b i)
  (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
include hb lim

theorem dominate (C : ℕ) : ∀ᶠ i in atTop, C*2^i < b i := by
  filter_upwards [lim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    eventually_ge_atTop (2*C+1)] with i near big
  have t : 2^2^i < 2*b i := by
    unfold A at near
    exact_mod_cast (div_lt_iff₀ (by exact_mod_cast hb i : (0:ℝ) < b i)).mp near
  have e : 2*i ≤ 2^i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [pow_succ]
    have := j.lt_two_pow_self
    omega
  have r : 2*C ≤ 2^i := by have := i.lt_two_pow_self; omega
  have s := Nat.pow_le_pow_right (show 0 < 2 by decide) e
  rw [two_mul,pow_add] at s
  have l := (Nat.mul_le_mul_right (2^i) r).trans s
  rw [mul_assoc] at l
  omega

theorem recover (o : Orbit b u v g U) :
    ∀ᶠ i in atTop, guess b (v 0) i = Z b (u 0) (v 0) i ∧ pass b (v 0) i := by
  filter_upwards [Horizon263.prefixSmall o 1,dominate hb lim (v 0^2),
    o.escape.eventually (eventually_ge_atTop 2)] with i small big large
  obtain ⟨e,hu,hv,_,_,div⟩ := normalize hb o i
  let h := H b (u 0) (v 0) i
  let z := Z b (u 0) (v 0) i
  have hp : 0 < h := Nat.pos_of_mul_pos_right (show 0 < h*v i by
    rw [show h*v i = _ from hv]; exact Nat.mul_pos (o.data 0).2.1 (reduced hb i).1)
  have zp : 2 ≤ z := large.trans (by unfold z; rw [← hu]; exact Nat.le_mul_of_pos_left _ hp)
  have up : 0 < u (i+1) := Nat.pos_of_mul_pos_right
    (show 0 < u (i+1)*U (i+1) from o.flow.hp _)
  have x : 0 < h*(g i*u (i+1)) := Nat.mul_pos hp (Nat.mul_pos (o.move i).1 up)
  rw [pow_one,prod_range_succ,mul_assoc] at small
  have y : h*(g i*u (i+1)) < b i := by
    have low : 0 < ∏ j ∈ range i, g j := prod_pos fun j _ => (o.move j).1
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_dvd (pow_pos (o.data 0).2.1 2) div)
      ((Nat.le_mul_of_pos_left _ low).trans small.le)) big
  have a : b i*z = v 0*D b i + h*(g i*u (i+1)) := by
    unfold z h
    rw [← hu,← hv,mul_left_comm,(o.move i).2.1,mul_add]
  have r : guess b (v 0) i = z := by
    unfold guess
    have prev : z-1+1 = z := by omega
    have t : v 0*D b i / b i = z-1 := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm,Nat.mul_sub,mul_one]
        omega
      rw [prev,mul_comm z]
      omega
    omega
  refine ⟨r,?_,?_⟩
  · have := Nat.mul_le_mul_left (b i) zp
    omega
  rw [r,add_comm]
  exact ⟨u 0,by unfold z; rw [e,mul_comm]⟩

theorem rational (q : ℕ) (qp : 0 < q) (hits : ∃ᶠ i in atTop, pass b q i) :
    ¬ Irrational (∑' i, (1:ℝ)/b i) := by
  intro irr
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have sm : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  let X := (q:ℝ)*(∑' i, (1:ℝ)/b i)
  let Y (n : ℕ) := (q:ℝ)*∑ j ∈ range n, (1:ℝ)/b j
  have t : Tendsto Y atTop (𝓝 X) := sm.hasSum.tendsto_sum_nat.const_mul _
  have s : Tendsto (fun i => (2:ℝ)*q/b i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (CenterDivisor263.large hb lim))
  have top : Tendsto (fun i => Y i + (2:ℝ)*q/b i) atTop (𝓝 X) := by
    simpa only [add_zero] using t.add s
  have xp : 0 ≤ X := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have xl : (⌊X⌋₊:ℝ) < X := (Nat.floor_le xp).lt_of_ne ((irr.natCast_mul qp.ne').ne_nat _).symm
  obtain ⟨i,⟨size,k,eq⟩,lo,hi⟩ := (hits.and_eventually
    ((t.eventually (lt_mem_nhds xl)).and (top.eventually (gt_mem_nhds (Nat.lt_floor_add_one X))))).exists
  have dp : (0:ℝ) < D b i := by exact_mod_cast (reduced hb i).1
  have bp : (0:ℝ) < b i := by exact_mod_cast hb i
  have a : (q:ℝ)*P b i + guess b q i = D b i * (k:ℝ) := by exact_mod_cast eq
  rw [(reduced hb i).2.2] at a
  have e : (k:ℝ) = Y i + (guess b q i:ℝ)/D b i := by
    unfold Y
    field_simp
    linarith
  have kp : (⌊X⌋₊:ℝ) < k := by rw [e]; exact lo.trans_le (le_add_of_nonneg_right (by positivity))
  have cap : guess b q i * b i ≤ 2*q*D b i := by
    unfold guess
    rw [add_mul,one_mul,mul_assoc]
    have := Nat.div_mul_le_self (q*D b i) (b i)
    omega
  have r : (guess b q i:ℝ)/D b i ≤ 2*q/b i := by
    apply (div_le_div_iff₀ dp bp).mpr
    exact_mod_cast cap
  have ku : (k:ℝ) < (⌊X⌋₊:ℝ)+1 := by rw [e]; exact lt_of_le_of_lt (add_le_add_right r _) hi
  have := (by exact_mod_cast kp : ⌊X⌋₊ < k)
  have := (by exact_mod_cast ku : k < ⌊X⌋₊+1)
  omega

theorem criterion :
    ¬ Irrational (∑' i, (1:ℝ)/b i) ↔ ∃ q : ℕ, 0 < q ∧ ∃ᶠ i in atTop, pass b q i := by
  constructor
  · intro rat
    obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
    exact ⟨v 0,(o.data 0).2.1,((recover hb lim o).mono (fun _ x => x.2)).frequently⟩
  rintro ⟨q,qp,hits⟩
  exact rational hb lim q qp hits

#print axioms dominate
#print axioms recover
#print axioms rational
#print axioms criterion
end PrefixTrap263
