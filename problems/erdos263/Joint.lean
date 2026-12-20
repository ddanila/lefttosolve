import Budget
import Density
import RecordSeries

/-! One common choice of reduced and LCM observations on all horizons. -/
namespace Joint263
open Filter Topology Finset Budget263 Density263 RecordSeries263 ReducedSeries263
  OMA.R_Erdos263_erdos_263_parts_i_R2

noncomputable def tail (b : ℕ → ℕ) (i : ℕ) := ∑' j : ℕ, (1:ℝ) / b (i+j)
noncomputable def rate (b : ℕ → ℕ) (i : ℕ) := b i * tail b (i+1) / tail b i
def height (u U : ℕ → ℕ) (i : ℕ) := u i * U i
def cost (g b : ℕ → ℕ) (i : ℕ) := g i * shared b i

structure Orbit (b u v g U : ℕ → ℕ) : Prop where
  data : ∀ i, (u i).Coprime (v i) ∧ 0 < v i ∧ (u i:ℝ) = v i * tail b i
  move : ∀ i, 0 < g i ∧ b i*u i = v i + g i*u (i+1) ∧ b i*v i = g i*v (i+1)
  scale : ∃ q : ℕ, 0 < q ∧ ∀ i, (U i:ℝ) = q*lcmB b i*tail b i
  ru : ∀ i, (g i:ℝ)*u (i+1) = rate b i * u i
  flow : Flow (height u U) (cost g b) (rate b)
  limit : Tendsto (rate b) atTop (𝓝 1)
  escape : Tendsto u atTop atTop
  escU : Tendsto U atTop atTop
  record : ∀ B : ℕ, ∃ M P, ∀ a ≥ M, ∀ n ≥ a, U n ≤ U a + P+B +
      P * Records263.score (fun i => U (max a i)) B (U n) a n
  alternative : ∀ K N : ℕ, (∃ i ≥ N, u i + K < u (i+1)) ∨
    ∃ i ≥ N, ∃ p > K, p.Prime ∧ p ∣ v i ∧ ¬ p ∣ v (i+1) ∧ p ∣ b i ∧ p^2 ∣ g i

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
    ∃ u v g U, Orbit b u v g U := by
  obtain ⟨u,v,g,hv,hg,esc,_,alt⟩ := ReducedSeries263.necessary b hb lim rat
  obtain ⟨q,U,qp,escU,_,hu,records⟩ := RecordSeries263.necessary b hb lim rat
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hs : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  have pt (i : ℕ) : 0 < tail b i := by
    have s : Summable (fun k : ℕ => (1:ℝ) / (b (i+k) : ℝ)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff i).mpr hs
    exact s.tsum_pos (fun _ => by positivity) 0 (div_pos one_pos (by exact_mod_cast hb _))
  have pp (n : ℕ) : 0 < lcmB b n := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have ru (i : ℕ) : (g i:ℝ)*u (i+1) = rate b i * u i := by
    have e : (b i:ℝ)*v i = g i*(v (i+1):ℝ) := by exact_mod_cast (hg i).2.2
    rw [(hv i).2.2,(hv (i+1)).2.2,← mul_assoc,← e]
    unfold rate tail
    have t := pt i
    unfold tail at t
    field_simp
  have rU (i : ℕ) : (shared b i:ℝ)*U (i+1) = rate b i * U i := by
    have pe : lcmB b (i+1) = Nat.lcm (lcmB b i) (b i) := by
      simp [lcmB,range_add_one,Finset.lcm_insert,Nat.lcm_comm]
      rfl
    have e : (shared b i:ℝ)*lcmB b (i+1) = lcmB b i*(b i:ℝ) := by
      rw [pe]
      exact_mod_cast Nat.gcd_mul_lcm (lcmB b i) (b i)
    rw [hu,hu,← mul_assoc, mul_left_comm (shared b i:ℝ),e]
    unfold rate tail
    have t := pt i
    unfold tail at t
    field_simp
  refine ⟨u,v,g,U,fun i => ⟨(hv i).2.1,(hv i).1,(hv i).2.2⟩,hg,⟨q,qp,hu⟩,ru,
    ⟨?_,?_,?_,?_⟩,ratio b (tail b) inv (OMA263B.a_mul_T_tendsto_one b hb lim hs),esc,escU,?_,alt⟩
  · intro i
    have x : (0:ℝ) < u i := by
      rw [(hv i).2.2]; exact mul_pos (by exact_mod_cast (hv i).1) (pt i)
    have y : (0:ℝ) < U i := by
      rw [hu]; exact mul_pos (by have := pp i; positivity) (pt i)
    exact Nat.mul_pos (by exact_mod_cast x) (by exact_mod_cast y)
  · exact fun i => Nat.mul_pos (hg i).1 (Nat.gcd_pos_of_pos_right _ (hb i))
  · exact fun i => div_pos (mul_pos (by exact_mod_cast hb i) (pt _)) (pt _)
  · intro i
    unfold height cost
    push_cast
    rw [mul_mul_mul_comm,ru,rU]
    ring
  · intro B
    obtain ⟨M,P,_,_,r⟩ := records B
    exact ⟨M,P,r⟩

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem interval {m L : ℕ} (low : Low (height u U) m) {R : ℝ}
    (cap : ∀ i ∈ Ico m (m+L), rate b i ≤ R) (small : R^(2*L) < 2) :
    ∀ i ∈ Ico m (m+L), g i = 1 ∧ shared b i = 1 := by
  intro i hi
  have e := Budget263.clean h.flow low cap small i hi
  unfold cost at e
  have d := Nat.le_of_dvd (by decide : 0 < 1) (show g i ∣ 1 by rw [← e]; exact dvd_mul_right _ _)
  have := (h.move i).1
  have z : g i = 1 := by omega
  rw [z,one_mul] at e
  exact ⟨z,e⟩

theorem rise {m : ℕ} (low : Low (height u U) m) (big : 1 < u m)
    {R : ℝ} (cap : rate b m ≤ R) (small : R^2 < 2) :
    u m < u (m+1) ∧ 1 ≤ (R-1)*(u m:ℝ) := by
  have c := interval h (L := 1) low (R := R)
    (fun i hi => by have := mem_Ico.mp hi; have : i = m := (by omega); rwa [this])
    small m (by simp)
  have f := h.flow.step m
  rw [cost,c.1,c.2] at f
  norm_num at f
  have p := h.flow.hp m
  have a : (height u U m:ℝ) ≤ height u U (m+1) := by exact_mod_cast low _ (by omega)
  have l : 1 ≤ rate b m := by
    have s : 1 ≤ rate b m ^ 2 := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < height u U m by exact_mod_cast p)
      rw [one_mul,← f]
      exact a
    nlinarith [h.flow.rp m]
  have e := h.ru m
  rw [c.1,Nat.cast_one,one_mul] at e
  have w : u m ≤ u (m+1) := by
    exact_mod_cast (show (u m:ℝ) ≤ u (m+1) by rw [e]; nlinarith)
  have ne : u m ≠ u (m+1) := by
    intro eq
    have dv : u m ∣ v m := by
      have z := (h.move m).2.1
      rw [← eq] at z
      exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp (z ▸ dvd_mul_left _ _)
    have := (h.data m).1
    unfold Nat.Coprime at this
    rw [Nat.gcd_eq_left dv] at this
    omega
  have t : u m < u (m+1) := lt_of_le_of_ne w ne
  have j : (u m:ℝ)+1 ≤ u (m+1) := by exact_mod_cast t
  exact ⟨t,by nlinarith [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α := ℝ) (u m))]⟩

#print axioms necessary
#print axioms interval
#print axioms rise
end Joint263
