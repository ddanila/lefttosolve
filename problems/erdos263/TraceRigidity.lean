import PolynomialGap
import Seed

/-! A trace of small positive representatives determines all the
ratios. Expansion then distinguishes two possible starting inputs. -/
namespace TraceRigidity263
open Filter Finset Joint263 Topology ReducedSeries263 Aggregate263
  Expansion263 Triples263 PolynomialGap263

structure Trace (b Z : ℕ → ℕ) (m k M : ℕ) : Prop where
  follow : follows b Z m k
  slow : ∀ i, m ≤ i → i ≤ m+k → 8*Z (i+1) ≤ 9*Z i
  small : ∀ i, m ≤ i → i ≤ m+k → Z i^2 < M ∧ Z (i+1)^2 < M
  short : ∀ i, m ≤ i → i ≤ m+k → 16*(Z (i+1):ℝ) < 7*A i
  step : ∀ i, m ≤ i → i ≤ m+k → b i*Z i ≡ Z (i+1) [MOD M]

lemma cross {a b M : ℕ} (x : a^2 < M) (y : b^2 < M) : a*b < M := by
  rcases le_total a b with l|l
  · rw [sq] at y; exact (Nat.mul_le_mul_right _ l).trans_lt y
  rw [sq] at x; exact (Nat.mul_le_mul_left _ l).trans_lt x

lemma ratio {b c Z Y : ℕ → ℕ} {m k M i : ℕ}
    (l : Trace b Z m k M) (r : Trace c Y m k M)
    (mi : m ≤ i) (hi : i ≤ m+k) (same : b i ≡ c i [MOD M]) :
    Y i*Z (i+1) = Y (i+1)*Z i := by
  obtain ⟨a,d⟩ := l.small i mi hi
  obtain ⟨e,f⟩ := r.small i mi hi
  apply InputGap263.reconstruct (l.step i mi hi) _ (cross e d) (cross f a)
  rw [mul_comm]
  exact (same.mul_right _).trans (r.step i mi hi)

theorem transfer {b c Z Y : ℕ → ℕ} {m k M : ℕ}
    (l : Trace b Z m k M) (r : Trace c Y m k M)
    (same : ∀ i ∈ Icc m (m+k), b i ≡ c i [MOD M]) : follows c Z m k := by
  refine ⟨r.follow.1,?_⟩
  intro i mi hi
  have a := ratio l r mi hi.le (same i (mem_Icc.mpr ⟨mi,hi.le⟩))
  have d := ratio l r (show m ≤ i+1 by omega) hi (same (i+1) (mem_Icc.mpr ⟨by omega,hi⟩))
  obtain ⟨x,y,_,z,t,_⟩ := l.follow.2 i mi hi
  obtain ⟨_,p,_,_,_,e⟩ := r.follow.2 i mi hi
  refine ⟨x,y,?_,z,t,?_⟩
  · have s := l.short i mi hi.le
    have v := (r.follow.1 i mi hi.le).1
    exact_mod_cast (show 2*(Z (i+1):ℝ) < c i by linarith)
  apply Nat.eq_of_mul_eq_mul_left p
  linear_combination (norm := ring) Z (i+1)*e + (c i)^2*a - d

theorem unique {b c Z Y : ℕ → ℕ} {m k M : ℕ}
    (l : Trace b Z m k M) (r : Trace c Y m k M)
    (same : ∀ i ∈ Icc m (m+k), b i ≡ c i [MOD M])
    (late : ∀ i ≥ m, 18 ≤ A i)
    (long : A m/4 < (3/2:ℝ)^k * M) : b m = c m := by
  have w := width b c Z m k l.follow (transfer l r same) late
    (fun i mi hi => l.slow i mi hi.le)
  by_contra ne
  have dv := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (same m (mem_Icc.mpr ⟨le_rfl,by omega⟩)))
  have nz : 0 < ((c m:ℤ)-b m).natAbs := Int.natAbs_pos.mpr
    (sub_ne_zero.mpr (by exact_mod_cast Ne.symm ne))
  have bound : (M:ℝ) ≤ |(c m:ℝ)-b m| := by
    have z := Nat.le_of_dvd nz (Int.natAbs_dvd_natAbs.mpr dv)
    have v : (M:ℤ) ≤ |(c m:ℤ)-b m| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (show M ≤ ((c m:ℤ)-b m).natAbs by simpa using z)
    exact_mod_cast v
  exact long.not_ge ((mul_le_mul_of_nonneg_left bound (by positivity)).trans w)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem scaleBound (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (K s : ℕ) :
    ∀ᶠ m in atTop, ∀ n ≥ m, n-m ≤ K*2^m → ∀ i ∈ Icc m n,
      PolynomialGap263.top g u i ^ s < common v m n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (PolynomialGap263.small h ((s*2)*(K+1)))
  filter_upwards [eventually_ge_atTop N,Horizon263.huge h lim,Horizon263.survival h lim K 1]
    with m late big keep n mn len i hi
  obtain ⟨mi,inn⟩ := mem_Icc.mp hi
  have le : i ≤ 2^m*(K+1) := by
    rw [mul_add,mul_one,mul_comm (2^m) K]
    have := m.lt_two_pow_self
    omega
  have z := (hN i (late.trans mi)).trans_le (Nat.pow_le_pow_right (by decide) le)
  rw [pow_mul,pow_mul (2:ℕ)] at z
  have a : PolynomialGap263.top g u i ^ (s*2) < 2^2^m :=
    lt_of_not_ge fun bad => z.not_ge (Nat.pow_le_pow_left bad (K+1))
  have y := (keep n mn len).1
  rw [pow_one] at y
  rw [pow_mul] at a
  exact lt_of_not_ge fun bad => (a.trans_le big).not_ge ((y.le).trans (Nat.pow_le_pow_left bad 2))

theorem length (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) :
    ∀ᶠ m in atTop, ∀ k ≥ m, A m/4 < (3/2:ℝ)^k * common v m (m+k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Horizon263.globalBound h 4)
  filter_upwards [eventually_ge_atTop N,Horizon263.huge h lim] with m late big k mk
  have t := hN (m+k) (by omega) m (by omega)
  have f : (lost v m (m+k):ℝ)^4 < ((3/2:ℝ)^k)^4 := calc
    _ < (2:ℝ)^(m+k) := by exact_mod_cast t
    _ ≤ (2:ℝ)^(2*k) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by
      rw [pow_mul,← pow_mul (3/2:ℝ),mul_comm k,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have small : (lost v m (m+k):ℝ) < (3/2:ℝ)^k :=
    lt_of_not_ge fun bad => f.not_ge (pow_le_pow_left₀ (by positivity) bad 4)
  have e : (lost v m (m+k):ℝ)*common v m (m+k) = v m := by
    exact_mod_cast Nat.div_mul_cancel (commonDvd (v := v) (m := m) le_rfl (Nat.le_add_right m k))
  have z : A m ≤ (v m:ℝ) := by unfold A; exact_mod_cast big
  have a := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (α := ℝ) (common v m (m+k)))
  linarith [ap m]

lemma obs (i : ℕ) :
    b i*X g u i = G g i*v i + X g u (i+1) := by
  unfold X G
  rw [prod_range_succ,mul_assoc _ (g i),mul_left_comm,(h.move i).2.1,mul_add]

lemma fits (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, band b i ∧ 8*X g u (i+1) ≤ 9*X g u i ∧
      16*(X g u (i+1):ℝ) < 7*A i ∧
      pair (b i) (b (i+1)) (X g u i) (X g u (i+1)) (X g u (i+2)) := by
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have slow : ∀ᶠ i in atTop, 8*X g u (i+1) ≤ 9*X g u i := by
    filter_upwards [h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 9/8 by norm_num))]
      with i small
    have le : 8*(g i*u (i+1)) ≤ 9*u i := by
      exact_mod_cast (show 8*((g i:ℝ)*u (i+1)) ≤ 9*u i by
        rw [h.ru]; nlinarith [mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (α := ℝ) (u i))])
    unfold X G
    rw [prod_range_succ]
    rw [mul_assoc _ (g i),mul_left_comm 8,mul_left_comm 9]
    exact Nat.mul_le_mul_left _ le
  filter_upwards [inv.eventually (lt_mem_nhds (show (7:ℝ)/8 < 1 by norm_num)),
    inv.eventually (gt_mem_nhds (show (1:ℝ) < 9/8 by norm_num)),slow,
    (tendsto_add_atTop_nat 1).eventually slow,Horizon263.prefixSmall h 1,
    eventually_ge_atTop 4] with i l r a c s large
  have banded : band b i := by
    unfold band
    constructor <;> linarith [(lt_div_iff₀ (ap i)).mp l,(div_lt_iff₀ (ap i)).mp r]
  have short : 16*(X g u (i+1):ℝ) < 7*A i := by
    have big (j : ℕ) (hj : 4 ≤ j) : 4+j ≤ 2^j := by
      induction j,hj using Nat.le_induction with
      | base => decide
      | succ j hj ih => rw [pow_succ]; omega
    rw [pow_one] at s
    have bd : 16*X g u (i+1) < 2^2^i := calc
      _ < 2^4 * 2^i := Nat.mul_lt_mul_of_pos_left s (by decide)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (big i large)
    have v : 16*(X g u (i+1):ℝ) < A i := by unfold A; exact_mod_cast bd
    linarith [ap i]
  have pos (j : ℕ) : 0 < X g u j := Nat.mul_pos (gp h j) (up h j)
  change 8*X g u (i+2) ≤ 9*X g u (i+1) at c
  refine ⟨banded,a,short,pos _,pos _,?_,pos _,by have := pos (i+1); omega,?_⟩
  · exact_mod_cast (show 2*(X g u (i+1):ℝ) < b i by linarith [banded.1])
  have eq : G g (i+1)*v (i+1) = b i*(G g i*v i) := by
    rw [den h,den h,prod_range_succ]; ring
  linear_combination (norm := ring) (obs h (i+1)) - b i*(obs h i) + eq

theorem actual (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ k ≤ K*2^m, Trace b (X g u) m k (common v m (m+k)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (fits h lim)
  filter_upwards [eventually_ge_atTop N,scaleBound h lim K 2] with m late bd k len
  constructor
  · exact ⟨fun i mi _ => (hN i (late.trans mi)).1,fun i mi _ => (hN i (late.trans mi)).2.2.2⟩
  · exact fun i mi _ => (hN i (late.trans mi)).2.1
  · intro i mi hi
    have sm := bd (m+k) (by omega) (by omega) i (mem_Icc.mpr ⟨mi,hi⟩)
    unfold PolynomialGap263.top at sm
    exact ⟨(Nat.pow_le_pow_left (le_max_left _ _) 2).trans_lt sm,
      (Nat.pow_le_pow_left ((le_max_left _ _).trans (le_max_right _ _)) 2).trans_lt sm⟩
  · exact fun i mi _ => (hN i (late.trans mi)).2.2.1
  intro i mi hi
  rw [obs h]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
    (commonDvd (v := v) mi hi) (G g i))).add_right (X g u (i+1))

#print axioms ratio
#print axioms transfer
#print axioms unique
#print axioms scaleBound
#print axioms length
#print axioms actual
/-- For the actual common divisor a matching trace determines every
input in the interval, even if its observations have a different scale. -/
theorem rigidity (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ k ≥ m, k ≤ K*2^m → ∀ c Y : ℕ → ℕ,
      Trace c Y m k (common v m (m+k)) →
      (∀ i ∈ Icc m (m+k), b i ≡ c i [MOD common v m (m+k)]) →
      ∀ i ∈ Icc m (m+k), b i = c i := by
  filter_upwards [actual h lim K,length h lim,eventually_ge_atTop 4]
    with m live len big k mk short c Y r same
  have large (i : ℕ) (mi : m ≤ i) : 18 ≤ A i := by
    have le : 18 ≤ (2:ℕ)^2^i :=
      (show 18 ≤ (2:ℕ)^2^4 by decide).trans (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (big.trans mi)))
    unfold A
    exact_mod_cast le
  have l := live k short
  have f := transfer l r same
  intro i hi
  obtain ⟨mi,ik⟩ := mem_Icc.mp hi
  clear hi
  induction i,mi using Nat.le_induction with
  | base => exact unique l r same large (len k mk)
  | succ i mi ih =>
    obtain ⟨_,p,_,_,_,e⟩ := l.follow.2 i mi ik
    have a := (f.2 i mi ik).2.2.2.2.2
    rw [ih (by omega)] at e
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right p (e.trans a.symm))

#print axioms rigidity
end TraceRigidity263
