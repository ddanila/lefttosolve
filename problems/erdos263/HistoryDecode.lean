import HistoryRuns
import GapChain

/-! Read the history obstruction from consecutive inputs. No proposed total
or tail variables occur in the irrationality tests. -/
namespace HistoryDecode263
open Filter Finset Topology Joint263 HistoryPrimes263 HistoryWindow263 HistoryRuns263
  GapDecode263 GapChain263 ReducedSeries263

noncomputable def num (b : ℕ → ℕ) (i : ℕ) :=
  ((readCode b i).m - (readCode b i).c : ℤ).toNat

noncomputable def den (b : ℕ → ℕ) (i : ℕ) :=
  b i * num b i - (readCode b i).m

noncomputable def cost (b : ℕ → ℕ) (i : ℕ) :=
  let P := ∏ j ∈ range i, b j
  P / Nat.gcd P (den b i)

theorem reduce {P v q g : ℕ} (vp : 0 < v) (eq : g*v = q*P) :
    P / Nat.gcd P v ∣ g ∧ g ∣ q*(P / Nat.gcd P v) := by
  let d := Nat.gcd P v
  have dp : 0 < d := Nat.gcd_pos_of_pos_right _ vp
  have cut : g*(v/d) = q*(P/d) := by
    apply Nat.eq_of_mul_eq_mul_right dp
    rw [mul_assoc,mul_assoc,Nat.div_mul_cancel (show d ∣ v from Nat.gcd_dvd_right _ _),
      Nat.div_mul_cancel (show d ∣ P from Nat.gcd_dvd_left _ _)]
    exact eq
  have cp : (P/d).Coprime (v/d) := Nat.coprime_div_gcd_div_gcd dp
  exact ⟨cp.dvd_of_dvd_mul_right (cut.symm ▸ dvd_mul_left _ _ : P/d ∣ g*(v/d)),⟨_,cut.symm⟩⟩

variable {b u v g U : ℕ → ℕ} (hb : ∀ i, 0 < b i)
  (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include hb lim

theorem decoded (h : Orbit b u v g U) : ∀ᶠ i in atTop,
    num b i = u i ∧ den b i = v i ∧ cost b i ∣ G g i ∧ G g i ∣ v 0*cost b i := by
  filter_upwards [hits h hb lim] with i hi
  have a : num b i = u i := by
    unfold num
    rw [read_eq hi,(recover h i).1,Int.toNat_natCast]
  have d : den b i = v i := by
    unfold den
    rw [a,read_eq hi,(h.move i).2.1]
    exact Nat.add_sub_cancel _ _
  refine ⟨a,d,?_⟩
  unfold cost
  rw [d]
  exact reduce (h.data i).2.1 (identity h i)

omit hb lim in
theorem transfer {a f : ℕ → ℕ} {m n K : ℕ} (eq : ∀ i ≥ m, a i = f i)
    (r : rises a m n K) : rises f m n K := by
  intro j l w
  rw [← eq j l,← eq (j+1) (by omega)]
  exact r j l w

theorem polynomialBound (rat : ¬ Irrational (∑' i, (1:ℝ)/b i)) (K : ℕ) (kp : 0 < K) :
    ∃ C : ℕ, ∀ᶠ m in atTop, ∀ n ≥ m, rises (num b) m n K →
      n-m ≤ (C*cost b m)^power K := by
  obtain ⟨u,v,g,U,h⟩ := Joint263.necessary b hb lim rat
  obtain ⟨C,ev⟩ := polynomial h hb lim K kp
  obtain ⟨N,d⟩ := eventually_atTop.1 (decoded hb lim h)
  refine ⟨C*v 0,?_⟩
  filter_upwards [ev,eventually_ge_atTop N] with m bd late n mn run
  have r : rises u m n K := transfer (fun i l => (d i (late.trans l)).1) run
  have gp : 0 < G g m := prod_pos fun i _ => (h.move i).1
  have pos := Nat.pos_of_dvd_of_pos (d m late).2.2.1 gp
  have le := Nat.le_of_dvd (Nat.mul_pos (h.data 0).2.1 pos) (d m late).2.2.2
  rw [mul_assoc]
  exact (bd n mn r).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left C le) _)

theorem irrational (K k : ℕ) (kp : 0 < K)
    (often : ∃ᶠ m in atTop, ∃ n ≥ m, rises (num b) m n K ∧ 2^m ≤ (n-m)^k) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,h⟩ := Joint263.necessary b hb lim rat
  obtain ⟨N,d⟩ := eventually_atTop.1 (decoded hb lim h)
  apply often
  filter_upwards [subexp h hb lim K k kp,eventually_ge_atTop N] with m bound late
  rintro ⟨n,mn,r,big⟩
  exact big.not_gt (bound n mn (transfer (fun i l => (d i (late.trans l)).1) r))

#print axioms reduce
#print axioms decoded
#print axioms transfer
#print axioms polynomialBound
#print axioms irrational
end HistoryDecode263
