import HistoryRuns

/-! A unit-speed crossing excludes every small prime, so an entire
earlier prefix (with multiplicities) must be paid for. -/
namespace UnitHistory263
open Filter Finset Topology Joint263 Aggregate263 HistoryPrimes263 HistoryWindow263
  HistoryRuns263 ReducedSeries263

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem prefixCost {r m n : ℕ} (rm : r ≤ m) (mn : m ≤ n)
    (slow : ∀ j ≥ m, j < n → u (j+1) ≤ u j + 1)
    (small : ∀ j < r, b j ≤ u n-u m) (hb : ∀ j, 0 < b j) :
    (∏ j ∈ range r, b j) ∣ charge v g m n := by
  have cop : (∏ j ∈ range r, b j).Coprime (common v m n) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    by_contra no
    obtain ⟨p,pr,pd,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have d := barrier mn (by decide : 0 < 1) (fun _ => p) (fun j => (h.data j).1)
      (fun _ _ => ⟨pr,pv⟩) (by intros; omega)
    have z : excess u m n 1 = 0 := sum_eq_zero fun j hj =>
      Nat.sub_eq_zero_of_le (slow j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
    simp [z] at d
    have le := (Nat.le_of_dvd (hb i) pd).trans (small i (mem_range.mp hi))
    have := pr.pos
    omega
  apply cop.dvd_of_dvd_mul_right
  rw [(account h mn).2.2,identity h]
  exact dvd_mul_of_dvd_right (prod_dvd_prod_of_subset _ _ b (range_mono rm)) _

variable (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include hb lim

theorem prefixLarge (C : ℕ) :
    ∀ᶠ r in atTop, C*b r < ∏ j ∈ range r, b j := by
  obtain ⟨N,ok⟩ := existsBand hb lim
  filter_upwards [PrimeCollapse263.rateBound h,
    h.escape.eventually (eventually_gt_atTop (2*v 0*C)),
    eventually_ge_atTop (max N 2)] with r cap big late
  have lo : 4 ≤ b r := by
    have a := (ok r (by omega)).1
    have e := grow (show 2 ≤ r by omega)
    norm_num [scale] at e a
    omega
  have ep : v 0*(C*b r) < v r := by
    have e := Nat.mul_lt_mul_of_pos_right big (hb r)
    have f := Nat.mul_le_mul_right (u r) lo
    have w := (h.move r).2.1
    nlinarith [cap r le_rfl]
  apply Nat.lt_of_mul_lt_mul_left (a := v 0)
  rw [← identity h]
  exact ep.trans_le (Nat.le_mul_of_pos_left _ (prod_pos fun i _ => (h.move i).1))

/-- The coefficient can be made arbitrarily small for all sufficiently
long unit runs, uniformly over starting positions. -/
theorem sharp (C : ℕ) : ∃ L : ℕ, ∀ᶠ m in atTop, ∀ n ≥ m,
    rises u m n 1 → L ≤ n-m → C*(n-m) < G g m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (prefixLarge h hb lim C)
  obtain ⟨S,ok⟩ := existsBand hb lim
  let L := (∑ i ∈ range N, b i)+1
  refine ⟨L,?_⟩
  filter_upwards [subexp h hb lim 1 1 (by decide),clean h 1,
    eventually_ge_atTop (max S 2)] with m bd cl late n mn run len
  have e := bd n mn run
  rw [pow_one] at e
  have top : n-m < b m := by
    have a := (ok m (by omega)).1
    have p : m+1 ≤ 2^m := m.lt_two_pow_self
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) p
    rw [pow_succ 2 m] at w
    unfold scale at a
    omega
  have ex : ∃ j, n-m < b j := ⟨m,top⟩
  let r := Nat.find ex
  have rm : r ≤ m := Nat.find_min' ex top
  have lt : n-m < b r := Nat.find_spec ex
  have nr : N ≤ r := by
    by_contra! no
    have z : b r ≤ ∑ j ∈ range N, b j := single_le_sum (f := b)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr no)
    unfold L at len
    omega
  have div := prefixCost h rm mn (fun j l t => (run j l t).2)
    (fun j hj => (le_of_not_gt (Nat.find_min ex hj)).trans (gain mn run)) hb
  rw [charge,cl n mn run,mul_one] at div
  exact ((Nat.mul_le_mul_left C lt.le).trans_lt (hN r nr)).trans_le
    (Nat.le_of_dvd (prod_pos fun i _ => (h.move i).1) div)

#print axioms prefixCost
#print axioms prefixLarge
#print axioms sharp
end UnitHistory263
