import Turnover

/-! Simultaneous prime losses force large positive variation, even without
a jump bound. Charge each square at a step where it divides the cancellation. -/
namespace Repayment263
open Filter Topology Finset Budget263 Joint263

theorem pack (S : Finset ℕ) {k N : ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    (div : ∀ p ∈ S, p^k ∣ N) : (∏ p ∈ S, p)^k ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    have cp : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes (pr p (by simp)) (pr q (by simp [hq]))).mpr
        (fun e => out (e.symm ▸ hq))
    rw [prod_insert out, mul_pow]
    exact ((cp.pow_left k).pow_right k).mul_dvd_of_dvd_of_dvd (div p (by simp))
      (ih (fun q hq => pr q (by simp [hq])) (fun q hq => div q (by simp [hq])))

theorem squares (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, p^2) ≤ (∏ p ∈ S, p)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    rw [sum_insert out,prod_insert out,mul_pow]
    by_cases e : S = ∅
    · simp [e]
    have sub := fun q (hq : q ∈ S) => pr q (mem_insert_of_mem hq)
    obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr e
    have big := Nat.le_of_dvd (prod_pos fun i hi => (sub i hi).pos)
      (dvd_prod_of_mem (fun i => i) hq)
    have a := Nat.pow_le_pow_left (pr p (by simp)).two_le 2
    have b := Nat.pow_le_pow_left ((sub q hq).two_le.trans big) 2
    have := ih sub
    nlinarith [Nat.mul_le_mul_right ((∏ i ∈ S, i)^2-2) a]

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem cube (hb : ∀ i, 0 < b i) {m n : ℕ} (mn : m ≤ n) (S : Finset ℕ)
    (pr : ∀ p ∈ S, Nat.Prime p) (active : ∀ p ∈ S, p ∣ v m)
    (old : ∀ p ∈ S, p ∣ RecordSeries263.lcmB b m) (gone : ∀ p ∈ S, ¬ p ∣ v n) :
    (∏ p ∈ S, p)^3 ∣ ∏ i ∈ Ico m n, cost g b i := by
  apply pack S pr
  intro p hp
  exact Persistence263.price h hb (k := 1) (pr p hp) mn
    (by simpa using active p hp) (by simpa using gone p hp) (by simpa using old p hp)

theorem variation (hb : ∀ i, 0 < b i) :
    ∀ᶠ m in atTop, ∀ n ≥ m, ∀ D : ℕ, (∀ i ∈ Ico m n, D ≤ u (i+1)) →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ∣ v m) →
      (∀ p ∈ S, ¬ p ∣ v n) →
      D*(∑ p ∈ S, p^2) + 2*u n ≤ 2*u m + 2*(∑ i ∈ Ico m n, (u (i+1)-u i)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 4/3 by norm_num)))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro n mn D floor S pr active gone
  let W (p i : ℕ) := if p^2 ∣ g i then p^2 else 0
  have pay : (∑ p ∈ S, p^2) ≤ ∑ i ∈ Ico m n, ∑ p ∈ S, W p i := by
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    obtain ⟨i,hi,_,d⟩ := Persistence263.interval h hb (k := 1) (pr p hp) mn
      (by simpa using active p hp) (by simpa using gone p hp)
    exact le_trans (by simp [W,d] : p^2 ≤ W p i)
      (single_le_sum (f := W p) (fun _ _ => Nat.zero_le _) hi)
  have step (i : ℕ) (hi : i ∈ Ico m n) :
      D*(∑ p ∈ S, W p i) + 2*u (i+1) ≤ 2*u i + 2*(u (i+1)-u i) := by
    let T := S.filter fun p => p^2 ∣ g i
    have eq : (∑ p ∈ S, W p i) = ∑ p ∈ T, p^2 := by simp [T,sum_filter,W]
    rw [eq]
    by_cases e : T = ∅
    · simp only [e,sum_empty,mul_zero,zero_add]; omega
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr e
    have pt := fun q (hq : q ∈ T) => pr q (mem_filter.mp hq).1
    have dv := fun q (hq : q ∈ T) => (mem_filter.mp hq).2
    have l := (squares T pt).trans (Nat.le_of_dvd (h.move i).1 (pack T pt dv))
    have four : 4 ≤ g i := (Nat.pow_le_pow_left (pt p hp).two_le 2).trans
      (Nat.le_of_dvd (h.move i).1 (dv p hp))
    have r := hN i (hm.trans (mem_Ico.mp hi).1)
    have a : (3:ℝ)*(g i*u (i+1) : ℝ) ≤ 4*u i := by
      rw [h.ru]; nlinarith [mul_le_mul_of_nonneg_right r.le (Nat.cast_nonneg (α := ℝ) (u i))]
    have a' : 3*(g i*u (i+1)) ≤ 4*u i := by exact_mod_cast a
    have c := Nat.mul_le_mul l (floor i hi)
    rw [mul_comm D]
    nlinarith [Nat.mul_le_mul_right (u (i+1)) four]
  have total : ∀ j ≤ n, m ≤ j →
      D*(∑ i ∈ Ico m j, ∑ p ∈ S, W p i) + 2*u j ≤
        2*u m + 2*(∑ i ∈ Ico m j, (u (i+1)-u i)) := by
    intro j jn mj
    induction j, mj using Nat.le_induction with
    | base => simp
    | succ i mi ih =>
      have := ih (by omega)
      have := step i (mem_Ico.mpr ⟨mi,jn⟩)
      rw [sum_Ico_succ_top mi,sum_Ico_succ_top mi,mul_add D]
      omega
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left D pay) _) (total n le_rfl mn)

theorem elapsed (hb : ∀ i, 0 < b i) {K : ℕ}
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+K) :
    ∀ᶠ m in atTop, Low u m → ∀ n ≥ m, ∀ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ∣ v m) → (∀ p ∈ S, ¬ p ∣ v n) →
      u m*(∑ p ∈ S, p^2) ≤ 2*K*(n-m) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 cap
  filter_upwards [variation h hb,eventually_ge_atTop N] with m test hm
  intro low n mn S pr active gone
  have t := test n mn (u m) (fun i hi => low _ (by have := (mem_Ico.mp hi).1; omega))
    S pr active gone
  have s : (∑ i ∈ Ico m n, (u (i+1)-u i)) ≤ (n-m)*K := by
    calc
      _ ≤ ∑ _i ∈ Ico m n, K := sum_le_sum fun i hi => Nat.sub_le_iff_le_add'.mpr
        (hN i (hm.trans (mem_Ico.mp hi).1))
      _ = _ := by simp
  rw [mul_assoc,mul_comm K]
  have := low n mn
  omega

theorem clear (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3)
    (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) (avoid : 3 ∉ S)
    (N : ℕ) : ∃ n ≥ N, ∀ p ∈ S, ¬ p ∣ v n := by
  by_cases e : S = ∅
  · exact ⟨N,le_rfl,by simp [e]⟩
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr e
  have big := (pr p hp).one_lt.trans_le (Nat.le_of_dvd
    (prod_pos fun i hi => (pr i hi).pos) (dvd_prod_of_mem (fun i => i) hp))
  have cp : Nat.Coprime 3 (∏ i ∈ S, i) := Nat.coprime_prod_right_iff.mpr fun i hi =>
    (Nat.coprime_primes Nat.prime_three (pr i hi)).mpr (fun eq => avoid (eq.symm ▸ hi))
  obtain ⟨n,hn,d⟩ := Turnover263.recurrent h hb large cap big cp 0 N
  rw [add_zero] at d
  exact ⟨n,hn,fun q hq dv => (pr q hq).not_dvd_one ((h.data n).1 ▸
    Nat.dvd_gcd ((dvd_prod_of_mem (fun i => i) hq).trans d) dv)⟩

#print axioms elapsed
#print axioms clear
#print axioms pack
#print axioms squares
#print axioms cube
#print axioms variation
end Repayment263
