import ShortBlock

/-! Under a three-unit cap, large primes in the entire input prefix
must be increasingly separated, including away from future minima. -/
namespace Crowding263
open Filter Topology Finset Joint263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem retained {p n : ℕ} (hp : p.Prime)
    (small : ∀ i < n, g i < p^2) (old : ∃ i < n, p ∣ b i) : p ∣ v n := by
  induction n with
  | zero => obtain ⟨i,hi,_⟩ := old; omega
  | succ n ih =>
    by_contra no
    obtain ⟨_,num,den⟩ := h.move n
    have pv : p ∣ v n := by
      obtain ⟨i,hi,div⟩ := old
      by_cases e : i = n
      · subst i
        have pg := (hp.dvd_mul.mp (show p ∣ g n*v (n+1) by
          rw [← den]; exact dvd_mul_of_dvd_left div _)).resolve_right no
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_left pg (u (n+1)))).mp
          (num ▸ dvd_mul_of_dvd_left div _)
      exact ih (fun j hj => small j (by omega)) ⟨i,by omega,div⟩
    have d := (Reduced263.loss hp (h.data n).1 num den pv no).2
    exact (small n (by omega)).not_ge (Nat.le_of_dvd (h.move n).1 d)

theorem linear {K : ℕ} (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+K) :
    (∀ᶠ n in atTop, u n ≤ (K+1)*n) ∧ (∀ᶠ n in atTop, ∀ i < n, g i < n) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 cap
  have bound : ∀ᶠ n in atTop, u n ≤ (K+1)*n := by
    filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (u M)] with n mn big
    have le (i : ℕ) (mi : M ≤ i) : u i ≤ u M+K*i := by
      induction i, mi using Nat.le_induction with
      | base => omega
      | succ i hi ih => rw [Nat.mul_succ]; have := hM i hi; omega
    rw [add_mul,one_mul]
    have := le n mn
    omega
  refine ⟨bound,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (bound.and
    ((h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))).and
      (h.escape.eventually (eventually_ge_atTop (2*(K+1))))))
  filter_upwards [eventually_gt_atTop (∑ j ∈ range N, g j)] with n big
  intro i hi
  by_cases a : i < N
  · exact lt_of_le_of_lt (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_range.mpr a)) big
  obtain ⟨l,r,_⟩ := hN i (by omega)
  have gr : g i*u (i+1) ≤ 2*u i := by
    exact_mod_cast (show (g i:ℝ)*u (i+1) ≤ 2*u i by
      rw [h.ru]; exact mul_le_mul_of_nonneg_right r.le (by positivity))
  have z := (Nat.mul_le_mul_left (g i) (hN (i+1) (by omega)).2.2).trans
    (gr.trans (Nat.mul_le_mul_left 2 l))
  rw [← mul_assoc 2,mul_comm (g i)] at z
  exact lt_of_le_of_lt (Nat.le_of_mul_le_mul_left z (by positivity)) hi

theorem separated (hb : ∀ i, 0 < b i) (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3)
    (D : ℕ) :
    ∀ᶠ n in atTop, ∀ p q : ℕ, p.Prime → q.Prime → p < q → n ≤ p^2 →
      (∃ i < n, p ∣ b i) → (∃ j < n, q ∣ b j) → D*p < q := by
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (h.escape.eventually (eventually_ge_atTop (8+6*D)))
  obtain ⟨l,r⟩ := linear h cap
  filter_upwards [l,r,ShortBlock263.pairBound h hb cap,eventually_ge_atTop a,
    eventually_gt_atTop 9] with n small past test an big
  intro p q hp hq lt size pd qd
  have pv := retained h hp (fun i hi => (past i hi).trans_le size) pd
  have qv := retained h hq (fun i hi => (past i hi).trans_le
    (size.trans (Nat.pow_le_pow_left lt.le 2))) qd
  have gt : 3 < p := by
    by_contra! no
    have := Nat.pow_le_pow_left no 2
    omega
  have z := test (8+6*D) (fun j hj => ha j (by omega)) p q hp hq
    (by omega) (by omega) lt pv qv
  by_contra! bad
  have ucap : u n ≤ 4*p^2 := small.trans (Nat.mul_le_mul_left 4 size)
  nlinarith [Nat.mul_le_mul_left p bad]

#print axioms retained
#print axioms linear
#print axioms separated
end Crowding263
