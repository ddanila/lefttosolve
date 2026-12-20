import Persistence

/-! Distinct primes still present in the reduced denominator.
Count fresh inputs as in Bado's support argument, then charge missing
prime factors to the cumulative cancellation on this same orbit. -/
namespace Support263
open Filter Topology Finset Budget263 Density263 Joint263 RecordSeries263

theorem fresh (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) {N : ℕ} (big : ∀ i ≥ N, 1 < b i)
    (n : ℕ) : n ≤ N + count (shared b) n + (lcmB b n).primeFactors.card := by
  induction n with
  | zero => omega
  | succ i ih =>
    have p : 0 < lcmB b (i+1) := Nat.pos_of_ne_zero
      (lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
    have sub := Nat.primeFactors_mono
      (show lcmB b i ∣ lcmB b (i+1) by rw [Finance263.advance]; exact Nat.dvd_lcm_left _ _) p.ne'
    have := card_le_card sub
    by_cases loss : 1 < shared b i
    · have eq : count (shared b) (i+1) = count (shared b) i + 1 := by
        simp [count,range_add_one,filter_insert,loss]
      omega
    have eq : count (shared b) (i+1) = count (shared b) i := by
      simp [count,range_add_one,filter_insert,loss]
    by_cases hi : N ≤ i
    · obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (big i hi).ne'
      have lt : (lcmB b i).primeFactors.card < (lcmB b (i+1)).primeFactors.card := by
        apply card_lt_card
        refine ⟨sub,fun a => ?_⟩
        have old := Nat.dvd_of_mem_primeFactors (a (hq.mem_primeFactors
          (d.trans (dvd_lcm (f := b) (mem_range.mpr (Nat.lt_succ_self i)))) p.ne'))
        exact loss (hq.one_lt.trans_le (Nat.le_of_dvd
          (Nat.gcd_pos_of_pos_right _ (hb i)) (Nat.dvd_gcd old d)))
      omega
    · omega

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem deficit (hb : ∀ i, 0 < b i) {N : ℕ} (big : ∀ i ≥ N, 1 < b i)
    (n : ℕ) : 2^(n - N - (v n).primeFactors.card) ≤ ∏ i ∈ range n, cost g b i := by
  let G (j : ℕ) := ∏ i ∈ range j, g i
  have gp (j : ℕ) : 0 < G j := prod_pos fun i _ => (h.move i).1
  have dv (j : ℕ) : lcmB b j ∣ G j * v j := by
    induction j with
    | zero => simp [lcmB]
    | succ i ih =>
      rw [Finance263.advance,show G (i+1) = G i*g i from prod_range_succ _ _,mul_assoc,
        ← (h.move i).2.2,mul_left_comm]
      exact Nat.lcm_dvd (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)
  have a := card_le_card (Nat.primeFactors_mono (dv n) (Nat.mul_pos (gp n) (h.data n).2.1).ne')
  rw [Nat.primeFactors_mul (gp n).ne' (h.data n).2.1.ne'] at a
  have l := a.trans (card_union_le _ _)
  have r : 2^(G n).primeFactors.card ≤ G n := by
    have e : (∏ _i ∈ (G n).primeFactors, (2:ℕ)) ≤ ∏ i ∈ (G n).primeFactors, i :=
      prod_le_prod' (fun i hi => (Nat.prime_of_mem_primeFactors hi).two_le)
    rw [prod_const] at e
    exact e.trans (Nat.le_of_dvd (gp n) (Nat.prod_primeFactors_dvd _))
  have s := fresh b hb big n
  have small : n - N - (v n).primeFactors.card ≤ (G n).primeFactors.card + count (shared b) n := by omega
  unfold cost
  rw [prod_mul_distrib]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul r (charge _ (fun i => Nat.gcd_pos_of_pos_right _ (hb i)) n)

theorem active (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i) (k : ℕ) :
    ∀ᶠ n in atTop, (n - (v n).primeFactors.card)*k < n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 large
  let X (i : ℕ) := (∏ j ∈ range i, cost g b j) * height u U i
  have xp (i : ℕ) : 0 < X i := Nat.mul_pos (prod_pos fun j _ => h.flow.cp j) (h.flow.hp i)
  have xr : Tendsto (fun n => (X (n+1):ℝ)/X n) atTop (𝓝 1) := by
    have e (n : ℕ) : (X (n+1):ℝ)/X n = rate b n ^ 2 := by
      apply (div_eq_iff (by exact_mod_cast (xp n).ne' : (X n:ℝ) ≠ 0)).mpr
      unfold X
      rw [prod_range_succ,mul_assoc,Nat.cast_mul,Nat.cast_mul,h.flow.step,Nat.cast_mul]
      ring
    simp_rw [e]
    simpa using h.limit.pow 2
  have r : Tendsto (fun n => ((X (n+1)^(2*k):ℕ):ℝ)/((X n^(2*k):ℕ):ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_pow,div_pow,one_pow] using xr.pow (2*k)
  filter_upwards [Sparse263.subexp (fun i => X i ^ (2*k)) (fun i => pow_pos (xp i) _)
    r 2 (by norm_num),eventually_gt_atTop (2*N*k)] with i hi big
  have t : X (i+1)^(2*k) < 2^i := by exact_mod_cast hi
  let d := i - N - (v i).primeFactors.card
  have z : 2^d ≤ X (i+1) := by
    apply (deficit h hb hN i).trans
    unfold X
    rw [prod_range_succ]
    exact (Nat.le_mul_of_pos_right _ (h.flow.cp i)).trans
      (Nat.le_mul_of_pos_right _ (h.flow.hp _))
  have l : d*(2*k) < i := by
    have e : 2^(d*(2*k)) < 2^i := by rw [pow_mul]; exact (Nat.pow_le_pow_left z _).trans_lt t
    exact lt_of_not_ge (fun bad => e.not_ge (Nat.pow_le_pow_right (by decide) bad))
  have le : i - (v i).primeFactors.card ≤ d+N := by unfold d; omega
  have a := Nat.mul_le_mul_right k le
  rw [add_mul] at a
  nlinarith

#print axioms fresh
#print axioms deficit
#print axioms active
end Support263
