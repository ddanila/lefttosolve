import OMAStatements.S_oeis_a327859

namespace A327859
open OMA.S_oeis_a327859 Finset

private theorem scale (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ p ∈ (a*b).primeFactors, a*b/p * b.factorization p) = a * arithDeriv b := by
  rw [Nat.primeFactors_mul ha hb]
  have sub : b.primeFactors ⊆ a.primeFactors ∪ b.primeFactors := subset_union_right
  rw [← sum_subset sub (fun p _ hp => by
    have h : b.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rwa [Nat.support_factorization]
    rw [h,mul_zero]),arithDeriv,mul_sum]
  exact sum_congr rfl fun p hp => by rw [Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hp),mul_assoc]

theorem leibniz (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    arithDeriv (a*b) = b * arithDeriv a + a * arithDeriv b := by
  conv_lhs => unfold arithDeriv
  simp only [Nat.factorization_mul ha hb,Finsupp.add_apply,mul_add,sum_add_distrib]
  rw [scale a b ha hb,mul_comm a b,scale b a hb ha]

private theorem at_prime {p : ℕ} (h : p.Prime) : arithDeriv p = 1 := by
  simp [arithDeriv,h.primeFactors,h.factorization,Nat.div_self h.pos]

private def deriv : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n ≤ 1 then 0 else
    n / n.minFac + n.minFac * deriv k (n / n.minFac)

private theorem deriv_eq (k m : ℕ) (hm : 0 < m) (hk : m ≤ k) :
    deriv k m = arithDeriv m := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [deriv]
    split
    · have : m = 1 := by omega
      simp [this,arithDeriv]
    · have hp := Nat.minFac_prime (by omega : m ≠ 1)
      have hd := Nat.minFac_dvd m
      have hq := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
      have hl := Nat.div_lt_self hm hp.one_lt
      have h := leibniz _ _ hp.ne_zero hq.ne'
      rw [Nat.mul_div_cancel' hd,at_prime hp,mul_one] at h
      rw [ih _ hq (by omega)]
      exact h.symm

private theorem small (q m : ℕ) (hq : q.Prime) (hm : 0 < m) :
    arithDeriv (2 * q^2 * m) = m * (q^2+4*q) + 2*q^2 * deriv m m := by
  rw [deriv_eq _ _ hm le_rfl,pow_two,leibniz _ _ (by have := hq.pos; positivity) hm.ne',
    leibniz _ _ (by decide) (by have := hq.pos; positivity),leibniz _ _ hq.ne_zero hq.ne_zero,
    at_prime hq,at_prime Nat.prime_two]
  ring

set_option maxHeartbeats 800000 in
private theorem check17 : ∀ m : Fin 169,
    (m.val * 21) % 34 = 31 → m.val * 21 + 34 * deriv m.val m.val ≠ 3533 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
private theorem check19 : ∀ m : Fin 1169,
    (m.val * 23) % 38 = 3 → m.val * 23 + 38 * deriv m.val m.val ≠ 26869 := by
  decide +kernel

private theorem exceptional {n q : ℕ} (hn : 0 < n) (h2 : n.factorization 2 = 1)
    (hq : q.Prime) (ho : 2 < q) (hs : q^2 ∣ n) :
    ¬ ((q = 17 ∧ arithDeriv n = 60061) ∨ (q = 19 ∧ arithDeriv n = 510511)) := by
  have hd := (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr h2.ge
  have hc := (Nat.coprime_primes Nat.prime_two hq).mpr ho.ne
  obtain ⟨m,rfl⟩ := (hc.pow_right 2).mul_dvd_of_dvd_of_dvd hd hs
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  rw [small q m hq hm]
  rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
  · norm_num at h
    exact check17 ⟨m,by omega⟩ (by simp; omega) (by simp; omega)
  · norm_num at h
    exact check19 ⟨m,by omega⟩ (by simp; omega) (by simp; omega)

private def test (q B d : ℕ) : Bool :=
  decide (¬ q ∣ 1+B*d) || decide (¬ q ^ (min d 4 - 1) ∣ 1+B*d) ||
    decide (q = 17 ∧ 1+B*d = 60061 ∨ q = 19 ∧ 1+B*d = 510511)

private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, q, B =>
    if q.Prime then (List.range q).all (test q B) && scan k (q+1) (B*q)
    else scan k (q+1) B

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem table : scan 236 5 6 = true := by decide +kernel

private noncomputable def placeValue (q : ℕ) :=
  ∏ i ∈ range (Nat.count Nat.Prime q), Nat.nth Nat.Prime i

private theorem next (q : ℕ) :
    placeValue (q+1) = if q.Prime then placeValue q * q else placeValue q := by
  unfold placeValue
  rw [Nat.count_succ]
  split <;> rename_i h
  · rw [prod_range_succ, Nat.nth_count h]
  · simp

private theorem start : placeValue 5 = 6 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  unfold placeValue
  rw [hc,prod_range_succ,prod_range_succ,prod_range_zero,Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three]
  rfl

private theorem table_sound (k r q d : ℕ) (hp : q.Prime) (hr : r ≤ q) (hk : q < r+k)
    (hd : d < q) (hc : scan k r (placeValue r) = true) : test q (placeValue q) d = true := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [scan] at hc
    by_cases h : r = q
    · subst r
      rw [if_pos hp,Bool.and_eq_true] at hc
      exact List.all_eq_true.mp hc.1 _ (List.mem_range.mpr hd)
    apply ih (r+1) (by omega) (by omega)
    rw [next]
    split <;> rename_i hprime
    · rw [if_pos hprime,Bool.and_eq_true] at hc
      exact hc.2
    · rwa [if_neg hprime] at hc

-- The prime-power bound also appears in @ilpoli's A327859.R1.H2.R2.
private theorem power {n p e : ℕ} (hp : p.Prime) (hd : p^(e+1) ∣ n) :
    p^e ∣ arithDeriv n := by
  apply Finset.dvd_sum
  intro r hr
  have hdiv := Nat.dvd_of_mem_primeFactors hr
  apply dvd_mul_of_dvd_left
  rw [Nat.dvd_div_iff_mul_dvd hdiv]
  by_cases h : r = p
  · rwa [h,← pow_succ']
  exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr) hp).mpr h).pow_right e
    ).mul_dvd_of_dvd_of_dvd hdiv ((pow_dvd_pow p (Nat.le_succ e)).trans hd)

/-- A zero tail is impossible in the repeated-prime branch up to q = 240. -/
theorem nonzero_tail {n j d t : ℕ} (hn : 447 < n) (h2 : n.factorization 2 = 1)
    (hj : 0 < j) (hd : 0 < d) (hdq : d < Nat.nth Nat.Prime j)
    (he : arithDeriv n = 1 + (∏ i ∈ range j, Nat.nth Nat.Prime i) *
      (d + Nat.nth Nat.Prime j * t))
    (hs : Nat.nth Nat.Prime j ^ 2 ∣ n) (hv : 2 * Nat.nth Nat.Prime j ^ d ∣ n)
    (hb : Nat.nth Nat.Prime j < 241) : 0 < t := by
  by_contra! hz
  have ht : t = 0 := by omega
  rw [ht,mul_zero,add_zero] at he
  let q := Nat.nth Nat.Prime j
  have hp : q.Prime := Nat.prime_nth_prime j
  have ho : 2 < q := by
    have := Nat.add_two_le_nth_prime j
    unfold q
    omega
  have h5 : 5 ≤ q := by
    by_contra! h
    have h1 : j = 1 := by
      have hh := Nat.add_two_le_nth_prime j
      change j + 2 ≤ q at hh
      have h4 : q ≠ 4 := by intro e; rw [e] at hp; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    rw [h1,prod_range_succ,prod_range_zero,
      Nat.nth_prime_zero_eq_two] at he
    rw [h1,Nat.nth_prime_one_eq_three] at hdq
    have hd2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : n ≠ 0)).mpr h2.ge
    have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,by omega⟩
    have hl : n / 2 * n.factorization 2 ≤ arithDeriv n :=
      single_le_sum (f := fun p => n/p * n.factorization p) (fun _ _ => Nat.zero_le _) hmem
    rw [h2,mul_one] at hl
    omega
  have htst := table_sound 236 5 q d hp h5 (by change q < 241 at hb; omega) hdq
    (by rw [start]; exact table)
  have heq : arithDeriv n = 1 + placeValue q * d := by
    unfold placeValue q
    rwa [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have hq : q ∣ arithDeriv n := by simpa using power (e := 1) hp hs
  have hq' : q ^ (min d 4 - 1) ∣ arithDeriv n :=
    power hp ((pow_dvd_pow q (show min d 4 - 1 + 1 ≤ d by omega)).trans
      ((dvd_mul_left _ _).trans hv))
  simp only [test,Bool.or_eq_true,decide_eq_true_eq,← heq] at htst
  exact exceptional (by omega) h2 hp ho hs
    (htst.resolve_left (by rintro (h|h); exact h hq; exact h hq'))

private theorem tail_factor (g k t : ℕ) (ht : 0 < t) (hg : t ≤ g) :
    ∃ i ≥ k, Nat.nth Nat.Prime i ∣ expAux g k t := by
  induction g generalizing k t with
  | zero => omega
  | succ g ih =>
    rw [expAux,if_neg ht.ne']
    have hp := Nat.prime_nth_prime k
    by_cases h : Nat.nth Nat.Prime k ∣ t
    · have hlt := Nat.div_lt_self ht hp.one_lt
      obtain ⟨i,hi,hd⟩ := ih (k+1) _ (Nat.div_pos (Nat.le_of_dvd ht h) hp.pos) (by omega)
      exact ⟨i,by omega,dvd_mul_of_dvd_right hd _⟩
    exact ⟨k,le_rfl,dvd_mul_of_dvd_left (dvd_pow_self _ (mt Nat.dvd_of_mod_eq_zero h)) _⟩

/-- Uniform in n. In the repeated case a small second prime cannot be the largest. -/
theorem larger_factor {n j d t g : ℕ} (hn : 447 < n) (h2 : n.factorization 2 = 1)
    (hj : 0 < j) (hd : 0 < d) (hdq : d < Nat.nth Nat.Prime j) (hg : t ≤ g)
    (he : arithDeriv n = 1 + (∏ i ∈ range j, Nat.nth Nat.Prime i) *
      (d + Nat.nth Nat.Prime j * t))
    (hs : Nat.nth Nat.Prime j ^ 2 ∣ n) (hv : 2 * Nat.nth Nat.Prime j ^ d ∣ n)
    (ha : expAux g (j+1) t ∣ n / (2 * Nat.nth Nat.Prime j ^ d))
    (hb : Nat.nth Nat.Prime j < 241) :
    ∃ p : ℕ, p.Prime ∧ Nat.nth Nat.Prime j < p ∧ p ∣ n := by
  have ht := nonzero_tail hn h2 hj hd hdq he hs hv hb
  obtain ⟨i,hi,hp⟩ := tail_factor _ _ _ ht hg
  exact ⟨_,Nat.prime_nth_prime i,Nat.nth_strictMono Nat.infinite_setOfPred_prime hi,
    hp.trans (ha.trans (Nat.div_dvd_of_dvd hv))⟩

end A327859
