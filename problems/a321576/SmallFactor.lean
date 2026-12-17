import Mathlib

/-!
OEIS A321576. Use @gblacher2's semiprime test and @Value-DD's
divisor lifting from the upstream reductions. Only divisibility of
the Mersenne witnesses matters, so we need no primality tests on them.
-/

namespace A321576

def Hit (n : ℕ) := ∃ d : ℕ, d ∣ 2^n-1 ∧ ¬ (d ≡ 1 [MOD n])

private theorem lift {a n d : ℕ} (h : ¬Hit n) (ha : a ∣ n)
    (hd : d ∣ 2^a-1) (pos : 1 ≤ d) : n ∣ d-1 := by
  apply (Nat.modEq_iff_dvd' pos).mp
  by_contra hn
  exact h ⟨d, hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ha), fun e => hn e.symm⟩

private def witness (q : ℕ) : ℕ :=
  match q with
  | 73 => 439
  | 151 => 18121
  | 257 => 535006138814359
  | 331 => 16937389168607
  | 1321 => 7927
  | _ => 2^q-1

private theorem occurs {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (hp : ∀ r ∈ xs, Nat.Prime r) (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons a xs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hp a (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hp r (by simp [hr])) h))

private theorem certify {n p : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (he : n.minFac = p)
    (d : ℕ) (xs : List ℕ) (hd : 1 ≤ d ∧ d ∣ 2^p-1 ∧ d-1 = p * xs.prod)
    (hp : ∀ r ∈ xs, Nat.Prime r)
    (test : ∀ q ∈ xs, p ≤ q →
      1 ≤ witness q ∧ witness q ∣ 2^q-1 ∧ ¬ p ∣ witness q - 1) : Hit n := by
  have pp := Nat.minFac_prime (show n ≠ 1 by omega)
  have pd := Nat.minFac_dvd n
  rw [he] at pp pd
  obtain ⟨k, hk⟩ := pd
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    intro e
    rw [e, mul_one] at hk
    exact hc (hk.symm ▸ pp))
  have pn : p ∣ n := ⟨k, hk⟩
  have qn : q ∣ n := hk.symm ▸ dvd_mul_of_dvd_right hqk p
  have pq := Nat.minFac_le_of_dvd hq.two_le qn
  rw [he] at pq
  by_contra h
  have hdiv := lift h pn hd.2.1 hd.1
  rw [hk, hd.2.2] at hdiv
  have mem := occurs hq xs hp (hqk.trans (Nat.dvd_of_mul_dvd_mul_left pp.pos hdiv))
  obtain ⟨pos, dvd, bad⟩ := test q mem pq
  exact bad (pn.trans (lift h qn dvd pos))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem small_factor (n : ℕ) (hn : 1 < n) (hc : ¬ n.Prime) (hs : n.minFac < 89) :
    Hit n := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  generalize he : n.minFac = p at hp hs
  interval_cases p <;> try norm_num at hp
  · exact certify hn hc he 3 [] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 7 [2] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 31 [2, 3] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 127 [2, 3, 3] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 23 [2] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 8191 [2, 3, 3, 5, 7] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 131071 [2, 3, 5, 257] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 524287 [2, 3, 3, 3, 7, 73] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 47 [2] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 233 [2, 2, 2] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 2147483647 [2, 3, 3, 7, 11, 151, 331] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 223 [2, 3] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 13367 [2, 163] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 431 [2, 5] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 2351 [2, 5, 5] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 6361 [2, 2, 2, 3, 5] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 179951 [2, 5, 5, 61] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 2305843009213693951 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 151, 331, 1321] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 193707721 [2, 2, 2, 3, 3, 3, 5, 2677] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 228479 [2, 1609] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 439 [2, 3] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 2687 [2, 17] (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact certify hn hc he 167 [2] (by decide +kernel) (by norm_num) (by decide +kernel)
/-- A counterexample forces a gap before the first nonunit divisor at
every nontrivial exponent dividing n. -/
theorem obstruction (n : ℕ) (hn : 1 < n) (hc : ¬ n.Prime) (miss : ¬ Hit n) :
    89 ≤ n.minFac ∧ 7921 ≤ n ∧
    ∀ a d : ℕ, a ∣ n → 1 < d → d ∣ 2^a-1 → n.minFac^2 < d := by
  have lower : 89 ≤ n.minFac := le_of_not_gt fun h => miss (small_factor n hn hc h)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have pk := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    intro e
    rw [e, mul_one] at hk
    exact hc (hk.symm ▸ pk))
  have qn : q ∣ n := hk.symm ▸ dvd_mul_of_dvd_right hqk n.minFac
  have sq : n.minFac ^ 2 ≤ n := by
    have kp : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hk; omega)
    have le := (Nat.minFac_le_of_dvd hq.two_le qn).trans (Nat.le_of_dvd kp hqk)
    exact (pow_two n.minFac).le.trans ((Nat.mul_le_mul_left _ le).trans hk.ge)
  refine ⟨lower, by nlinarith, ?_⟩
  intro a d ha hd hdiv
  have := Nat.le_of_dvd (show 0 < d - 1 by omega) (lift miss ha hdiv (by omega))
  omega

#print axioms small_factor
#print axioms obstruction
end A321576
