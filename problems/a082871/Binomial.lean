import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace FactorialSquares

def upper : ℕ → ℕ
  | 0 => 0
  | n+1 => upper n + if n ≤ 23 then (if n.Prime then 1 else 0)
                    else (if n.gcd 25852016738884976640000 = 1 then 1 else 0)

lemma upper_bound (n : ℕ) : Nat.primeCounting' n ≤ upper n := by
  induction n with
  | zero => simp [Nat.primeCounting', upper]
  | succ n ih =>
    rw [Nat.primeCounting', Nat.count_succ, upper]
    apply Nat.add_le_add ih
    by_cases hn : n ≤ 23
    · simp [hn]
    by_cases hp : n.Prime
    · have hc : n.gcd 25852016738884976640000 = 1 := by
        change Nat.Coprime n (23 : ℕ).factorial
        rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
        omega
      simp [hp, hn, hc]
    · simp [hp, hn]

set_option maxRecDepth 8192 in
lemma counts : Nat.primeCounting 650 ≤ 120 ∧ Nat.primeCounting 720 ≤ 130 ∧
    Nat.totient 210 = 48 := by
  exact ⟨le_trans (upper_bound 651) (by decide +kernel),
    le_trans (upper_bound 721) (by decide +kernel), by decide +kernel⟩

/-- Count at most 48 candidates in each complete block of 210 beyond the base. -/
lemma sparse {n : ℕ} (hn : 480 ≤ n) : 4 * n.primeCounting ≤ n := by
  obtain ⟨ha,hb,hc⟩ := counts
  by_cases h : n ≤ 650
  · have := Nat.monotone_primeCounting h
    omega
  by_cases h' : n ≤ 720
  · have := Nat.monotone_primeCounting h'
    omega
  have v := Nat.primeCounting_add_le (a := 210) (k := 720) (by decide)
    (by decide) (n-720)
  rw [Nat.add_sub_of_le (by omega : 720 ≤ n), hc] at v
  omega

lemma choose_lower {n k : ℕ} (hn : k * k ≤ n) (hk : 0 < k) :
    (n+k)^k < ((n+k).choose k)^2 := by
  have hc : (n+k)^k ≤ k^k * (n+k).choose k := by
    refine Nat.le_of_mul_le_mul_left (c := k.factorial) ?_ (Nat.factorial_pos k)
    rw [mul_left_comm k.factorial, ← Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.factorial_eq_prod_range_add_one, Nat.ascFactorial_eq_prod_range,
      show k^k = ∏ _i ∈ Finset.range k, k by simp,
      show (n+k)^k = ∏ _i ∈ Finset.range k, (n+k) by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i hi
    have := Finset.mem_range.mp hi
    have v := Nat.mul_le_mul_right n (show i + 1 ≤ k by omega)
    rw [show n + 1 + i = n + (i + 1) by omega]
    nlinarith only [v]
  have hl := Nat.pow_lt_pow_left (show k*k < n+k by omega) hk.ne'
  rw [mul_pow] at hl
  have lt : k^k * k^k < k^k * (n+k).choose k := lt_of_lt_of_le hl hc
  have lt' := Nat.lt_of_mul_lt_mul_left lt
  exact lt_of_le_of_lt hc (by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right lt' (Nat.choose_pos (by omega)))

/-- A prime larger than twice the block length divides its product. -/
theorem large_prime {n k : ℕ} (hn : k * k ≤ n) (hk : 240 ≤ k) :
    ∃ p, Nat.Prime p ∧ 2*k < p ∧ p ∣ (n+k).choose k := by
  by_contra! h
  have hc : (n+k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have sub : ((n+k).choose k).primeFactors ⊆ (2*k).primesLE := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun hl => h p hp hl hd),hp⟩
  have r := Finset.card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at r
  have u := sparse (show 480 ≤ 2*k by omega)
  have hc' : (n+k).choose k ≤ (n+k)^((n+k).choose k).primeFactors.card := by
    calc
      _ = ∏ p ∈ ((n+k).choose k).primeFactors, p ^ ((n+k).choose k).factorization p :=
        Nat.prod_primeFactors_pow_factorization hc
      _ ≤ _ := Finset.prod_le_pow_card _ _ _ (fun _ _ =>
        Nat.pow_factorization_choose_le (by omega))
  apply (choose_lower hn (by omega : 0 < k)).not_ge
  refine le_trans (Nat.pow_le_pow_left hc' 2) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end FactorialSquares
