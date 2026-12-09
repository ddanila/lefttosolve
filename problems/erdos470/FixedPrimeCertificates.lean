import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

open scoped ArithmeticFunction.sigma

namespace Erdos470Audit

/-- A representation of the abundancy excess proves pseudoperfectness
by taking the complement among the proper divisors. -/
theorem pseudoperfect_of_excess {n excess : ℕ} (hn : 0 < n)
    (hsigma : σ 1 n = 2 * n + excess)
    (witness : Finset ℕ) (proper : witness ⊆ n.properDivisors)
    (hsum : ∑ d ∈ witness, d = excess) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ witness, Finset.sdiff_subset, ?_⟩
  rw [ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsigma
  have split := Finset.sum_sdiff (f := fun d : ℕ => d) proper
  omega

/-- Checking deficiency of maximal proper divisors suffices. -/
theorem proper_divisors_deficient_iff {n : ℕ} (hn : 0 < n) :
    (∀ d ∈ n.properDivisors, d.Deficient) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → (n / p).Deficient := by
  constructor
  · intro h p hp dvd
    exact h _ (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd dvd, Nat.div_lt_self hn hp.one_lt⟩)
  · intro h d hd
    obtain ⟨k, hk, hdk⟩ := (Nat.mem_properDivisors_iff_exists hn.ne').mp hd
    obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd (ne_of_gt hk)
    have dvd : p ∣ n := ⟨d * t, by nlinarith [hdk, ht]⟩
    have ddvd : d ∣ n / p := by
      exact (Nat.dvd_div_iff_mul_dvd dvd).mpr ⟨t, by nlinarith [hdk, ht]⟩
    have index : d.abundancyIndex ≤ (n / p).abundancyIndex :=
      Nat.abundancyIndex_le_of_dvd (h p hp dvd).pos.ne' ddvd
    have deficient_index {m : ℕ} (hm : 0 < m) :
        m.Deficient ↔ m.abundancyIndex < 2 := by
      rw [Nat.abundancyIndex, div_lt_iff₀ (by exact_mod_cast hm)]
      rw [← Nat.cast_ofNat (R := ℚ), ← Nat.cast_mul, Nat.cast_lt,
        Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient
      omega
    exact (deficient_index (Nat.pos_of_mem_properDivisors hd)).mpr
      (index.trans_lt ((deficient_index (h p hp dvd).pos).mp (h p hp dvd)))

set_option maxRecDepth 2048

theorem exceptional_case_1 : Nat.Pseudoperfect 26950082698045143 := by
  apply pseudoperfect_of_excess (n := 26950082698045143) (excess := 8308208517714) (by decide)
    (witness := {7593711664707, 692039203401, 22323845271, 132093759, 1681533, 28987, 49, 7})
  · rewrite [show (26950082698045143 : ℕ) = 3^3 * 7^3 * 13^2 * 31^2 * 41^1 * 101^1 * 4327^1 by decide,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^2 * 41^1 * 101^1) (4327^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^2 * 41^1) (101^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^2) (41^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2) (31^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3) (13^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3) (7^3))]
    rewrite [ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 3),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 7),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 13),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 31),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 41),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 101),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 4327)]
    norm_num [Finset.sum_range_succ]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

theorem exceptional_case_2 : Nat.Pseudoperfect 44143050654022355217 := by
  apply pseudoperfect_of_excess (n := 44143050654022355217) (excess := 864261409369566) (by decide)
    (witness := {847096594846047, 16850621454093, 309652734807, 4425074199, 113463441, 1772281, 23653, 1029, 13, 3})
  · rewrite [show (44143050654022355217 : ℕ) = 3^3 * 7^3 * 13^2 * 31^3 * 41^2 * 109^1 * 5167^1 by decide,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^3 * 41^2 * 109^1) (5167^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^3 * 41^2) (109^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 31^3) (41^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2) (31^3)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3) (13^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3) (7^3))]
    rewrite [ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 3),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 7),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 13),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 31),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 41),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 109),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 5167)]
    norm_num [Finset.sum_range_succ]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

theorem exceptional_case_3 : Nat.Pseudoperfect 23402337571366299 := by
  apply pseudoperfect_of_excess (n := 23402337571366299) (excess := 14357989299402) (by decide)
    (witness := {12908073674223, 1418581413067, 30517211907, 782492613, 34193957, 311799, 1833, 3})
  · rewrite [show (23402337571366299 : ℕ) = 3^3 * 7^3 * 13^2 * 37^1 * 47^1 * 53^2 * 3061^1 by decide,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^1 * 47^1 * 53^2) (3061^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^1 * 47^1) (53^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^1) (47^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2) (37^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3) (13^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3) (7^3))]
    rewrite [ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 3),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 7),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 13),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 37),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 47),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 53),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 3061)]
    norm_num [Finset.sum_range_succ]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

theorem exceptional_case_4 : Nat.Pseudoperfect 1452078494981598393 := by
  apply pseudoperfect_of_excess (n := 1452078494981598393) (excess := 25033348163214) (by decide)
    (witness := {24667105423779, 354863008773, 11325352311, 53195233, 1181817, 1281, 13, 7})
  · rewrite [show (1452078494981598393 : ℕ) = 3^3 * 7^3 * 13^2 * 37^3 * 43^1 * 61^1 * 6983^1 by decide,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^3 * 43^1 * 61^1) (6983^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^3 * 43^1) (61^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2 * 37^3) (43^1)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3 * 13^2) (37^3)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3 * 7^3) (13^2)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^3) (7^3))]
    rewrite [ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 3),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 7),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 13),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 37),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 43),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 61),
      ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 6983)]
    norm_num [Finset.sum_range_succ]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by norm_num, by norm_num⟩
  · norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

#print axioms pseudoperfect_of_excess
#print axioms proper_divisors_deficient_iff
#print axioms exceptional_case_1
#print axioms exceptional_case_2
#print axioms exceptional_case_3
#print axioms exceptional_case_4

end Erdos470Audit
