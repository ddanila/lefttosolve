import Criterion
import OMAStatements.S_oeis_a267824
import P149
import P241
import P16843
import P2124679
import P2946901
import P16467631
import P17613227

/-! Explicit numerical distinctions between Euler and Wolstenholme primes. -/
namespace Vandiver
open Intervals OMA.S_oeis_a267824

set_option maxHeartbeats 4000000

theorem prime149 : Nat.Prime 149 := by norm_num

theorem sum149 : total 149 (149/4) = (0 : ℕ) := by
  exact reciprocal prime149 (by decide)
    b149_2_0 b149_2_1 (t := 0) (by decide +kernel)

theorem good149 : Good 149 := by
  rw [vanishes prime149 (by decide), sum149, Nat.cast_zero]

theorem prime241 : Nat.Prime 241 := by norm_num

theorem sum241 : total 241 (241/4) = (0 : ℕ) := by
  exact reciprocal prime241 (by decide)
    b241_2_0 b241_2_1 (t := 0) (by decide +kernel)

theorem good241 : Good 241 := by
  rw [vanishes prime241 (by decide), sum241, Nat.cast_zero]

theorem prime16843 : Nat.Prime 16843 := by norm_num

theorem sum16843 : total 16843 (16843/4) = (9598 : ℕ) := by
  exact reciprocal prime16843 (by decide)
    b16843_2_0 b16843_2_1 (t := 9598) (by decide +kernel)

theorem excluded16843 : ¬ Good 16843 := by
  rw [vanishes prime16843 (by decide), sum16843]
  exact (ZMod.natCast_eq_zero_iff 9598 16843).not.mpr (by decide +kernel)

theorem prime2124679 : Nat.Prime 2124679 := by norm_num

theorem sum2124679 : total 2124679 (2124679/4) = (342896 : ℕ) := by
  exact reciprocal prime2124679 (by decide)
    b2124679_2_0 b2124679_2_1 (t := 342896) (by decide +kernel)

theorem excluded2124679 : ¬ Good 2124679 := by
  rw [vanishes prime2124679 (by decide), sum2124679]
  exact (ZMod.natCast_eq_zero_iff 342896 2124679).not.mpr (by decide +kernel)

theorem prime2946901 : Nat.Prime 2946901 := by norm_num

theorem sum2946901 : total 2946901 (2946901/4) = (0 : ℕ) := by
  exact reciprocal prime2946901 (by decide)
    b2946901_2_0 b2946901_2_1 (t := 0) (by decide +kernel)

theorem good2946901 : Good 2946901 := by
  rw [vanishes prime2946901 (by decide), sum2946901, Nat.cast_zero]

theorem prime16467631 : Nat.Prime 16467631 := by norm_num

theorem sum16467631 : total 16467631 (16467631/4) = (0 : ℕ) := by
  exact reciprocal prime16467631 (by decide)
    b16467631_2_0 b16467631_2_1 (t := 0) (by decide +kernel)

theorem good16467631 : Good 16467631 := by
  rw [vanishes prime16467631 (by decide), sum16467631, Nat.cast_zero]

theorem prime17613227 : Nat.Prime 17613227 := by norm_num

theorem sum17613227 : total 17613227 (17613227/4) = (0 : ℕ) := by
  exact reciprocal prime17613227 (by decide)
    b17613227_2_0 b17613227_2_1 (t := 0) (by decide +kernel)

theorem good17613227 : Good 17613227 := by
  rw [vanishes prime17613227 (by decide), sum17613227, Nat.cast_zero]

theorem distinct :
    Good 149 ∧ Good 241 ∧ Good 2946901 ∧ Good 16467631 ∧ Good 17613227 ∧
    ¬ Good 16843 ∧ ¬ Good 2124679 :=
  ⟨good149, good241, good2946901, good16467631, good17613227, excluded16843, excluded2124679⟩

theorem residue : value 2124679 = (2038955 : ℕ) := by
  let : Fact (Nat.Prime 2124679) := ⟨prime2124679⟩
  rw [lehmer prime2124679 (by decide), sum2124679,
    Odd.neg_one_pow (by exact ⟨531169, by decide⟩ : Odd (2124679/2 : ℕ))]
  rw [← div_eq_mul_inv]
  apply (div_eq_iff (show (4 : ZMod 2124679) ≠ 0 from by decide +kernel)).mpr
  decide +kernel

theorem wolstenholme16843 : IsWolstenholmePrime 16843 :=
  ⟨prime16843, binomial prime16843 (k := 4) b16843_1_0 b16843_1_1 (by decide +kernel)⟩

theorem wolstenholme2124679 : IsWolstenholmePrime 2124679 :=
  ⟨prime2124679, binomial prime2124679 (k := 4) b2124679_1_0 b2124679_1_1 (by decide +kernel)⟩

theorem coefficient :
    Nat.choose (2*2946901-1) (2946901-1) ≡ 1 + 1764750 * 2946901^3 [MOD 2946901^4] :=
  binomial prime2946901 (k := 4) b2946901_1_0 b2946901_1_1 (by decide +kernel)

theorem notWolstenholme2946901 : ¬ IsWolstenholmePrime 2946901 := by
  intro h
  have e := coefficient.symm.trans h.2
  exact (by decide +kernel : ¬ (1 + 1764750 * 2946901^3 ≡ 1 [MOD 2946901^4])) e

theorem separation :
    (IsWolstenholmePrime 2124679 ∧ ¬ Good 2124679) ∧
    (Good 2946901 ∧ ¬ IsWolstenholmePrime 2946901) :=
  ⟨⟨wolstenholme2124679, excluded2124679⟩, ⟨good2946901, notWolstenholme2946901⟩⟩

#print axioms Vandiver.distinct
#print axioms Vandiver.residue
#print axioms Vandiver.wolstenholme16843
#print axioms Vandiver.coefficient
#print axioms Vandiver.separation
end Vandiver
