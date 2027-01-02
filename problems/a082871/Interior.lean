import Basics
import Finite
import Product
import Short

namespace FactorialSquares

/-- The primes p in (x/2,x] must all divide the second factor. -/
lemma primes_dvd {x Q : ℕ} (sq : IsSquare (x.factorial * (1+Q))) :
    (∏ p ∈ (Finset.Ioc (x/2) x).filter Nat.Prime, p) ∣ 1+Q := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hm
    apply must_divide _ sq
    rw [once_dvd hp' hu (by omega)]
    exact odd_one

lemma required {x Q : ℕ} (hx : 400 ≤ x) (sq : IsSquare (x.factorial * (1+Q))) :
    2^(x/2) ≤ 1+Q :=
  le_trans (prime_product x hx) (Nat.le_of_dvd (by omega) (primes_dvd sq))

lemma factor {x y a : ℕ} (h : x ≤ y) (sq : IsSquare (x.factorial+a*y.factorial)) :
    IsSquare (x.factorial * (1+a*(x+1).ascFactorial (y-x))) := by
  have fac : x.factorial * (x+1).ascFactorial (y-x) = y.factorial := by
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le h]
  rwa [mul_add,mul_one,mul_left_comm _ a,fac]

/-- Every natural coefficient up to the stated exponential bound is excluded. -/
theorem weighted (x y a : ℕ) (hx : 115200 ≤ x) (h : x ≤ y) (ha : a ≤ 2^(x/4)) :
    ¬ IsSquare (x.factorial+a*y.factorial) := by
  by_cases hl : x + 2 * (x/2).sqrt ≤ y
  · exact long_gap x y a hx hl
  intro sq
  exact (short_bound x y a hx h (by omega) ha).not_ge
    (required (by omega) (factor h sq))

lemma no_large {x y : ℕ} (hx : 11 ≤ x) (h : x ≤ y) :
    ¬ IsSquare (x.factorial+y.factorial) := by
  by_cases hg : 115200 ≤ x
  · simpa only [one_mul] using weighted x y 1 hg h (Nat.one_le_iff_ne_zero.mpr (by positivity))
  intro sq
  have hs : IsSquare (x.factorial * (1+(x+1).ascFactorial (y-x))) := by
    rw [mul_add, mul_one, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le h]
    exact sq
  by_cases he : x < 400
  · obtain ⟨p,hp,lo,hi,fail⟩ :=
      finite_part hx he h (bertrand_bound (by omega) h sq)
    apply fail
    apply must_divide _ hs
    rw [once_dvd hp lo hi]
    exact odd_one
  have he' : 400 ≤ x := by omega
  obtain ⟨p,hp,lo,hi,hb⟩ := initial he' (by omega)
  have hy := not_large hp lo hi h sq
  have hl := asc_mono x (show y-x ≤ 2*p-1-x by omega)
  exact hb.not_ge ((required he' hs).trans (Nat.add_le_add_left hl _))

/-- The entire interior, independent of the boundary theorem on factorials plus one. -/
theorem interior (x y : ℕ) (lo : 2 ≤ x) (hi : x ≤ y) :
    IsSquare (x.factorial+y.factorial) ↔ (x=2 ∧ y=2) ∨ (x=4 ∧ y=5) := by
  constructor
  · intro sq
    by_cases h : x ≤ 10
    · exact small lo h hi sq
    · exact (no_large (by omega) hi sq).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

end FactorialSquares
