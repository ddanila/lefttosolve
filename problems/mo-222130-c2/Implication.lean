-- corrects: mo-222130
import Mathlib

/-!
# The abc conjecture when a and b are S-smooth integers

Source: https://mathoverflow.net/questions/222130

Fix a finite set `S` of primes and `ε > 0`. The question: are there finitely many solutions of
`a + b = c` with `c > rad(abc)^(1+ε)`, where `a` and `b` are coprime `S`-smooth integers? The number
`c` is not required to be `S`-smooth.

What changed: the original statement took `a` and `b` positive. The question speaks of integers, and
its special case with one prime contains `p^n - 1`, that is `a = p^n` and `b = -1`.

## Conventions

* `a` and `b` are nonzero integers of either sign. Smoothness and the radical are taken on absolute
  values.
* The condition `c > rad(abc)^(1+ε)` makes `c` positive.
-/

namespace OMA.S_mo_222130_c2

end OMA.S_mo_222130_c2


namespace OMA.S_mo_222130_c2

private theorem triple {x y z : ℕ} (hxy : x.Coprime y) (hxz : x.Coprime z)
    (hyz : y.Coprime z) : ({x, y, z} : Set ℕ).Pairwise Nat.Coprime := by
  intro u hu v hv hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact hxy | exact hxz | exact hyz | exact hxy.symm | exact hxz.symm
          | exact hyz.symm | exact (hne rfl).elim

/-- Finiteness for positive abc exceptions implies the signed smooth case.
The radical below is the published definition unfolded. -/
theorem of_abc (abc : ∀ (ε : ℝ), 0 < ε →
    {(x, y, z) : ℕ × ℕ × ℕ | 0 < x ∧ 0 < y ∧ 0 < z ∧
      ({x, y, z} : Set ℕ).Pairwise Nat.Coprime ∧ x + y = z ∧
      (((x * y * z).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) < z}.Finite) : ∀ (S : Finset ℕ) (ε : ℝ), (∀ p ∈ S, Nat.Prime p) → 0 < ε →
      {(a, b, c) : ℤ × ℤ × ℤ |
        a ≠ 0 ∧ b ≠ 0 ∧ IsCoprime a b ∧ a + b = c ∧
        a.natAbs.primeFactors ⊆ S ∧ b.natAbs.primeFactors ⊆ S ∧
        (((a * b * c).natAbs.primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite := by
  intro S ε _ hε
  let f : ℕ × ℕ × ℕ → ℤ × ℤ × ℤ := fun (x,y,z) => (x,y,z)
  let g : ℕ × ℕ × ℕ → ℤ × ℤ × ℤ := fun (x,y,z) => (-(x : ℤ),z,y)
  let h : ℕ × ℕ × ℕ → ℤ × ℤ × ℤ := fun (x,y,z) => (z,-(x : ℤ),y)
  have fin := abc ε hε
  apply ((fin.image f).union ((fin.image g).union (fin.image h))).subset
  rintro ⟨a,b,c⟩ ⟨ha,hb,hab,hs,_,_,he⟩
  have hc : 0 < c := by
    have hc' : (0 : ℝ) < c := lt_of_le_of_lt (by positivity) he
    exact_mod_cast hc'
  have ab := Int.isCoprime_iff_nat_coprime.mp hab
  obtain ⟨u,v,huv⟩ := hab
  have ac : IsCoprime a c := ⟨u - v, v, by rw [← hs]; linear_combination huv⟩
  have bc : IsCoprime b c := ⟨v - u, u, by rw [← hs]; linear_combination huv⟩
  have ac' := Int.isCoprime_iff_nat_coprime.mp ac
  have bc' := Int.isCoprime_iff_nat_coprime.mp bc
  rw [Int.natAbs_mul, Int.natAbs_mul] at he
  have bound : (((a.natAbs * b.natAbs * c.natAbs).primeFactors.prod id : ℕ) : ℝ)
      ^ (1 + ε) < (c.natAbs : ℝ) := by
    rwa [← Int.cast_natCast c.natAbs, Int.natCast_natAbs, abs_of_pos hc]
  by_cases an : a < 0
  · right; left
    refine ⟨(a.natAbs, c.natAbs, b.natAbs),
      ⟨by omega, by omega, by omega, triple ac' ab bc'.symm, by omega, ?_⟩, ?_⟩
    · rw [mul_right_comm]
      exact bound.trans_le (by exact_mod_cast (show c.natAbs ≤ b.natAbs by omega))
    · simp only [g, Prod.mk.injEq]; omega
  by_cases bn : b < 0
  · right; right
    refine ⟨(b.natAbs, c.natAbs, a.natAbs),
      ⟨by omega, by omega, by omega, triple bc' ab.symm ac'.symm, by omega, ?_⟩, ?_⟩
    · rw [mul_right_comm, mul_comm b.natAbs a.natAbs]
      exact bound.trans_le (by exact_mod_cast (show c.natAbs ≤ a.natAbs by omega))
    · simp only [h, Prod.mk.injEq]; omega
  left
  refine ⟨(a.natAbs, b.natAbs, c.natAbs),
    ⟨by omega, by omega, by omega, triple ab ac' bc', by omega, bound⟩, ?_⟩
  simp only [f, Prod.mk.injEq]; omega

#print axioms of_abc

end OMA.S_mo_222130_c2
