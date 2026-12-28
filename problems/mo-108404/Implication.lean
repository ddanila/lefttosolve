import Mathlib

/-!
# Kaplansky's sixth conjecture

Source: https://mathoverflow.net/questions/108404
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Conjecture (Kaplansky, 6th of his 1975 Hopf algebra conjectures): for a finite-dimensional
semisimple Hopf algebra `H` over an algebraically closed field of characteristic `0`, the
dimension of every irreducible representation divides `dim H`.

Conventions:
* Irreducible representations are simple left `H`-modules (finite-dimensional automatically, as
  quotients of `H`); `dim` is `Module.finrank` over the base field `k`.
* Semisimple: `H` is a semisimple ring.
-/

namespace OMA.S_mo_108404

end OMA.S_mo_108404

-- Statement check for 1goddogr with Hoshigumo-chan, Theorem 7.3
-- (Hexagon 2612.01429v1). A bound on powers of the eigenvalue is a hypothesis.
-- The cyclic module argument follows @bigdegenenergy, mo-108404.R2.
namespace KaplanskyCheck

/-- An upper bound on the denominator valuation of all powers of N / d. -/
def BoundedPowers (p N d : ℕ) : Prop :=
  ∃ c : ℕ, ∀ m : ℕ, padicValNat p (d ^ m) ≤ padicValNat p (N ^ m) + c

lemma powerBound {p N d : ℕ} (hp : p.Prime) (b : BoundedPowers p N d) :
    padicValNat p d ≤ padicValNat p N := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,h⟩ := b
  have high := h (c+1)
  rw [padicValNat.pow, padicValNat.pow] at high
  by_contra! hlt
  have low := Nat.mul_le_mul_left (c+1) (show padicValNat p N + 1 ≤ padicValNat p d from hlt)
  rw [Nat.mul_add, Nat.mul_one] at low
  omega

def SpectralBound : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
      [FiniteDimensional k H] [IsSemisimpleRing H]
      (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V]
      [FiniteDimensional k V], IsSimpleModule H V → ∀ p : ℕ, p.Prime →
        BoundedPowers p (Module.finrank k H) (Module.finrank k V)

theorem fromSpectralBound (h : SpectralBound) : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
      [FiniteDimensional k H] [IsSemisimpleRing H]
      (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
      IsSimpleModule H V → Module.finrank k V ∣ Module.finrank k H := by
  intro k _ _ _ H _ _ _ _ V _ _ _ _ hV
  obtain ⟨hnt,hs⟩ := (isSimpleModule_iff_toSpanSingleton_surjective (R := H) (M := V)).mp hV
  let : Nontrivial V := hnt
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let : Module.Finite k V := Module.Finite.of_surjective
    ((LinearMap.toSpanSingleton H V v).restrictScalars k) (hs v hv)
  have hd : Module.finrank k V ≠ 0 := Module.finrank_pos.ne'
  by_cases hn : Module.finrank k H = 0
  · rw [hn]
    exact dvd_zero _
  rw [← Nat.factorization_prime_le_iff_dvd hd hn]
  intro p hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  exact powerBound hp (h k H V hV p hp)

end KaplanskyCheck
#print axioms KaplanskyCheck.fromSpectralBound
