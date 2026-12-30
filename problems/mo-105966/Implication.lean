import OMAReductions.R_mo_105966_R1_H2_R1

/-!
Comparison with Obinna Okechukwu's Theorem 1.1, Hexagon 2612.11519v1.
The converse over infinitely many primes is an explicit hypothesis.

The imported Left to Solve declarations are from Sudharsan Rajendiran,
@bigdegenenergy and @PythonProgrammer77, pinned in the accompanying note.
The imported proof of denominator control credits @bouchetcyril-commits,
@LordMike and @joshuadc11. No use is made of the statement's proof.
-/

namespace DiagonalComparison

open PowerSeries OMA.S_mo_105966
open OMA.R_mo_105966_R1 OMA.R_mo_105966_R1_H2_R1

/-- Rational diagonals from at least one variable. -/
def PositiveDiagonal (f : PowerSeries ℚ) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (P Q : MvPolynomial (Fin k) ℚ),
    MvPolynomial.constantCoeff Q ≠ 0 ∧
    f = diag ((P : MvPowerSeries (Fin k) ℚ) * (Q : MvPowerSeries (Fin k) ℚ)⁻¹)

def Good (f : PowerSeries ℚ) (d p : ℕ) : Prop :=
  p.Prime ∧ (∀ n, ¬ p ∣ (coeff n f).den) ∧ AlgDegLE (ZMod p) (red p f) d

/-- The difficult direction in Theorem 1.1 restricted to rational inputs. -/
def InfinitePrimeConverse : Prop :=
  ∀ (f : PowerSeries ℚ), PositiveDiagonal f →
    ∀ d : ℕ, {p : ℕ | Good f d p}.Infinite → IsAlgebraic (Polynomial ℚ) f

theorem infinitelyMany (f : PowerSeries ℚ) (d N : ℕ)
    (h : ∀ p : ℕ, p.Prime → N < p →
      (∀ n, ¬ p ∣ (coeff n f).den) ∧ AlgDegLE (ZMod p) (red p f) d) :
    {p : ℕ | Good f d p}.Infinite := by
  intro fin
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max B N + 1)
  have hn : N < p := lt_of_le_of_lt (le_max_right B N) hp
  have hb : B < p := lt_of_le_of_lt (le_max_left B N) hp
  exact (not_le_of_gt hb) (hB (show p ∈ {p : ℕ | Good f d p} from ⟨prime, h p prime hn⟩))

/-- The empty diagonal index is constant, giving the series c/(1-X). -/
theorem emptyDiagonal (F : MvPowerSeries (Fin 0) ℚ) :
    AlgDegLE ℚ (diag F) 1 := by
  let a := MvPowerSeries.coeff 0 F
  have eq (n : ℕ) : coeff n (diag F) = a := by
    rw [diag, coeff_mk]
    have h : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 0 => n)) = 0 := by
      ext i
      exact Fin.elim0 i
    rw [h]
  refine linearRelation _ (Polynomial.C a) (1 - Polynomial.X) ?_ ?_
  · intro h
    have e := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
    simp at e
  · rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C,
      sub_mul, one_mul]
    ext n
    cases n with
    | zero => rw [map_sub, eq, coeff_zero_X_mul, sub_zero, coeff_zero_C]
    | succ n => rw [map_sub, coeff_succ_X_mul, eq, eq, sub_self, coeff_C, if_neg (by omega)]

theorem statement (h : InfinitePrimeConverse) : type_of% @OMA.S_mo_105966.main := by
  intro f hf
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d, degree_specializes f d hd⟩
  · rintro ⟨d,N,hN⟩
    obtain ⟨k,P,Q,hQ,he⟩ := hf
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst k
      rw [he]
      exact ⟨1,emptyDiagonal _⟩
    · exact (alg_iff f).mpr
        (h f ⟨k,hk,P,Q,hQ,he⟩ d (infinitelyMany f d N hN))

theorem remaining (h : InfinitePrimeConverse) : OMA.R_mo_105966_R1.H2 := by
  intro f hf _
  exact statement h f hf

end DiagonalComparison

#print axioms DiagonalComparison.emptyDiagonal
#print axioms DiagonalComparison.statement
#print axioms DiagonalComparison.remaining
