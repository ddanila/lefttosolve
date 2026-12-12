import FormalConjectures.Wikipedia.Dickson
import RunCertificates

/-!
The precise implication from the Formal Conjectures statement of Dickson
to A369228, and a necessary parity consequence of the balancing hypothesis.
-/

namespace OmegaProfiles

open Polynomial Finset OMA.R_oeis_a369228_R1

theorem balance_of_dickson (h : type_of% @Dickson.dickson_conjecture) : H2 := by
  intro K _ A B pos admit
  let f (i : ℕ) : ℤ[X] := C (A i : ℤ) * X + C (B i : ℤ)
  let fs := (Icc 1 K).image f
  have good : ∀ F ∈ fs, F.degree = 1 ∧ BunyakovskyCondition F := by
    intro F hF
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hF
    have ha : 0 < (A i : ℤ) := by exact_mod_cast (pos i hi).1
    have deg : (f i).degree = 1 := degree_linear ha.ne'
    have co : (B i).Coprime (A i) := by
      apply Nat.coprime_of_dvd'
      intro p hp hb ha'
      obtain ⟨t,ht⟩ := admit p hp
      exact (ht i hi (dvd_add (dvd_mul_of_dvd_left ha' _) hb)).elim
    have cop : IsCoprime (B i : ℤ) (A i : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using co)
    refine ⟨deg,deg.ge,irreducible_of_degree_eq_one_of_isRelPrime_coeff deg ?_,?_⟩
    · simpa [f,coeff_C_mul] using cop.isRelPrime
    · unfold f
      rwa [leadingCoeff_linear ha.ne']
  have localOK : SchinzelCondition fs := by
    intro p hp
    obtain ⟨t,ht⟩ := admit p hp
    refine ⟨t,fun F hF => ?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hF
    simp only [f,eval_add,eval_mul,eval_C,eval_X]
    exact_mod_cast ht i hi
  have := h fs good localOK
  obtain ⟨t,ht⟩ := Classical.arbitrary {n : ℕ | ∀ F ∈ fs, (F.eval (n : ℤ)).natAbs.Prime}
  refine ⟨t,1,fun i hi => ?_⟩
  have hprime := ht (f i) (mem_image_of_mem _ hi)
  have he : ((f i).eval (t : ℤ)).natAbs = A i*t+B i := by
    simp only [f,eval_add,eval_mul,eval_C,eval_X]
    rw [← Nat.cast_mul,← Nat.cast_add,Int.natAbs_natCast]
  rw [he] at hprime
  rw [Nat.primeFactorsList_prime hprime]
  rfl

theorem conditional (h : type_of% @Dickson.dickson_conjecture) :
    type_of% @OMA.S_oeis_a369228.main :=
  OMA.R_oeis_a369228_R1.main OMA.solution (balance_of_dickson h)

/-- Every binary word occurs in the parities of Big Omega under H2.
Request the word and its complement in one block to remove the unknown shift. -/
theorem parity_words (bal : H2) (k : ℕ) (w : ℕ → ℕ) :
    ∃ n : ℕ, ∀ i ∈ Icc 1 k, (n+i).primeFactorsList.length % 2 = w i % 2 := by
  let g (j : ℕ) := if j ≤ k then w j else w (j-k)+1
  obtain ⟨n,r,hr⟩ := prescribe bal (2*k+15) (by omega) g
  by_cases h : r % 2 = 0
  · refine ⟨n,fun i hi => ?_⟩
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    rw [hr i (mem_Icc.mpr ⟨h₁,by omega⟩),show g i = w i from if_pos h₂]
    omega
  · refine ⟨n+k,fun i hi => ?_⟩
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    rw [add_assoc,hr (k+i) (mem_Icc.mpr ⟨by omega,by omega⟩)]
    unfold g
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
    omega

end OmegaProfiles

#print axioms OmegaProfiles.conditional
#print axioms OmegaProfiles.parity_words
