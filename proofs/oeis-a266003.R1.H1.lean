import OMAReductions.R_oeis_a266003_R1

/-!
The fourth powers, cubes and squares in a prime field contain zero and
at least (p-1)/4, (p-1)/3 and (p-1)/2 nonzero elements respectively.
Two applications of Cauchy–Davenport cover the field. For p > 3 only
the origin is singular, and its value is also attained at (0,1,1).
-/

namespace SmoothPowers
open Finset Polynomial
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

private lemma count (d : ℕ) (hd : 0 < d) :
    p - 1 ≤ ((univ.image (fun x : ZMod p => x^d)).card - 1) * d := by
  let S := univ.image (fun x : ZMod p => x^d)
  have hz : (0 : ZMod p) ∈ S := mem_image.mpr ⟨0,mem_univ _,zero_pow hd.ne'⟩
  have sub : univ.erase (0 : ZMod p) ⊆ (S.erase 0).biUnion (fun x => nthRootsFinset d x) := by
    intro x h
    have ne := (mem_erase.mp h).1
    exact mem_biUnion.mpr ⟨x^d,mem_erase.mpr ⟨pow_ne_zero _ ne,
      mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩,(mem_nthRootsFinset hd _).mpr rfl⟩
  have bound : (univ.erase (0 : ZMod p)).card ≤ ∑ _ ∈ S.erase 0, d :=
    (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum fun x _ => (@Multiset.toFinset_card_le (ZMod p) (Classical.decEq _) (nthRoots d x)).trans (card_nthRoots d x)))
  simpa [card_erase_of_mem hz,card_erase_of_mem (mem_univ (0 : ZMod p)),ZMod.card] using bound

private lemma cover (hp : p.Prime) (m : ZMod p) :
    ∃ x y z : ZMod p, x^4 - y^3 + z^2 = m := by
  let S := fun d : ℕ => univ.image (fun x : ZMod p => x^d)
  have ne (d : ℕ) : (S d).Nonempty := univ_nonempty.image _
  have bound (d : ℕ) (hd : 0 < d) : p - 1 ≤ ((S d).card - 1) * d :=
    count d hd
  have a := bound 4 (by decide)
  have b := bound 3 (by decide)
  have c := bound 2 (by decide)
  have ab := ZMod.cauchy_davenport hp (ne 4) (ne 3)
  have abc := ZMod.cauchy_davenport hp (add_nonempty.mpr ⟨ne 4,ne 3⟩) (ne 2)
  have full : S 4 + S 3 + S 2 = univ := by
    apply eq_univ_of_card
    apply le_antisymm (card_le_univ _)
    rw [ZMod.card]
    have := hp.two_le
    omega
  have hm : m ∈ S 4 + S 3 + S 2 := full.symm ▸ mem_univ m
  obtain ⟨r,hr,t,ht,rfl⟩ := mem_add.mp hm
  obtain ⟨s,hs,q,hq,rfl⟩ := mem_add.mp hr
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  obtain ⟨y,_,rfl⟩ := mem_image.mp hq
  obtain ⟨z,_,rfl⟩ := mem_image.mp ht
  exact ⟨x,-y,z,by ring⟩

end SmoothPowers

theorem OMA.solution : OMA.R_oeis_a266003_R1.H1 := by
  intro p hp m
  have two := hp.two_le
  by_cases small : p ≤ 3
  · interval_cases p <;> revert m <;> decide +kernel
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (show ((3 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2*2 by ring]; exact mul_ne_zero h2 h2
  by_cases zero : m = 0
  · exact ⟨0,1,1,0,0,2⁻¹,by simp [zero],by simp [h2]⟩
  obtain ⟨x,y,z,e⟩ := SmoothPowers.cover hp m
  by_cases nx : x = 0
  · by_cases ny : y = 0
    · have nz : z ≠ 0 := by intro h; apply zero; simpa [nx,ny,h] using e.symm
      exact ⟨x,y,z,0,0,(2*z)⁻¹,e,by
        simp only [mul_zero,sub_zero,zero_add]
        exact mul_inv_cancel₀ (mul_ne_zero h2 nz)⟩
    · exact ⟨x,y,z,0,-(3*y^2)⁻¹,0,e,by
      simp only [mul_zero,zero_sub,mul_neg,neg_neg,add_zero]
      exact mul_inv_cancel₀ (mul_ne_zero h3 (pow_ne_zero 2 ny))⟩
  · exact ⟨x,y,z,(4*x^3)⁻¹,0,0,e,by
    simp only [mul_zero,sub_zero,add_zero]
    exact mul_inv_cancel₀ (mul_ne_zero h4 (pow_ne_zero 3 nx))⟩
