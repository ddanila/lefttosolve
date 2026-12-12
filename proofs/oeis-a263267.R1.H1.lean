import OMAReductions.R_oeis_a263267_R1

/-!
For m = (r+1)² + a, every divisor greater than r has a complementary
divisor at most r+1+a. The two ranges contain at most 2r+1+a candidates
in total. Thus m minus its divisor count is at least r².
-/

open Finset OMA.S_oeis_a263267

theorem OMA.solution : OMA.R_oeis_a263267_R1.H1 := by
  intro r m hm
  let a := m - (r+1)^2
  have em : m = (r+1)^2 + a := by unfold a; omega
  have sub : m.divisors ⊆ Icc 1 r ∪ (Icc 1 (r+1+a)).image (fun c => m/c) := by
    intro d hd
    apply mem_union.mpr
    by_cases small : d ≤ r
    · exact Or.inl (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,small⟩)
    obtain ⟨c,hc⟩ := (Nat.mem_divisors.mp hd).1
    have pos : 0 < c := by
      by_contra! h
      rw [show c = 0 by omega, mul_zero] at hc
      nlinarith
    have le : c ≤ r+1+a := by
      by_contra! h
      have := Nat.mul_le_mul (show r+1 ≤ d by omega) (show r+1+a+1 ≤ c by omega)
      nlinarith
    exact Or.inr (mem_image.mpr ⟨c,mem_Icc.mpr ⟨pos,le⟩,
      by rw [hc,Nat.mul_div_cancel _ pos]⟩)
  have size := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at size
  unfold A049820
  have : r^2 + m.divisors.card ≤ m := by nlinarith
  omega
