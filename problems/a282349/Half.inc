/- Append to the ThreeSquares section of the checked local H1 proof.
The three-square proof there is credited to @xor2k. -/
namespace HalfCenters
open OMA.S_oeis_a282349

private theorem scale (t : ℕ) : 3 * octahedral t = t * (2*t^2+1) := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  generalize (t : ZMod 3) = x
  fin_cases x <;> decide

private theorem pair (a x : ℕ) (ha : a%2=1) (hx : x%2=1) (h : x ≤ a) :
    6 * (octahedral ((a+x)/2) + octahedral ((a-x)/2)) =
      a * (a^2 + 2 + 3*x^2) := by
  generalize hp : (a+x)/2 = p
  generalize hq : (a-x)/2 = q
  have ep : 2*p = a+x := by omega
  have eq : 2*q+x = a := by omega
  have ea : a=p+q := by omega
  have ex : x+q=p := by omega
  rw [ea, ← ex]
  nlinarith only [scale (x+q),scale q]

private theorem odd_coord (x y z : ℤ) (h : (x^2+y^2+z^2)%8=3) :
    x.natAbs%2=1 := by
  have hx := ThreeSquares.sq_mod_eight x
  have hy := ThreeSquares.sq_mod_eight y
  have hz := ThreeSquares.sq_mod_eight z
  have he : x^2%8=1 := by omega
  have h4 : x^2%2=1 := by omega
  rw [sq, Int.mul_emod] at h4
  by_contra bad
  rw [show x%2=0 by omega] at h4
  norm_num at h4

/-- A factorization test with no further restrictions on the quotient.
The three pairs have common index sum a and half-integral center a/2. -/
theorem represent {n t a j : ℕ} (ha : a%2=1) (hj : 8*j+3 ≤ a^2)
    (hn : 2*n = 2*octahedral t + a*(a^2+5+8*j)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  obtain ⟨u,v,w,h⟩ := ThreeSquares.sum_three_sq_of_good (8*(j:ℤ)+3)
    (by omega) (by omega) (by omega)
  have he : u.natAbs^2 + v.natAbs^2 + w.natAbs^2 = 8*j+3 := by
    have e : (u.natAbs : ℤ)^2 + (v.natAbs : ℤ)^2 + (w.natAbs : ℤ)^2 = 8*j+3 := by
      rw [Int.natAbs_sq,Int.natAbs_sq,Int.natAbs_sq,h]
    exact_mod_cast e
  have hu := odd_coord u v w (by omega)
  have hv := odd_coord v w u (by omega)
  have hw := odd_coord w u v (by omega)
  generalize u.natAbs = x, v.natAbs = y, w.natAbs = z at he hu hv hw
  refine ⟨![(a+x)/2,(a-x)/2,(a+y)/2,(a-y)/2,(a+z)/2,(a-z)/2,t], ?_⟩
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero]
  have px := pair a x ha hu (by nlinarith)
  have py := pair a y ha hv (by nlinarith)
  have pz := pair a z ha hw (by nlinarith)
  nlinarith only [px,py,pz,hn,congrArg (fun r => 3*a*r) he]

/-- This input really falls into the pending reduction’s H2. -/
theorem new_case :
    (∀ a t r : ℕ, r ≤ a^2 → r%4 ≠ 0 → r%8 ≠ 7 →
      2815 ≠ 6*octahedral a + octahedral t + 4*a*r) ∧
    ∃ k : Fin 7 → ℕ, 2815 = ∑ i, octahedral (k i) := by
  refine ⟨?_, represent (t:=10) (a:=15) (j:=7) (by decide) (by decide) (by decide)⟩
  have check : ∀ a : Fin 9, ∀ t : Fin 17, ∀ r : Fin (a.val^2+1),
      r.val%4 ≠ 0 → r.val%8 ≠ 7 →
      2815 ≠ 6*octahedral a.val + octahedral t.val + 4*a.val*r.val := by
    decide +kernel
  intro a t r hr h4 h8 eq
  have ha : a < 9 := by
    by_contra! h
    have hc := Nat.pow_le_pow_left h 3
    nlinarith [scale a]
  have ht : t < 17 := by
    by_contra! h
    have hc := Nat.pow_le_pow_left h 3
    nlinarith [scale t]
  exact check ⟨a,ha⟩ ⟨t,ht⟩ ⟨r,Nat.lt_succ_of_le hr⟩ h4 h8 eq

#print axioms represent
#print axioms new_case
end HalfCenters
