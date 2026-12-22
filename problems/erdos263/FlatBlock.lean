import FlatMinor

/-! Long flat blocks on exact seed windows. The gcd chain rules out
a nonintegral recurrence coefficient without a matrix denominator bound. -/
namespace FlatBlock263
open FlatMinor263 Triples263 HankelRank263 HankelOrbit263

lemma integral {x y z w : ℕ} (same : x.gcd y = y.gcd z)
    (yp : 0 < y) (dz : x.gcd y ∣ z) (dw : y.gcd z ∣ w)
    (r : ℤ) (e : (y:ℤ)*((w:ℤ)+r*y) = (z:ℤ)*((z:ℤ)+r*x)) :
    ∃ a : ℤ, (z:ℤ)+r*x = a*y := by
  let d := x.gcd y
  have pos : (d:ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right x yp).ne'
  have dx : (d:ℤ) ∣ x := by exact_mod_cast Nat.gcd_dvd_left x y
  have dy : (d:ℤ) ∣ y := by exact_mod_cast Nat.gcd_dvd_right x y
  have d1 : (d:ℤ) ∣ z := by exact_mod_cast dz
  have d2 : (d:ℤ) ∣ w := by rw [← same] at dw; exact_mod_cast dw
  obtain ⟨a,ha⟩ := dvd_add d1 (dvd_mul_of_dvd_right dx r)
  obtain ⟨b,hb⟩ := dvd_add d2 (dvd_mul_of_dvd_right dy r)
  have g : (d:ℤ) = y*Nat.gcdA y z+z*Nat.gcdB y z := by
    unfold d; rw [same,Nat.gcd_eq_gcd_ab]
  refine ⟨a*Nat.gcdA y z+b*Nat.gcdB y z,?_⟩
  apply mul_left_cancel₀ pos
  linear_combination ((z:ℤ)+r*x)*g + (y:ℤ)*Nat.gcdA y z*ha +
    (y:ℤ)*Nat.gcdB y z*hb - Nat.gcdB y z*e

variable {b Y : ℕ → ℕ} {L : ℕ}
def good (b Y : ℕ → ℕ) (i : ℕ) :=
  pair (b i) (b (i+1)) (Y i) (Y (i+1)) (Y (i+2)) ∧ Y (i+1) ≠ Y i ∧
  7*Y i ≤ 8*Y (i+1) ∧ 8*Y (i+1) ≤ 9*Y i

lemma plateau (h : ∀ i ≤ L+1, good b Y i) (t : (H Y (L+1)).natAbs < 2^L)
    (nz : H Y (L+1) ≠ 0) :
    ∃ j ≤ L, Nat.gcd (Y j) (Y (j+1)) = Nat.gcd (Y (j+1)) (Y (j+2)) := by
  let d (i : ℕ) := Nat.gcd (Y i) (Y (i+1))
  by_contra! no
  have bound (i : ℕ) (l : i ≤ L+1) : 2^i ≤ d i := by
    induction i with
    | zero => exact Nat.gcd_pos_of_pos_left _ (h 0 (by omega)).1.1
    | succ i ih =>
      have div : d i ∣ d (i+1) := SignedSeed263.nested (h i (by omega)).1
      obtain ⟨k,e⟩ := div
      have pos : 0 < d (i+1) := Nat.gcd_pos_of_pos_left _ (h (i+1) l).1.1
      have big : 2 ≤ k := by
        rcases k with _|_|k
        · rw [e,mul_zero] at pos; omega
        · exact (no i (by omega) (by change d i = d (i+1); rw [e,Nat.zero_add,mul_one])).elim
        · omega
      rw [pow_succ,e]
      exact Nat.mul_le_mul (ih (by omega)) big
  have dv (j : ℕ) : d j ∣ (H Y j).natAbs := by
    have a : (d j:ℤ) ∣ Y j := by exact_mod_cast Nat.gcd_dvd_left (Y j) (Y (j+1))
    have c : (d j:ℤ) ∣ Y (j+1) := by exact_mod_cast Nat.gcd_dvd_right (Y j) (Y (j+1))
    have e : (d j:ℤ) ∣ H Y j := dvd_sub (dvd_mul_of_dvd_left a _) (dvd_pow c (by decide : 2 ≠ 0))
    simpa using Int.natAbs_dvd_natAbs.mpr e
  exact t.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ L)).trans
    ((bound _ le_rfl).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (dv _))))

theorem classify (h : ∀ i ≤ L+1, good b Y i)
    (flat : ∀ i < L, det (lift Y) i = 0)
    (s : (H Y 0).natAbs < 2^L) (t : (H Y (L+1)).natAbs < 2^L) :
    (∀ i ≤ L+1, Y (i+2)+Y i = 2*Y (i+1)) ∨
    (∀ i ≤ L+1, Y (i+2) = Y i) := by
  have pos (i : ℕ) (l : i ≤ L+1) : H Y i ≠ 0 := by
    obtain ⟨p,ne,a,c⟩ := h i l
    unfold H
    exact sub_ne_zero.mpr (by exact_mod_cast regular p ne a c)
  have f (i : ℕ) (l : i < L) : H Y i*H Y (i+2) = H Y (i+1)^2 := by
    have e := condense (lift Y) i
    rw [flat i l,mul_zero,← FlatMinor263.cast,← FlatMinor263.cast,← FlatMinor263.cast] at e
    exact_mod_cast sub_eq_zero.mp e
  obtain ⟨r,sign,ratio⟩ := geometric pos f s t
  obtain ⟨j,l,same⟩ := plateau h t (pos _ le_rfl)
  let F (i : ℕ) := (Y (i+2):ℤ)+r*Y i
  have cross (i : ℕ) (hi : i ≤ L) :
      (Y (i+1):ℤ)*F (i+1) = (Y (i+2):ℤ)*F i := by
    have e := ratio i hi
    unfold H at e
    unfold F
    linear_combination e
  obtain ⟨a,ha⟩ := integral same (h j (by omega)).1.2.1
    (SignedSeed263.row (h j (by omega)).1)
    (SignedSeed263.row (h (j+1) (by omega)).1) r (cross j l)
  have nz (i : ℕ) (hi : i ≤ L+1) : (Y (i+1):ℤ) ≠ 0 := by
    exact_mod_cast (h i hi).1.2.1.ne'
  have all (i : ℕ) (hi : i ≤ L+1) : F i = a*Y (i+1) := by
    rcases le_total j i with up|dn
    · induction i,up using Nat.le_induction with
      | base => exact ha
      | succ i le ih =>
        apply mul_left_cancel₀ (nz i (by omega))
        rw [cross i (by omega),ih (by omega)]; ring
    · induction dn using Nat.decreasingInduction with
      | self => exact ha
      | of_succ i le ih =>
        apply mul_left_cancel₀ (nz (i+1) (by omega))
        rw [← cross i (by omega),ih (by omega)]; ring
  obtain ⟨p,_,lo,hi⟩ := h 0 (by omega)
  obtain ⟨_,_,u,v⟩ := h 1 (by omega)
  have y : (0:ℤ) < Y 1 := by exact_mod_cast p.2.1
  have e := all 0 (by omega)
  unfold F at e all
  norm_num at lo hi u v e
  rcases sign with rfl|rfl
  · have key : a = 2 := by
      by_contra ne
      rcases show a ≤ 1 ∨ 3 ≤ a by omega with q|q
      · have := mul_le_mul_of_nonneg_right q y.le; omega
      · have := mul_le_mul_of_nonneg_right q y.le; omega
    subst a
    left; intro i l
    have := all i l; omega
  · have key : a = 0 := by
      by_contra ne
      rcases show a ≤ -1 ∨ 1 ≤ a by omega with q|q
      · have := mul_le_mul_of_nonneg_right q y.le; omega
      · have := mul_le_mul_of_nonneg_right q y.le; omega
    subst a
    right; intro i l
    have := all i l
    omega

#print axioms integral
#print axioms plateau
#print axioms classify
end FlatBlock263
