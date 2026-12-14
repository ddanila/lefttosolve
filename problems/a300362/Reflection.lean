import OMAReductions.R_oeis_a300362_R1
import Mathlib

/-! Two representations obtained by reflecting the second pair of coordinates. -/
namespace A300362Reflection
open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

private lemma offset_ne {t h : ℤ} (ht : 0 < t) :
    2*h^2 - 10*t*h - 10*t^2 ≠ 0 := by
  intro e
  have eq : (2*h-5*t)^2 = 5*(3*t)^2 := by linear_combination 2*e
  have eq' : (2*(h:ℚ)-5*t)^2 = 5*(3*t)^2 := by exact_mod_cast eq
  have sq : IsSquare ((5 : ℕ) : ℚ) := by
    refine ⟨(2*h-5*t)/(3*t), ?_⟩
    rw [← pow_two,div_pow,eq_div_iff (by positivity)]
    norm_num
    linear_combination -eq'
  exact (by decide : Nat.Prime 5).prime.not_isSquare (Rat.isSquare_natCast_iff.mp sq)

private lemma make (n t : ℕ) (u v : ℤ)
    (norm : 5*(u^2 + v^2) + 50000*(t:ℤ)^4 = (n:ℤ)^2)
    (hu : -40*(t:ℤ)^2 ≤ u ∧ u ≤ 160*(t:ℤ)^2)
    (hv : -30*(t:ℤ)^2 ≤ v ∧ v ≤ 30*(t:ℤ)^2)
    (ev : Even v) :
    ∃ x y z w : ℕ, P n x y z w ∧ (z:ℤ) = 60*(t:ℤ)^2 + 2*v := by
  obtain ⟨m,hm⟩ := ev
  let x := (80*(t:ℤ)^2 + 2*u).toNat
  let y := (160*(t:ℤ)^2 - u).toNat
  let z := (60*(t:ℤ)^2 + 2*v).toNat
  let q := (60*(t:ℤ)^2 - m).toNat
  have hx : (x:ℤ) = 80*(t:ℤ)^2 + 2*u := Int.toNat_of_nonneg (by omega)
  have hy : (y:ℤ) = 160*(t:ℤ)^2 - u := Int.toNat_of_nonneg (by omega)
  have hz : (z:ℤ) = 60*(t:ℤ)^2 + 2*v := Int.toNat_of_nonneg (by omega)
  have hq : (q:ℤ) = 60*(t:ℤ)^2 - m := Int.toNat_of_nonneg (by omega)
  have h : z + 2*(2*q) = 3*((10*t)*(10*t)) := by
    zify
    rw [hz,hq,hm]
    ring
  refine ⟨x,y,z,2*q,⟨?_,⟨20*t,?_⟩,⟨_,h⟩,⟨10*t,?_⟩,⟨q,by omega⟩⟩,hz⟩
  · zify
    rw [hx,hy,hz,hq]
    rw [hm] at norm ⊢
    linear_combination norm
  · zify
    rw [hx,hy]
    ring
  · rw [h,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

/-- The parameter h need not share any factor with t. -/
theorem reflect (h t : ℕ) (ht : 0 < t) (hh : h ≤ 6*t) :
    1 < a (5*(h^2+45*t^2)) := by
  let u := (h:ℤ)^2 + 20*t*h - 5*(t:ℤ)^2
  let v := 2*(h:ℤ)^2 - 10*t*h - 10*(t:ℤ)^2
  let n := 5*(h^2+45*t^2)
  have th : (h:ℤ) ≤ 6*t := by exact_mod_cast hh
  have bound := mul_le_mul_of_nonneg_left th (Int.natCast_nonneg h)
  have bound' := mul_le_mul_of_nonneg_left th (Int.natCast_nonneg t)
  have hu : -40*(t:ℤ)^2 ≤ u ∧ u ≤ 160*(t:ℤ)^2 := by
    unfold u
    constructor <;> nlinarith
  have hv : -30*(t:ℤ)^2 ≤ v ∧ v ≤ 30*(t:ℤ)^2 := by
    unfold v
    constructor <;> nlinarith [sq_nonneg (2*(h:ℤ)-5*t)]
  have ev : Even v := ⟨(h:ℤ)^2 - 5*t*h - 5*(t:ℤ)^2,by unfold v; ring⟩
  have hn : 5*(u^2+v^2)+50000*(t:ℤ)^4 = (n:ℤ)^2 := by
    unfold u v n
    push_cast
    ring
  obtain ⟨x,y,z,w,hp,hz⟩ := make n t u v hn hu hv ev
  obtain ⟨i,j,k,l,hq,hk⟩ := make n t u (-v) (by rw [neg_sq,hn]) hu
    (by constructor <;> omega) ev.neg
  have ne : v ≠ 0 := offset_ne (by exact_mod_cast ht)
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  refine ⟨(x,y,z,w),hp,(i,j,k,l),hq,?_⟩
  intro eq
  simp only [Prod.mk.injEq] at eq
  omega

example : 1 < a 305 := reflect 4 1 (by decide) (by decide)
example : 1 < a 905 := reflect 1 2 (by decide) (by decide)

/-- The factor 3 is automatic when the norm is coprime to 3. -/
private theorem parameters (p u v : ℕ) (hp : ¬ 3 ∣ p) (he : u^2+5*v^2 = p)
    (hv : 0 < v) (lo : v ≤ u) (hi : u ≤ 5*v) :
    ∃ h k : ℕ, 0 < k ∧ h ≤ 6*(2*k) ∧ p^2 = h^2 + 45*(2*k)^2 := by
  have div : 3 ∣ u*v := by
    have table : ∀ a b : ZMod 3, a*b = 0 ∨ a^2+5*b^2 = 0 := by decide
    rcases table u v with h | h
    · exact (ZMod.natCast_eq_zero_iff _ 3).mp (by push_cast; exact h)
    · have h3 : 3 ∣ p := by
        apply (ZMod.natCast_eq_zero_iff _ 3).mp
        rw [← he]
        push_cast
        exact h
      exact (hp h3).elim
  obtain ⟨k,hk⟩ := div
  have hu : 0 < u := lt_of_lt_of_le hv lo
  have hkpos : 0 < k := by have := Nat.mul_pos hu hv; omega
  have eq : p^2 = Nat.dist (u^2) (5*v^2) ^ 2 + 45*(2*k)^2 := by
    rw [← he]
    have hk' : (u:ℤ)*v = 3*k := by exact_mod_cast hk
    rcases le_total (u^2) (5*v^2) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      zify [h]
      linear_combination 20*((u:ℤ)*v+3*k)*hk'
    · rw [Nat.dist_eq_sub_of_le_right h]
      zify [h]
      linear_combination 20*((u:ℤ)*v+3*k)*hk'
  have le : Nat.dist (u^2) (5*v^2) ≤ 6*(2*k) := by
    have h₁ : u^2 ≤ 5*v^2 + 4*(u*v) := by
      nlinarith [Nat.mul_le_mul_right (u+v) hi]
    have h₂ : 5*v^2 ≤ u^2 + 4*(u*v) := by
      nlinarith [Nat.mul_le_mul_right (u+5*v) lo]
    unfold Nat.dist
    omega
  exact ⟨_,k,hkpos,le,eq⟩

/-- Either p or 2p may be represented by the binary form. -/
theorem five (p u v : ℕ) (hp : ¬ 3 ∣ p) (hv : 0 < v) (lo : v ≤ u) (hi : u ≤ 5*v)
    (he : u^2+5*v^2 = p ∨ u^2+5*v^2 = 2*p) : 1 < a (5*p^2) := by
  rcases he with he | he
  · obtain ⟨h,k,hk,le,eq⟩ := parameters p u v hp he hv lo hi
    rw [eq]
    exact reflect _ _ (by positivity) le
  have hn : ¬ 3 ∣ 2*p := by omega
  obtain ⟨h,k,hk,le,eq⟩ := parameters (2*p) u v hn he hv lo hi
  have even : Even (h^2) := by
    rw [mul_pow,mul_pow] at eq
    rw [Nat.even_iff]
    omega
  obtain ⟨j,rfl⟩ := (Nat.even_pow.mp even).1
  have split : p^2 = j^2 + 45*k^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    linear_combination eq
  rw [split]
  exact reflect _ _ hk (by omega)

example : 1 < a (5*29^2) := five 29 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
example : 1 < a (5*7^2) := five 7 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)

end A300362Reflection
