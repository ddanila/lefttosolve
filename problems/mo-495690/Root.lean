import Mathlib

namespace MO495690

open scoped commutatorElement

private theorem dilate_basis (i : Coord) : dilate (basis i) = α^(weight i) • basis i := by
  funext j
  by_cases h : j = i
  · subst j
    rfl
  · simp [dilate, basis, Pi.single_eq_of_ne h]

theorem no_seventh_root_on_vectors (g : MulAut Kernel)
    (hroot : ∀ x : Kernel, ((g^7) x).vector = dilate x.vector) : False := by
  let r (i : Coord) := induced g (basis i) i
  have hc (i : Coord) : induced g (dilate (basis i)) = dilate (induced g (basis i)) := by
    let x := vectorBasis i
    change induced g (dilate x.vector) = dilate (induced g x.vector)
    rw [← hroot x, induced_vector, induced_vector, ← hroot (g x)]
    have he : g * g^7 = g^7 * g := (Commute.refl g).pow_right 7
    exact congrArg (fun a : MulAut Kernel => (a x).vector) he
  have hb (i : Coord) : induced g (basis i) = r i • basis i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [basis, r]
    · have he := congrFun (hc i) j
      rw [dilate_basis, map_smul] at he
      change α^(weight i) * induced g (basis i) j =
        α^(weight j) * induced g (basis i) j at he
      have hneq : α^(weight i) ≠ α^(weight j) :=
        fun e => h (alpha_weights_distinct e).symm
      have hz : induced g (basis i) j = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hneq)
        rw [sub_mul, he, sub_self]
      rw [hz]
      simp [basis, Pi.single_eq_of_ne h]
  have hr (i : Coord) : r i ≠ 0 := by
    intro hz
    have hh : induced g (basis i) = induced g 0 := by
      rw [hb, hz, zero_smul, map_zero]
    have hzero := congrFun (induced_injective g hh) i
    simp [basis] at hzero
  have hp (i : Coord) (n : ℕ) : ((g^n) (vectorBasis i)).vector = r i^n • basis i := by
    induction n with
    | zero => simp [vectorBasis]
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ← induced_vector, ih, map_smul, hb, smul_smul, pow_succ]
  have hpow (i : Coord) : r i^7 = α^(weight i) := by
    have hh := hp i 7
    rw [hroot, show (vectorBasis i).vector = basis i from rfl, dilate_basis] at hh
    simpa [basis] using (congrFun hh i).symm
  have hrel (i j m n k : Coord) (hij : i < j) (hmn : m < n)
      (hk : (weight i+weight j)%7 = weight k)
      (hk' : (weight m+weight n)%7 = weight k) : r i*r j = r m*r n := by
    have hbase (a : Coord) : (vectorBasis a).vector = (1 : F) • basis a := by
      simp [vectorBasis]
    have he : ⁅vectorBasis i, vectorBasis j⁆ = ⁅vectorBasis m, vectorBasis n⁆ := by
      rw [commutator_of_scaled_basis (hbase i) (hbase j) hij hk,
        commutator_of_scaled_basis (hbase m) (hbase n) hmn hk']
    have hv (a : Coord) : (g (vectorBasis a)).vector = r a • basis a := by
      rw [← induced_vector]
      exact hb a
    have hh := congrArg g he
    rw [map_commutatorElement, map_commutatorElement,
      commutator_of_scaled_basis (hv i) (hv j) hij hk,
      commutator_of_scaled_basis (hv m) (hv n) hmn hk'] at hh
    simpa [basis] using congrArg (fun z : Kernel => z.central k) hh
  exact no_diagonal_root (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
    (hr 0) (hr 1) (hr 2) (hr 5)
    (hrel 0 1 3 5 2 (by decide) (by decide) (by decide) (by decide))
    (hrel 0 2 4 5 3 (by decide) (by decide) (by decide) (by decide))
    (hrel 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide))
    (hrel 0 4 1 3 5 (by decide) (by decide) (by decide) (by decide))
    (hrel 1 5 2 4 0 (by decide) (by decide) (by decide) (by decide))
    (hpow 3) (hpow 4)

end MO495690
