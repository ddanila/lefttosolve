import Mathlib

namespace MO495690

abbrev Coord := Fin 6
abbrev V := Coord → F

def weight (i : Coord) : ℕ := i.val + 1

def cocycle (u v : V) : V :=
  fun k => ∑ i : Coord, ∑ j : Coord,
    if i < j ∧ (weight i + weight j) % 7 = weight k then u i * v j else 0

theorem cocycle_add_left (u v w : V) :
    cocycle (u+v) w = cocycle u w + cocycle v w := by
  funext k
  unfold cocycle
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs <;> ring

theorem cocycle_add_right (u v w : V) :
    cocycle u (v+w) = cocycle u v + cocycle u w := by
  funext k
  unfold cocycle
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs <;> ring

@[simp] theorem cocycle_zero_left (v : V) : cocycle 0 v = 0 := by
  funext k
  simp [cocycle]

@[simp] theorem cocycle_zero_right (v : V) : cocycle v 0 = 0 := by
  funext k
  simp [cocycle]

@[simp] theorem cocycle_neg_left (u v : V) : cocycle (-u) v = -cocycle u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cocycle_add_left, neg_add_cancel, cocycle_zero_left]

structure Kernel where
  vector : V
  central : V
  deriving Fintype

@[ext] theorem Kernel.ext' {x y : Kernel}
    (hv : x.vector = y.vector) (hc : x.central = y.central) : x = y := by
  cases x
  cases y
  simp_all

instance : Group Kernel where
  mul x y := ⟨x.vector+y.vector, x.central+y.central+cocycle x.vector y.vector⟩
  one := ⟨0,0⟩
  inv x := ⟨-x.vector,-x.central+cocycle x.vector x.vector⟩
  mul_assoc x y z := by
    apply Kernel.ext'
    · exact add_assoc _ _ _
    · change (x.central+y.central+cocycle x.vector y.vector)+z.central+
          cocycle (x.vector+y.vector) z.vector =
        x.central+(y.central+z.central+cocycle y.vector z.vector)+
          cocycle x.vector (y.vector+z.vector)
      rw [cocycle_add_left, cocycle_add_right]
      abel
  one_mul x := by
    apply Kernel.ext'
    · exact zero_add _
    · change 0+x.central+cocycle 0 x.vector = x.central
      simp
  mul_one x := by
    apply Kernel.ext'
    · exact add_zero _
    · change x.central+0+cocycle x.vector 0 = x.central
      simp
  inv_mul_cancel x := by
    apply Kernel.ext'
    · exact neg_add_cancel _
    · change (-x.central+cocycle x.vector x.vector)+x.central+
          cocycle (-x.vector) x.vector = 0
      rw [cocycle_neg_left]
      abel

def basis (i : Coord) : V := Pi.single i 1

def vectorBasis (i : Coord) : Kernel := ⟨basis i, 0⟩

def centralBasis (i : Coord) : Kernel := ⟨0, basis i⟩

theorem cocycle_basis (i j k : Coord) (r s : F) :
    cocycle (r • basis i) (s • basis j) k =
      if i < j ∧ (weight i + weight j) % 7 = weight k then r*s else 0 := by
  classical
  unfold cocycle basis
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro m _
    simp [Pi.single_eq_of_ne hl]
  · simp

open scoped commutatorElement

theorem commutator_coordinates (x y : Kernel) :
    ⁅x, y⁆ = ⟨0, cocycle x.vector y.vector - cocycle y.vector x.vector⟩ := by
  have he : ⁅x, y⁆ = (x*y)*(y*x)⁻¹ := by
    simp [commutatorElement_def, mul_assoc]
  rw [he, mul_inv_eq_iff_eq_mul]
  apply Kernel.ext'
  · change x.vector+y.vector = 0+(y.vector+x.vector)
    simp [add_comm]
  · change x.central+y.central+cocycle x.vector y.vector =
      (cocycle x.vector y.vector-cocycle y.vector x.vector)+
        (y.central+x.central+cocycle y.vector x.vector)+cocycle 0 (y.vector+x.vector)
    rw [cocycle_zero_left]
    abel

theorem commutator_of_scaled_basis {x y : Kernel} {i j k : Coord} {r s : F}
    (hi : x.vector = r • basis i) (hj : y.vector = s • basis j)
    (hij : i < j) (hk : (weight i + weight j) % 7 = weight k) :
    ⁅x, y⁆ = ⟨0, (r*s) • basis k⟩ := by
  rw [commutator_coordinates, hi, hj]
  refine Kernel.ext' ?_ ?_
  · rfl
  funext l
  change cocycle (r • basis i) (s • basis j) l -
    cocycle (s • basis j) (r • basis i) l = ((r*s) • basis k) l
  rw [cocycle_basis, cocycle_basis]
  have hji := not_lt_of_ge hij.le
  by_cases he : l = k
  · subst l
    simp [hij, hji, hk, basis]
  · have hn : weight k ≠ weight l := by
      intro hh
      apply he
      apply Fin.ext
      unfold weight at hh
      omega
    simp [hij, hji, hk, hn, basis, Pi.single_eq_of_ne he]

theorem alpha_weight_ne_one (i : Coord) : α^(weight i) ≠ 1 := by
  fin_cases i <;> decide

theorem alpha_weights_distinct {i j : Coord} (h : α^(weight i) = α^(weight j)) :
    i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)

def dilate (v : V) : V := fun i => α^(weight i) * v i

theorem dilate_add (u v : V) : dilate (u+v) = dilate u + dilate v := by
  funext i
  exact mul_add _ _ _

private theorem alpha_pow_mod (n : ℕ) : α^(n % 7) = α^n := by
  calc
    α^(n % 7) = α^(n % 7) * (α^7)^(n / 7) := by rw [alpha_pow_seven, one_pow, mul_one]
    _ = α^(n % 7 + 7*(n/7)) := by rw [pow_add, pow_mul]
    _ = α^n := by rw [Nat.mod_add_div]

theorem cocycle_dilate (u v : V) : cocycle (dilate u) (dilate v) = dilate (cocycle u v) := by
  funext k
  unfold cocycle dilate
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs with h
    · have hscale : α^(weight i) * α^(weight j) = α^(weight k) := by
        rw [← pow_add, ← alpha_pow_mod (weight i+weight j), h.2]
      linear_combination u i * v j * hscale
    · simp

noncomputable def dilation : MulAut Kernel where
  toFun x := ⟨dilate x.vector, dilate x.central⟩
  invFun x := ⟨fun i => x.vector i / α^(weight i),
    fun i => x.central i / α^(weight i)⟩
  left_inv x := by
    apply Kernel.ext' <;> funext i
    · exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by decide : α ≠ 0))
    · exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by decide : α ≠ 0))
  right_inv x := by
    apply Kernel.ext' <;> funext i
    · exact mul_div_cancel₀ _ (pow_ne_zero _ (by decide : α ≠ 0))
    · exact mul_div_cancel₀ _ (pow_ne_zero _ (by decide : α ≠ 0))
  map_mul' x y := by
    apply Kernel.ext'
    · exact dilate_add _ _
    · change dilate (x.central+y.central+cocycle x.vector y.vector) =
        dilate x.central+dilate y.central+cocycle (dilate x.vector) (dilate y.vector)
      rw [cocycle_dilate, dilate_add, dilate_add]

theorem dilation_pow_coordinates (n : ℕ) (x : Kernel) (i : Coord) :
    ((dilation^n) x).vector i = (α^(weight i))^n * x.vector i ∧
    ((dilation^n) x).central i = (α^(weight i))^n * x.central i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply]
    change α^(weight i) * ((dilation^n) x).vector i =
      (α^(weight i))^(n+1)*x.vector i ∧ α^(weight i)*((dilation^n) x).central i =
      (α^(weight i))^(n+1)*x.central i
    rw [ih.1, ih.2, pow_succ', mul_assoc]
    simp only [mul_assoc, and_self]

theorem dilation_pow_seven : dilation^7 = 1 := by
  ext x : 1
  apply Kernel.ext' <;> funext i
  · have hh := (dilation_pow_coordinates 7 x i).1
    rwa [← pow_mul, Nat.mul_comm, pow_mul, alpha_pow_seven, one_pow, one_mul] at hh
  · have hh := (dilation_pow_coordinates 7 x i).2
    rwa [← pow_mul, Nat.mul_comm, pow_mul, alpha_pow_seven, one_pow, one_mul] at hh

theorem dilation_fixed {n : Fin 7} (hn : n ≠ 0) {x : Kernel}
    (hx : (dilation^n.val) x = x) : x = 1 := by
  have hscale (i : Coord) : (α^(weight i))^n.val ≠ 1 := by
    fin_cases n <;> fin_cases i <;> first | contradiction | decide
  apply Kernel.ext' <;> funext i
  · have hh := (dilation_pow_coordinates n.val x i).1
    rw [hx] at hh
    change x.vector i = 0
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (hscale i))
    rw [sub_mul, one_mul, ← hh, sub_self]
  · have hh := (dilation_pow_coordinates n.val x i).2
    rw [hx] at hh
    change x.central i = 0
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (hscale i))
    rw [sub_mul, one_mul, ← hh, sub_self]

end MO495690
