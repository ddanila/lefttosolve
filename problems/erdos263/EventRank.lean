import FlatBlock

/-! A gap for changes in consecutive determinants, and rigidity at fixed value. -/
namespace EventRank263
open FlatMinor263 FlatBlock263 HankelRank263 HankelOrbit263

def d (x : ℕ → ℤ) (i : ℕ) :=
  x i*(x (i+2)*x (i+4)-x (i+3)^2) -
  x (i+1)*(x (i+1)*x (i+4)-x (i+2)*x (i+3)) +
  x (i+2)*(x (i+1)*x (i+3)-x (i+2)^2)

theorem differences (x : ℕ → ℤ) (i : ℕ) :
    let a := x i
    let b := x (i+1)-a
    let c := x (i+2)-2*x (i+1)+a
    let f := x (i+3)-3*x (i+2)+3*x (i+1)-a
    let g := x (i+4)-4*x (i+3)+6*x (i+2)-4*x (i+1)+a
    d x i = (a*c-b^2)*g-a*f^2+2*b*c*f-c^3 := by
  dsimp [d]; ring

theorem quadratic (A B C : ℤ) (i : ℕ) :
    d (fun j => A*j^2+B*j+C) i = -8*A^3 := by
  rw [differences]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring

def four (x : ℕ → ℤ) (i : ℕ) :=
  let a := x i
  let b := x (i+1)
  let c := x (i+2)
  let e := x (i+3)
  let f := x (i+4)
  let g := x (i+5)
  let h := x (i+6)
  a*d x (i+2) - b*(b*(f*h-g*g)-e*(c*h-g*e)+f*(c*g-f*e)) +
  c*(b*(e*h-g*f)-c*(c*h-g*e)+f*(c*f-e*e))-e*d x (i+1)

theorem condense4 (x : ℕ → ℤ) (i : ℕ) :
    d x i*d x (i+2)-d x (i+1)^2 =
    (x (i+2)*x (i+4)-x (i+3)^2)*four x i := by
  dsimp [four,d]; ring

theorem gap (x : ℕ → ℤ) (i : ℕ) (ne : d x i*d x (i+2) ≠ d x (i+1)^2) :
    (x (i+2)*x (i+4)-x (i+3)^2).natAbs ≤
      (d x i*d x (i+2)-d x (i+1)^2).natAbs := by
  have pos := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)
  apply Nat.le_of_dvd pos
  rw [condense4,Int.natAbs_mul]
  exact dvd_mul_right _ _

def M (x : ℕ → ℤ) (i : ℕ) := x i*x (i+2)-x (i+1)^2
def F (x : ℕ → ℤ) (i : ℕ) := x (i+3)-x i

theorem rigid {x : ℕ → ℤ} {L : ℕ}
    (nz : ∀ i ≤ L+1, M x (i+1) ≠ 0)
    (const : ∀ i ≤ L, d x (i+1) = d x i) :
    ∀ i ≤ L+2, M x 1*F x i =
      (F x 0*x 3 - F x 1*x 2)*x (i+1)+(x 1*F x 1 - x 2*F x 0)*x (i+2) := by
  let a := F x 0*x 3 - F x 1*x 2
  let b := x 1*F x 1 - x 2*F x 0
  let c := M x 1
  let R (i : ℕ) := c*F x i = a*x (i+1)+b*x (i+2)
  have both (i : ℕ) (hi : i ≤ L+1) : R i ∧ R (i+1) := by
    induction i with
    | zero => constructor <;> unfold R a b c M <;> ring
    | succ i ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      refine ⟨v,?_⟩
      apply mul_left_cancel₀ (nz i (by omega))
      have w := const i (by omega)
      unfold R F at u v
      unfold d at w
      unfold M F
      linear_combination c*w - (x (i+2)*x (i+4)-x (i+3)^2)*u -
        (x (i+2)*x (i+3)-x (i+1)*x (i+4))*v
  rintro (_|i) l
  · exact (both 0 (by omega)).1
  exact (both i (by omega)).2

#print axioms differences
#print axioms quadratic
#print axioms condense4
#print axioms gap
#print axioms rigid
end EventRank263
