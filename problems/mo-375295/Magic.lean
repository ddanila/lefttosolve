import Mathlib

namespace FourCouples

-- Equal hypotenuses turn a product into two square entries.
lemma pair (a b c : ℤ) (h : a^2 + b^2 = c^2) :
    c^2 + 2*(a*b) = (a+b)^2 ∧ c^2 - 2*(a*b) = (a-b)^2 := by
  rw [← h]
  constructor <;> ring

lemma unique (a b d e : ℤ) (ha : 0 < a) (hd : 0 < d) (ab : a < b) (de : d < e)
    (h : a^2 + b^2 = d^2 + e^2) (p : a*b = d*e) : (a,b) = (d,e) := by
  have hs : (a+b)^2 = (d+e)^2 := by nlinarith
  have ht : a+b = d+e := by nlinarith
  have hz : (a-d)*(a-e) = 0 := by nlinarith [congrArg (fun z => z*a) ht]
  rcases mul_eq_zero.mp hz with h1|h1
  · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · omega

-- The ordered list certifies distinctness, the eight equalities certify all lines.
def Magic (m x y : ℤ) : Prop :=
    let a := m+x+y
    let b := m-x
    let c := m-y
    let d := m-x-2*y
    let e := m
    let f := m+x+2*y
    let g := m+y
    let h := m+x
    let i := m-x-y
    d < i ∧ i < c ∧ c < b ∧ b < e ∧ e < h ∧ h < g ∧ g < a ∧ a < f ∧
    a+b+c = 3*m ∧ d+e+f = 3*m ∧ g+h+i = 3*m ∧
    a+d+g = 3*m ∧ b+e+h = 3*m ∧ c+f+i = 3*m ∧
    a+e+i = 3*m ∧ c+e+g = 3*m

theorem layout (m x y : ℤ) (hx : 0 < x) (hy : x < y) : Magic m x y := by
  unfold Magic
  dsimp
  repeat' constructor <;> omega

def Square (z : ℤ) : Prop := ∃ n : ℤ, z = n^2

-- Only the first two couples need positivity, ordering and distinctness.
theorem obstruction (c a b d e f g h i : ℤ)
    (ha : 0 < a) (hd : 0 < d) (ab : a < b) (de : d < e)
    (ne : (a,b) ≠ (d,e)) (le : a*b ≤ d*e)
    (u : a^2+b^2=c^2) (v : d^2+e^2=c^2)
    (w : f^2+g^2=c^2) (t : h^2+i^2=c^2)
    (p : a*b+d*e=f*g) (q : f*g+d*e=h*i) :
    ∃ m x y : ℤ, Magic m x y ∧
      Square (m+x+y) ∧ Square (m-x) ∧ Square (m-y) ∧
      Square (m-x-2*y) ∧ Square m ∧ Square (m+x+2*y) ∧
      Square (m+y) ∧ Square (m+x) ∧ Square (m-x-y) := by
  have lt := le.lt_of_ne fun eq => ne (unique a b d e ha hd ab de (u.trans v.symm) eq)
  refine ⟨c^2, 2*(a*b), 2*(d*e), layout _ _ _ (by have := mul_pos ha (ha.trans ab); omega)
    (by omega), ⟨f+g,?_⟩, ⟨a-b,(pair a b c u).2⟩, ⟨d-e,(pair d e c v).2⟩,
    ⟨h-i,?_⟩, ⟨c,rfl⟩, ⟨h+i,?_⟩, ⟨d+e,(pair d e c v).1⟩,
    ⟨a+b,(pair a b c u).1⟩, ⟨f-g,?_⟩⟩
  all_goals
    obtain ⟨r,s⟩ := pair f g c w
    obtain ⟨j,k⟩ := pair h i c t
    omega

end FourCouples

#print axioms FourCouples.obstruction
