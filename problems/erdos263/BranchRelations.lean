import RootUnits

/-! Eliminate sibling roots and check a third-step obstruction over F₁₃². -/
namespace BranchRelations263

section
variable {K : Type} [CommRing K]

theorem edge (x y z t : K) (h : z*(z+y) = x*t) :
    (2*z+y)^2 = y^2+4*x*t := by linear_combination 4*h

def next (a b c w : K) := b^2 + 2*c*(w-a)

theorem siblings (a b c w h : K) (hw : w^2 = h) :
    next a b c w * next a b c (-w) = (b^2-2*c*a)^2-4*c^2*h := by
  unfold next
  linear_combination -4*c^2*hw

theorem triple (a b c t w : K) (hw : w^2 = a^2+4*b*t) :
    (a^2-4*b*t)*next a b c w*next a b c (-w) =
      (a^2-4*b*t)*(b^2-2*c*a)^2-4*c^2*(a^4-16*b^2*t^2) := by
  rw [mul_assoc,siblings _ _ _ _ _ hw]
  ring

theorem fourth (a b c d w v : K) (hv : v^2 = next a b c w) :
    next b c d v * next b c d (-v) =
      (c^2-2*d*b)^2-4*d^2*next a b c w := siblings _ _ _ _ _ hv
end

abbrev F := ZMod 13
abbrev Q := F × F

def word (u v t : F) (i : ℕ) := (t+i)^3+u*(t+i)+v

def Edges (u v : F) := ∀ (t : F) (j : ℕ), j ≤ 3 →
    ∃ c : ℕ → F, ∀ i < j, c i^2*word u v t i + word u v t (i+2) =
      (c i+c (i+1))*word u v t (i+1)

set_option maxHeartbeats 3000000 in
theorem reduce (u v : F) (r : (1+u)^2*(1+4*u)+27*v^2 = 8) (e : Edges u v) :
    u = 8 ∧ v = 0 := by
  have check : ∀ x y : F, (1+x)^2*(1+4*x)+27*y^2 = 8 →
      (x = 8 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 12) ∨
      (x = 4 ∧ y = 5) ∨ (x = 4 ∧ y = 8) ∨ (x = 9 ∧ y = 0) ∨
      (x = 10 ∧ y = 0) := by decide +kernel
  have bad (t : F) (j : ℕ) (hj : j ≤ 3) (b : CoverWord263.rejects (word u v t) j) : False := by
    obtain ⟨c,h⟩ := e t j hj
    exact CubicObstruction263.certificate (c := c) b h
  rcases check u v r with ok|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ok
  · exact (bad 6 1 (by decide) (by decide +kernel)).elim
  · exact (bad 5 1 (by decide) (by decide +kernel)).elim
  · exact (bad 10 2 (by decide) (by decide +kernel)).elim
  · exact (bad 11 3 (by decide) (by decide +kernel)).elim
  · exact (bad 1 1 (by decide) (by decide +kernel)).elim
  · exact (bad 6 3 (by decide) (by decide +kernel)).elim

-- In the basis 1,x with x² = -8. Pair addition and negation are pointwise.
def mul (a b : Q) : Q := (a.1*b.1-8*a.2*b.2,a.1*b.2+a.2*b.1)
def sq (a : Q) := mul a a
def shift (i : F) : Q := (i^3-16*i,3*i^2)
def S := -mul (shift (-1)) (shift 1)
def H (t : Q) := sq (shift (-1)) + mul (4,0) (mul (shift (-2)) t)
def G (w : Q) := sq (shift (-2)) + mul (2,0) (mul (shift (-3)) (w-shift (-1)))
def M (t w : Q) := mul (H (-t)) (mul (G w) (G (-w)))

theorem first : ∀ a b : F, sq (a,b) = S → (a,b) = ((0,6) : Q) ∨ (a,b) = ((0,7) : Q) := by
  decide +kernel

theorem second : ∀ a b : F, sq (a,b) = H (0,6) →
    (a,b) = ((3,7) : Q) ∨ (a,b) = ((10,6) : Q) := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem terminal : ∀ a b : F, sq (a,b) ≠ H (0,7) ∧ sq (a,b) ≠ G (3,7) ∧
    sq (a,b) ≠ G (10,6) ∧ sq (a,b) ≠ M (0,6) (3,7) ∧
    sq (a,b) ≠ M (0,6) (10,6) := by decide +kernel

def Relation := ∃ t w z : Q, sq t = S ∧ sq w = H t ∧
    (sq z = H (-t) ∨ sq z = G w ∨ sq z = G (-w) ∨ sq z = M t w)

theorem blocked : ¬ Relation := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨x,y⟩,t,w,z⟩
  rcases first a b t with h|h
  · rw [h] at w z
    have e := terminal x y
    rcases second c d w with l|l <;> rw [l] at z
    · rw [show -((0,6):Q) = (0,7) by decide,show -((3,7):Q) = (10,6) by decide] at z
      tauto
    · rw [show -((0,6):Q) = (0,7) by decide,show -((10,6):Q) = (3,7) by decide] at z
      tauto
  · rw [h] at w
    exact (terminal c d).1 w

theorem conflict (u v : F) (e : Edges u v) (lifted : u = 8 → v = 0 → Relation) :
    (1+u)^2*(1+4*u)+27*v^2 ≠ 8 := by
  intro r
  obtain ⟨a,b⟩ := reduce u v r e
  exact blocked (lifted a b)

theorem families (base : F) (h : base = -864 ∨ base = 55296) (n : ℕ) :
    base*5^(4*n) = 8*(100:F)^4 := by
  rw [pow_mul,show (5:F)^4 = 1 by decide,one_pow]
  rcases h with rfl|rfl <;> decide

#print axioms edge
#print axioms siblings
#print axioms triple
#print axioms fourth
#print axioms reduce
#print axioms first
#print axioms second
#print axioms terminal
#print axioms blocked
#print axioms conflict
#print axioms families
end BranchRelations263
