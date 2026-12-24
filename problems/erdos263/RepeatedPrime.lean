import Nonmonic

/-! Local constraints for a close pair of cubic roots and periodic certificates. -/
namespace RepeatedPrime263

section
variable {K : Type} [CommRing K]

def delta (d l x : K) := x*(x+d)*(x+l)
def F (d l : K) := (1-d^2)*(1-l^2)*(1-(l-d)^2)

theorem first (d l : K) :
    -delta d l (-1) * delta d l 1 = (1-d^2)*(1-l^2) := by
  unfold delta
  ring

theorem unitPart (d l z : K) (h : z^2 = -delta d l (-1)*delta d l 1) :
    -F d l = z^2*((l-d)^2-1) := by
  rw [h,first]
  unfold F
  ring

theorem second (d l t : K) :
    delta d l (-1)^2 + 4*delta d l (-2)*t =
      (d-1)^2*(l-1)^2 - 8*(d-2)*(l-2)*t := by
  unfold delta
  ring

theorem productIdentity (a b c : K) :
    CubicObstruction263.invariant 1 (-(a+b+c)) (a*b+b*c+c*a) (-(a*b*c)) =
    F (b-a) (b-c) := by
  unfold CubicObstruction263.invariant F
  ring

end

/-- Valuations at the right endpoint after dividing all heights by A.
The first square fixes z. The second is the sum of terms valued x and y. -/
theorem parity {e j h k z w x y b : ℤ} (binary : b = 0 ∨ b = 1)
    (deep : 4 ≤ h) (total : k = 4*e-4*j+h)
    (one : 2*z = h-2*j) (left : x = 2*(h-b-j))
    (right : y = 3*b-j+z) (sq : y < x → 2*w = y) :
    y < x ∧ k % 4 = 2*b := by
  omega

theorem upperSplit {k e i j l : ℤ} (big : 4*e+3 < k)
    (total : k = 4*e+i+j+l) (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : 0 ≤ l) :
    2 ≤ i ∨ 2 ≤ j ∨ 2 ≤ l := by omega

theorem cluster {e f : ℤ} (nonmultiple : e % 3 ≠ 0) (same : e = 3*f) : False := by
  omega

/-- Valuation of a sum at a unique minimum, in the nonzero case. -/
theorem uniqueMin {v w m : ℤ} (l : v < w) (sum : m = min v w) : m = v := by
  omega

/-- The irreducible reduction X^3+X+1 prevents a square modulo four.
Coordinates are in the basis 1,X,X^2. -/
theorem noSquare : ∀ u v a b c : ZMod 4, u^2 = 1 → v^2 = 1 →
    a^2-2*b*c*v = (u+1)^2 →
    2*a*b-2*b*c*u-c^2*v = -9*v →
    b^2+2*a*c-c^2*u = -3*(u+1) → False := by
  decide +kernel

/-- Finite test of every residue vector in the supplied periods. -/
def rejects {n : ℕ} (period : Fin n → ℕ) (ok : (Fin n → ℕ) → Bool) : Bool :=
  decide (∀ v : (i : Fin n) → Fin (period i), ok (fun i => (v i).val) = false)

theorem cover {n : ℕ} {period : Fin n → ℕ} {ok : (Fin n → ℕ) → Bool}
    (pos : ∀ i, 0 < period i)
    (stable : ∀ v, ok v = ok (fun i => v i % period i))
    (bad : rejects period ok = true) (v : Fin n → ℕ) : ok v = false := by
  rw [stable v]
  unfold rejects at bad
  exact of_decide_eq_true bad (fun i => ⟨v i % period i, Nat.mod_lt _ (pos i)⟩)

theorem periodic {K : Type} [Monoid K] (x : K) {m : ℕ} (period : x^m = 1)
    (n : ℕ) : x^n = x^(n%m) := by
  calc
    x^n = x^(n%m+m*(n/m)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]

theorem oddPower (p : ZMod 8) (unit : p^2 = 1) (k : ℕ) (even : k%2 = 0)
    (base : ZMod 8) (h : base*p^k = 5) : base = 5 := by
  rwa [periodic p unit k,even,pow_zero,mul_one] at h

theorem primeCases : ∀ p : ℕ, p ∈ [5,7,17,19] →
    ∀ x : ℕ, x < p → x^2 % p ≠ 27 % p := by
  intro p hp
  simp at hp
  rcases hp with rfl|rfl|rfl|rfl <;> intro x h <;> interval_cases x <;> decide

/-- After division by the known powers, z is the unit of the first
square root and w is the unit of the second. -/
theorem quartic {K : Type} [CommRing K] {z w l c a i : K}
    (first : a^4*z^2*l*(l-c) = -i) (second : w^2 = (l-c)*z) :
    (a*w)^4*l = -i*(l-c) := by
  calc
    _ = a^4*(w^2)^2*l := by ring
    _ = _ := by rw [second,← first]; ring

theorem oddQuartic {K : Type} [CommRing K] {z w l a i : K}
    (first : a^4*z^2*l^2 = -i) (second : w^2 = 8*l*z) :
    (a*w)^4 = -64*i := by
  calc
    _ = a^4*(w^2)^2 := by ring
    _ = _ := by rw [second]; linear_combination 64*first

theorem depthFour (a b : ℕ) (ap : 0 < a) (e : 2*a+b = 4) :
    max a b = 2 := by omega

theorem binaryFour (l u : ℤ) (odd : l%2 = 1) (test : (u*(l-8)-l)%16 = 0) :
    u%16 = 9 := by
  have eq : (u%16 * ((l-8)%16))%16 = l%16 := by
    rw [← Int.mul_emod]
    omega
  have h : (l-8)%16 = 1 ∨ (l-8)%16 = 3 ∨ (l-8)%16 = 5 ∨ (l-8)%16 = 7 ∨
      (l-8)%16 = 9 ∨ (l-8)%16 = 11 ∨ (l-8)%16 = 13 ∨ (l-8)%16 = 15 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] at eq <;> omega

theorem thirteen : ∀ x : ℕ, x < 13 → x^4 % 13 ≠ (64*27) % 13 := by
  intro x h
  interval_cases x <;> decide

#print axioms quartic
#print axioms oddQuartic
#print axioms depthFour
#print axioms binaryFour
#print axioms thirteen
#print axioms first
#print axioms unitPart
#print axioms second
#print axioms productIdentity
#print axioms parity
#print axioms upperSplit
#print axioms cluster
#print axioms uniqueMin
#print axioms noSquare
#print axioms cover
#print axioms periodic
#print axioms oddPower
#print axioms primeCases
end RepeatedPrime263
