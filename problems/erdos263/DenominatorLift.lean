import HeightGCD

/-! Exact inverse step for reduced denominators, including nontrivial cancellation. -/
namespace DenominatorLift263
open Joint263

def Step (u x g v w b : ℕ) := b*u = v + g*x ∧ b*v = g*w

theorem quadratic {u x g v w b : ℕ} (a : Step u x g v w b) :
    v^2 + g*x*v = g*u*w := by
  have t := congrArg (fun z => z*v) a.1
  change b*u*v = (v+g*x)*v at t
  rw [mul_right_comm,a.2] at t
  nlinarith

theorem square {u x g v w b : ℕ} (a : Step u x g v w b) :
    (2*v+g*x)^2 = (g*x)^2+4*g*u*w := by
  linear_combination (norm := ring) 4 * quadratic a

theorem inverse {u x g w : ℕ} (up : 0 < u) :
    (∃ v b, 0 < v ∧ Step u x g v w b) ↔
    ∃ r : ℕ, g*x < r ∧ r^2 = (g*x)^2+4*g*u*w ∧ 2*u ∣ r+g*x := by
  constructor
  · rintro ⟨v,b,vp,a⟩
    refine ⟨2*v+g*x,by omega,square a,b,?_⟩
    rw [mul_assoc,mul_comm u b,a.1]
    ring
  rintro ⟨r,lt,eq,b,hb⟩
  have e : r+g*x = 2*(b*u) := by rw [hb,mul_assoc,mul_comm u b]
  let v := b*u-g*x
  have vp : 0 < v := by unfold v; omega
  have a : b*u = v+g*x := by unfold v; omega
  have z : r = 2*v+g*x := by omega
  rw [z] at eq
  have t : v^2+g*x*v = g*u*w := by nlinarith
  refine ⟨v,b,vp,a,?_⟩
  apply Nat.eq_of_mul_eq_mul_right up
  rw [mul_right_comm,a]
  linear_combination (norm := ring) t

theorem unique {u x g v w b y c : ℕ} (up : 0 < u)
    (a : Step u x g v w b) (d : Step u x g y w c) : v = y ∧ b = c := by
  have e := (square a).trans (square d).symm
  have eq : 2*v+g*x = 2*y+g*x := by
    rcases lt_trichotomy (2*v+g*x) (2*y+g*x) with l | h | l
    · exact False.elim ((Nat.pow_lt_pow_left l (by decide : 2 ≠ 0)).ne e)
    · exact h
    exact False.elim ((Nat.pow_lt_pow_left l (by decide : 2 ≠ 0)).ne e.symm)
  have z : v = y := by omega
  exact ⟨z,Nat.eq_of_mul_eq_mul_right up (by rw [a.1,d.1,z])⟩

theorem window {u g v w b c : ℕ → ℕ} {m n : ℕ} (up : ∀ i, 0 < u i)
    (a : ∀ i, m ≤ i → i < n → Step (u i) (u (i+1)) (g i) (v i) (v (i+1)) (b i))
    (d : ∀ i, m ≤ i → i < n → Step (u i) (u (i+1)) (g i) (w i) (w (i+1)) (c i))
    (last : v n = w n) :
    ∀ i, m ≤ i → i < n → v i = w i ∧ b i = c i := by
  suffices ∀ k i : ℕ, n ≤ i+k → m ≤ i → i < n → v i = w i ∧ b i = c i from
    fun i => this n i (by omega)
  intro k
  induction k with
  | zero => intro i h _ l; omega
  | succ k ih =>
    intro i r mi l
    have e : v (i+1) = w (i+1) := by
      by_cases endp : i+1 = n
      · rw [endp,last]
      exact (ih (i+1) (by omega) (by omega) (by omega)).1
    exact unique (up i) (a i mi l) (by rw [e]; exact d i mi l)

theorem orbit {b u v g U : ℕ → ℕ} (o : Orbit b u v g U) (i : ℕ) :
    Step (u i) (u (i+1)) (g i) (v i) (v (i+1)) (b i) := (o.move i).2

theorem parity {u x g v w b : ℕ} (a : Step u x g v w b)
    (bo : b % 2 = 1) (vo : v % 2 = 1) (go : g % 2 = 1) : u % 2 ≠ x % 2 := by
  have t := congrArg (fun z => z % 2) a.1
  change b*u % 2 = (v+g*x) % 2 at t
  rw [Nat.add_mod,Nat.mul_mod b,Nat.mul_mod g,bo,vo,go,one_mul,one_mul] at t
  omega

#print axioms quadratic
#print axioms square
#print axioms inverse
#print axioms unique
#print axioms window
#print axioms orbit
#print axioms parity
end DenominatorLift263

namespace DenominatorLift263

/-- Only the equations in a residue ring. This omits positivity and the rate limit. -/
def Local {R : Type*} [CommRing R] (u v b g x w : R) :=
  b*u = v + g*x ∧ b*v = g*w

/-- From a signed state to its negative via one simultaneous cancellation.
Iterate with the opposite sign to return to the initial state. -/
theorem signedPair {R : Type*} [CommRing R] (p x s : R) :
    Local (s*(1+p*x)) (s*p) p (p^2) (s*x) s ∧
    Local (s*x) s (-p) 1 ((-s)*(1+p*x)) ((-s)*p) := by
  unfold Local
  constructor <;> constructor <;> ring

/-- Two clean steps negate any state, so four can extend a modular loop. -/
theorem padding {R : Type*} [CommRing R] (u v : R) :
    Local u v 1 1 (u-v) v ∧ Local (u-v) v (-1) 1 (-u) (-v) := by
  unfold Local
  constructor <;> constructor <;> ring

#print axioms signedPair
#print axioms padding
end DenominatorLift263

namespace DenominatorLift263

-- After eliminating the middle denominator only five residues remain.
set_option maxHeartbeats 800000 in
private theorem small :
    ∀ a z v b c : ZMod 3, a ≠ 0 → v ≠ 0 → b ≠ 0 → c ≠ 0 →
      b*a = v+z → c*z ≠ b*v+a := by decide

/-- Two consecutive unit inputs and a unit starting denominator prohibit
a return to the same weighted nonzero residue two steps later. -/
theorem obstruction {u x y g h v w t b c : ℕ}
    (i : Step u x g v w b) (j : Step x y h w t c)
    (up : (u : ZMod 3) ≠ 0) (vp : (v : ZMod 3) ≠ 0)
    (bp : (b : ZMod 3) ≠ 0) (cp : (c : ZMod 3) ≠ 0) :
    (h : ZMod 3)*y ≠ (g : ZMod 3)*u := by
  have cast (a d : ℕ) (e : a = d) : (a : ZMod 3) = d := congrArg Nat.cast e
  have a := cast _ _ i.1
  have d := cast _ _ i.2
  have e := cast _ _ j.1
  push_cast at a d e
  have gp : (g : ZMod 3) ≠ 0 := by
    intro z
    rw [z,zero_mul] at d
    exact mul_ne_zero bp vp d
  have sq := (show ∀ z : ZMod 3, z ≠ 0 → z*z = 1 by decide) _ gp
  intro eq
  apply small _ _ _ _ _ up vp bp cp a
  rw [mul_left_comm,e,eq,mul_add,← d,← mul_assoc,sq,one_mul]

#print axioms obstruction
end DenominatorLift263
