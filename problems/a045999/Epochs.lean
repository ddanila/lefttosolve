import Lean

/-! Coefficient identities for the binary run-length doubling epochs. -/

namespace BinaryRunLengths.Epochs

abbrev Signal := Int → Bool

def shift (p : Int) (f : Signal) : Signal := fun i => f (i - p)

def add (f g : Signal) : Signal := fun i => f i ^^ g i

def twoShifts (p q : Int) (f : Signal) : Signal := add (shift p f) (shift q f)

def steps {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f (steps f n a)

theorem steps_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    steps f (a + b) x = steps f b (steps f a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change f (steps f (a + b) x) = f (steps f b (steps f a x))
    rw [ih]

private theorem xor_square (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem twoShifts_square (p q : Int) (f : Signal) :
    twoShifts p q (twoShifts p q f) = twoShifts (2*p) (2*q) f := by
  funext i
  change ((f (i-p-p) ^^ f (i-p-q)) ^^ (f (i-q-p) ^^ f (i-q-q))) =
    (f (i-2*p) ^^ f (i-2*q))
  rw [show i-q-p = i-p-q by omega, show i-p-p = i-2*p by omega,
      show i-q-q = i-2*q by omega, xor_square]

theorem twoShifts_power (p q : Int) (n : Nat) (f : Signal) :
    steps (twoShifts p q) (2^n) f = twoShifts ((2:Int)^n*p) ((2:Int)^n*q) f := by
  induction n generalizing f with
  | zero => simp [steps]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two, steps_add, ih, ih, twoShifts_square]
    simp only [Int.pow_succ', Int.mul_assoc]

/-- Coefficients of (1+x²)/(1+x³), extended by zero at negative indices. -/
def fixed (i : Int) : Bool := decide (0 ≤ i ∧ i % 3 ≠ 1)

def advancing : Signal → Signal := twoShifts 1 (-1)
def pausing : Signal → Signal := twoShifts 0 (-2)

def forcing (i : Int) : Bool := decide (i = -1 ∨ i = 0)
def grow (f : Signal) : Signal := add (advancing f) forcing

theorem fixed_grow : grow fixed = fixed := by
  funext i
  by_cases hn : i < -1
  · have h0 : ¬ 0 ≤ i := by omega
    have h1 : ¬ 1 ≤ i := by omega
    have h2 : ¬ 0 ≤ i + 1 := by omega
    have h3 : ¬ (i = -1 ∨ i = 0) := by omega
    simp [grow, advancing, twoShifts, shift, add, fixed, forcing, h0, h1, h2, h3]
  · by_cases hsmall : i ≤ 0
    · have h : i = -1 ∨ i = 0 := by omega
      rcases h with rfl | rfl <;> decide
    · have h0 : 0 ≤ i := by omega
      have h1 : 1 ≤ i := by omega
      have h2 : 0 ≤ i + 1 := by omega
      have h3 : ¬ (i = -1 ∨ i = 0) := by omega
      have hm1 : (i-1)%3 = (i%3+2)%3 := by omega
      have hm2 : (i+1)%3 = (i%3+1)%3 := by omega
      have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hm with hm | hm | hm <;>
        simp [grow, advancing, twoShifts, shift, add, fixed, forcing,
          h0, h1, h2, h3, hm1, hm2, hm]

private theorem xor_shuffle (a b c d e : Bool) :
    (((a ^^ b) ^^ (c ^^ d)) ^^ e) = (((a ^^ c) ^^ e) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem grow_add_fixed (f : Signal) :
    grow (add fixed f) = add fixed (advancing f) := by
  funext i
  change (((fixed (i-1) ^^ f (i-1)) ^^ (fixed (i-(-1)) ^^ f (i-(-1)))) ^^ forcing i) =
    (fixed i ^^ (f (i-1) ^^ f (i-(-1))))
  rw [xor_shuffle]
  exact congrArg (fun b => b ^^ (f (i-1) ^^ f (i-(-1)))) (congrFun fixed_grow i)

theorem steps_grow_fixed (v : Nat) (f : Signal) :
    steps grow v (add fixed f) = add fixed (steps advancing v f) := by
  induction v with
  | zero => rfl
  | succ v ih => simp only [steps, ih, grow_add_fixed]

theorem advancing_zero_before (f : Signal) (v : Nat) (cutoff : Int)
    (hf : ∀ i < cutoff, f i = false) (i : Int) (hi : i < cutoff - v) :
    steps advancing v f i = false := by
  induction v generalizing i with
  | zero => exact hf i (by simpa using hi)
  | succ v ih =>
    change (steps advancing v f (i-1) ^^ steps advancing v f (i-(-1))) = false
    rw [ih (i-1) (by omega), ih (i-(-1)) (by omega)]
    rfl

def initial (h : Nat) : Signal := add fixed (shift (3 * h) fixed)

theorem growing_top (h v : Nat) (hv : v < 3 * h) :
    steps grow v (initial h) 0 = true := by
  unfold initial
  rw [steps_grow_fixed]
  have hs : ∀ i < (3 * h : Int), shift (3 * h) fixed i = false := by
    intro i hi
    simp [shift, fixed, show ¬ (3 * h : Int) ≤ i by omega]
  have hz := advancing_zero_before _ v (3 * h) hs 0 (by omega)
  change (fixed 0 ^^ steps advancing v (shift (3 * h) fixed) 0) = true
  rw [hz]
  decide

def afterGrowth (h : Nat) : Signal :=
  add (shift (2*h) fixed) (add (shift (4*h) fixed) (shift (6*h) fixed))

private theorem triple_shifts (h : Int) (f : Signal) (i : Int) :
    twoShifts h (-h) (twoShifts h (-h) (twoShifts h (-h) (shift (3*h) f))) i =
      (f i ^^ (f (i-2*h) ^^ (f (i-4*h) ^^ f (i-6*h)))) := by
  rw [twoShifts_square]
  unfold twoShifts add shift
  dsimp only
  rw [show i-2*h-h-3*h = i-6*h by omega,
      show i-2*h-(-h)-3*h = i-4*h by omega,
      show i-2*(-h)-h-3*h = i-2*h by omega,
      show i-2*(-h)-(-h)-3*h = i by omega]
  cases f i <;> cases f (i-2*h) <;> cases f (i-4*h) <;> cases f (i-6*h) <;> rfl

theorem epoch_after_growth (j : Nat) :
    steps grow (3 * 2^j) (initial (2^j)) = afterGrowth (2^j) := by
  unfold initial
  rw [steps_grow_fixed, show 3 * 2^j = (2^j + 2^j) + 2^j by omega, steps_add, steps_add]
  unfold advancing
  simp only [twoShifts_power, Int.mul_one, Int.mul_neg]
  have cast : ((2^j : Nat) : Int) = (2:Int)^j := by exact Int.natCast_pow 2 j
  rw [cast]
  funext i
  unfold afterGrowth add
  rw [triple_shifts]
  simp only [shift, cast]
  cases fixed i <;> cases fixed (i-2*(2:Int)^j) <;>
    cases fixed (i-4*(2:Int)^j) <;> cases fixed (i-6*(2:Int)^j) <;> rfl

theorem pausing_zero_before (f : Signal) (v : Nat) (cutoff : Int)
    (hf : ∀ i < cutoff, f i = false) (i : Int) (hi : i < cutoff - 2*v) :
    steps pausing v f i = false := by
  induction v generalizing i with
  | zero => exact hf i (by simpa using hi)
  | succ v ih =>
    change (steps pausing v f (i-0) ^^ steps pausing v f (i-(-2))) = false
    rw [ih (i-0) (by omega), ih (i-(-2)) (by omega)]
    rfl

theorem pausing_top (h v : Nat) (hv : v < h) (i : Int) (hi : i < 2) :
    steps pausing v (afterGrowth h) i = false := by
  apply pausing_zero_before _ _ (2*h) _ _ (by omega)
  intro j hj
  simp [afterGrowth, add, shift, fixed,
    show ¬ (2*h : Int) ≤ j by omega, show ¬ (4*h : Int) ≤ j by omega,
    show ¬ (6*h : Int) ≤ j by omega]

theorem epoch_doubles (j : Nat) :
    steps pausing (2^j) (steps grow (3 * 2^j) (initial (2^j))) =
      initial (2^(j+1)) := by
  rw [epoch_after_growth]
  unfold pausing
  rw [twoShifts_power]
  have cast : ((2^j : Nat) : Int) = (2:Int)^j := Int.natCast_pow 2 j
  have castNext : ((2^(j+1) : Nat) : Int) = (2:Int)^j * 2 := by
    rw [Int.natCast_pow, Int.pow_succ]
    rfl
  funext i
  simp only [initial, afterGrowth, twoShifts, add, shift, Int.mul_zero, Int.sub_zero,
    cast, castNext]
  let h := (2:Int)^j
  change ((fixed (i-2*h) ^^ (fixed (i-4*h) ^^ fixed (i-6*h))) ^^
      (fixed (i-h*(-2)-2*h) ^^ (fixed (i-h*(-2)-4*h) ^^ fixed (i-h*(-2)-6*h)))) =
    (fixed i ^^ fixed (i-3*(h*2)))
  rw [show i-h*(-2)-2*h = i by omega,
    show i-h*(-2)-4*h = i-2*h by omega,
    show i-h*(-2)-6*h = i-4*h by omega,
    show i-3*(h*2) = i-6*h by omega]
  cases fixed i <;> cases fixed (i-2*h) <;>
    cases fixed (i-4*h) <;> cases fixed (i-6*h) <;> rfl

#print axioms twoShifts_power
#print axioms fixed_grow
#print axioms growing_top
#print axioms epoch_after_growth
#print axioms pausing_top
#print axioms epoch_doubles

end BinaryRunLengths.Epochs
