import Init

/-! Numeral certificates for the products of consecutive values of j^e+c.
Each leaf records a partial multiplication starting with accumulator x.
The coordinates i and n describe the interval (i, i+n]. -/

namespace Intervals

def atom (e c i : Nat) : Nat := (i+1)^e + c

def two (e c i : Nat) : Nat := atom e c i * atom e c (i+1)
def four (e c i : Nat) : Nat := two e c i * two e c (i+2)
def eight (e c i : Nat) : Nat := four e c i * four e c (i+4)
def sixteen (e c i : Nat) : Nat := eight e c i * eight e c (i+8)

def run (m e c : Nat) (f : Nat → Nat → Nat → Nat) (d : Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, i, x => run m e c f d k (i+d) (x * f e c i % m)

/-- A compositional certificate. The arithmetic meaning is proved in Products. -/
inductive Batch (m e c : Nat) : Nat → Nat → Nat → Nat → Prop
  | small {i n x y} (eq : run m e c atom 1 n i x = y) : Batch m e c i n x y
  | large {i n x y} (eq : run m e c sixteen 16 n i x = y) : Batch m e c i (n*16) x y
  | chain {i n k x y z} (a : Batch m e c i n x y)
      (b : Batch m e c (i+n) k y z) : Batch m e c i (n+k) x z

end Intervals
