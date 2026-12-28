import Mathlib

/-!
# A056828 H2, checked selection of a local test

-- Credit: @Cameron-Lyons for the two-form reduction and the direction counts.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d477edf20517bfef4c9d45dabbaa07a3d5370890/reductions/oeis-a056828.R1.H1.R1.lean#L1434-L1458
-- Credit: @ddanila for the 92 trials and selection proof.

The input is m = 3n with 5 ∤ m and 9 ∤ m. Every such n supplies at least
the counts specified by one row. The corresponding elimination of the
bad residue classes is checked separately by check.cpp, outside Lean.
-/

namespace A056828.Selection

/-- 0 encodes absence, 1 one direction and 2 two directions. -/
def supply (d p : ℕ) (v : ℤ) : ℕ :=
  if v % p = 0 then 1
  else if (List.range p).any (fun i => ((i:ℤ)^2 + d*v) % p == 0) then 2 else 0

def mode5 (n : ℤ) : ℕ := if 3*n%5 = 1 ∨ 3*n%5 = 4 then 51 else 52
def mode2 (n : ℤ) : ℕ := if n%3 = 1 then 21 else 22

structure Row where
  mode : ℕ
  localCount : ℕ
  a11 : ℕ
  a23 : ℕ
  a31 : ℕ
  a41 : ℕ
  a43 : ℕ
  a47 : ℕ
  deriving DecidableEq

/-- In a mode 51 or 52 row, localCount refers to 3. In a mode 21 or 22
row, it refers to 5. The six other positions refer to the displayed primes. -/
def trials : List Row := [
  ⟨21, 2, 0, 2, 0, 0, 0, 0⟩,
  ⟨21, 2, 0, 0, 2, 0, 0, 0⟩,
  ⟨21, 2, 0, 0, 0, 2, 0, 0⟩,
  ⟨21, 0, 2, 2, 0, 0, 0, 0⟩,
  ⟨21, 0, 0, 2, 0, 2, 0, 0⟩,
  ⟨21, 0, 0, 2, 0, 0, 2, 0⟩,
  ⟨21, 0, 0, 0, 2, 2, 0, 0⟩,
  ⟨21, 0, 0, 0, 2, 0, 2, 0⟩,
  ⟨21, 0, 0, 0, 0, 2, 2, 0⟩,
  ⟨21, 2, 2, 0, 1, 0, 0, 0⟩,
  ⟨21, 2, 1, 0, 0, 1, 0, 0⟩,
  ⟨21, 2, 1, 0, 0, 0, 1, 0⟩,
  ⟨21, 2, 0, 1, 1, 0, 0, 0⟩,
  ⟨21, 0, 1, 1, 2, 0, 0, 0⟩,
  ⟨21, 0, 2, 0, 1, 0, 1, 0⟩,
  ⟨21, 0, 1, 0, 1, 0, 0, 2⟩,
  ⟨21, 0, 2, 0, 0, 1, 0, 1⟩,
  ⟨21, 0, 0, 1, 1, 1, 0, 0⟩,
  ⟨21, 0, 0, 1, 0, 0, 1, 1⟩,
  ⟨22, 2, 2, 0, 0, 0, 0, 0⟩,
  ⟨22, 2, 0, 0, 2, 0, 0, 0⟩,
  ⟨22, 2, 1, 1, 0, 0, 0, 0⟩,
  ⟨22, 2, 1, 0, 0, 1, 0, 0⟩,
  ⟨22, 2, 1, 0, 0, 0, 1, 0⟩,
  ⟨22, 2, 0, 1, 1, 0, 0, 0⟩,
  ⟨22, 2, 0, 1, 0, 1, 0, 0⟩,
  ⟨22, 0, 1, 2, 2, 0, 0, 0⟩,
  ⟨22, 0, 2, 1, 2, 0, 0, 0⟩,
  ⟨22, 0, 2, 2, 0, 1, 0, 0⟩,
  ⟨22, 0, 2, 2, 0, 0, 1, 0⟩,
  ⟨22, 0, 2, 0, 2, 0, 1, 0⟩,
  ⟨22, 0, 2, 0, 0, 2, 1, 0⟩,
  ⟨22, 0, 0, 2, 1, 2, 0, 0⟩,
  ⟨22, 0, 0, 1, 2, 2, 0, 0⟩,
  ⟨22, 0, 0, 2, 2, 1, 0, 0⟩,
  ⟨22, 0, 0, 2, 1, 0, 0, 2⟩,
  ⟨22, 0, 0, 0, 1, 2, 0, 2⟩,
  ⟨22, 0, 0, 0, 2, 1, 0, 2⟩,
  ⟨22, 0, 1, 2, 1, 1, 0, 0⟩,
  ⟨22, 0, 2, 1, 1, 1, 0, 0⟩,
  ⟨22, 0, 1, 1, 2, 1, 0, 0⟩,
  ⟨22, 0, 2, 1, 1, 0, 1, 0⟩,
  ⟨22, 0, 1, 1, 2, 0, 2, 0⟩,
  ⟨22, 0, 1, 2, 1, 0, 2, 0⟩,
  ⟨22, 0, 1, 2, 0, 1, 2, 0⟩,
  ⟨22, 0, 1, 2, 0, 2, 1, 0⟩,
  ⟨22, 0, 2, 1, 0, 1, 1, 0⟩,
  ⟨22, 0, 1, 0, 1, 2, 2, 0⟩,
  ⟨22, 0, 2, 0, 1, 1, 1, 0⟩,
  ⟨22, 0, 1, 0, 2, 1, 2, 0⟩,
  ⟨22, 0, 1, 0, 1, 0, 2, 2⟩,
  ⟨22, 0, 0, 2, 1, 1, 2, 0⟩,
  ⟨22, 0, 0, 1, 1, 2, 0, 1⟩,
  ⟨22, 0, 0, 1, 0, 2, 2, 1⟩,
  ⟨22, 0, 1, 1, 1, 1, 0, 2⟩,
  ⟨51, 1, 2, 2, 1, 0, 0, 0⟩,
  ⟨51, 1, 2, 0, 2, 1, 0, 0⟩,
  ⟨51, 0, 1, 2, 0, 2, 2, 0⟩,
  ⟨51, 1, 0, 1, 2, 2, 1, 0⟩,
  ⟨52, 1, 0, 2, 0, 0, 2, 0⟩,
  ⟨52, 1, 2, 2, 1, 0, 0, 0⟩,
  ⟨52, 1, 1, 2, 2, 0, 0, 0⟩,
  ⟨52, 1, 2, 1, 0, 2, 0, 0⟩,
  ⟨52, 1, 1, 2, 0, 2, 0, 0⟩,
  ⟨52, 1, 2, 2, 0, 1, 0, 0⟩,
  ⟨52, 1, 2, 2, 0, 0, 0, 1⟩,
  ⟨52, 1, 1, 0, 2, 2, 0, 0⟩,
  ⟨52, 1, 2, 0, 2, 1, 0, 0⟩,
  ⟨52, 1, 1, 0, 2, 0, 2, 0⟩,
  ⟨52, 1, 2, 0, 2, 0, 1, 0⟩,
  ⟨52, 1, 2, 0, 2, 0, 0, 2⟩,
  ⟨52, 1, 1, 0, 0, 2, 2, 0⟩,
  ⟨52, 1, 2, 0, 0, 2, 0, 1⟩,
  ⟨52, 1, 0, 1, 2, 2, 0, 0⟩,
  ⟨52, 1, 0, 2, 2, 1, 0, 0⟩,
  ⟨52, 1, 0, 2, 1, 2, 0, 0⟩,
  ⟨52, 1, 0, 1, 2, 0, 2, 0⟩,
  ⟨52, 1, 0, 1, 2, 0, 0, 2⟩,
  ⟨52, 1, 0, 0, 1, 2, 2, 0⟩,
  ⟨52, 1, 1, 2, 1, 1, 0, 0⟩,
  ⟨52, 1, 1, 1, 2, 1, 0, 0⟩,
  ⟨52, 1, 2, 1, 1, 1, 0, 0⟩,
  ⟨52, 1, 1, 1, 2, 0, 1, 0⟩,
  ⟨52, 1, 2, 1, 1, 0, 0, 2⟩,
  ⟨52, 1, 1, 1, 0, 2, 1, 0⟩,
  ⟨52, 1, 2, 1, 0, 1, 0, 1⟩,
  ⟨52, 1, 1, 2, 0, 0, 1, 1⟩,
  ⟨52, 1, 1, 0, 2, 1, 1, 0⟩,
  ⟨52, 1, 2, 0, 1, 1, 1, 0⟩,
  ⟨52, 1, 1, 0, 1, 2, 1, 0⟩,
  ⟨52, 1, 0, 1, 1, 0, 1, 2⟩,
  ⟨52, 1, 1, 1, 1, 1, 0, 1⟩]

def Row.fits (r : Row) (mode c a b e f g h : ℕ) : Bool :=
  r.mode == mode && decide (r.localCount ≤ c) &&
  decide (r.a11 ≤ a) && decide (r.a23 ≤ b) && decide (r.a31 ≤ e) &&
  decide (r.a41 ≤ f) && decide (r.a43 ≤ g) && decide (r.a47 ≤ h)

def Row.applies (r : Row) (n : ℤ) : Bool :=
  r.fits (mode5 n) (supply 5 3 (3*n))
    (supply 5 11 (3*n)) (supply 5 23 (3*n)) (supply 5 31 (3*n))
    (supply 5 41 (3*n)) (supply 5 43 (3*n)) (supply 5 47 (3*n)) ||
  r.fits (mode2 n) (supply 2 5 n)
    (supply 2 11 n) (supply 2 23 n) (supply 2 31 n)
    (supply 2 41 n) (supply 2 43 n) (supply 2 47 n)

theorem supply_eq {p : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p:ℤ)]) (d : ℕ) :
    supply d p a = supply d p b := by
  have E : a % p = b % p := h
  have K : (fun i : ℕ => ((i:ℤ)^2 + d*a) % p == 0) =
      fun i : ℕ => ((i:ℤ)^2 + d*b) % p == 0 := by
    funext i
    have e : ((i:ℤ)^2 + d*a) % p = ((i:ℤ)^2 + d*b) % p :=
      (Int.ModEq.refl ((i:ℤ)^2)).add (h.mul_left (d:ℤ))
    rw [e]
  unfold supply
  rw [E, K]

theorem counts (p : ℕ) (pos : 0 < p)
    (test : ∀ i : Fin p, supply 5 p (3*(i.val:ℤ)) + supply 2 p i.val = 2)
    (n : ℤ) : supply 5 p (3*n) + supply 2 p n = 2 := by
  let i : Fin p := ⟨(n%p).toNat, by
    have := Int.emod_lt_of_pos n (show (0:ℤ)<p by omega)
    omega⟩
  have h : (i.val:ℤ) ≡ n [ZMOD (p:ℤ)] := by
    have hh := Int.emod_nonneg n (show (p:ℤ) ≠ 0 by omega)
    change ((n % p).toNat:ℤ) % p = n % p
    rw [Int.toNat_of_nonneg hh, Int.emod_emod]
  rw [← supply_eq (h.mul_left 3), ← supply_eq h]
  exact test i

theorem small (n : ℤ) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    (mode5 n = 51 ∨ mode5 n = 52) ∧ (mode2 n = 21 ∨ mode2 n = 22) ∧
    supply 5 3 (3*n) = 1 ∧ supply 2 5 n = (if mode5 n = 51 then 2 else 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold mode5
    split <;> simp
  · unfold mode2
    have : n%3 = 1 ∨ n%3 = 2 := by omega
    rcases this with a | b
    · exact Or.inl (if_pos a)
    · exact Or.inr (if_neg (by omega))
  · simp [supply]
  have z : (n % 5) ≡ n [ZMOD 5] := Int.mod_modEq _ _
  rw [← supply_eq (p:=5) z]
  have h : mode5 n = mode5 (n%5) := by
    have hh : 3*(n%5)%5 = 3*n%5 := z.mul_left 3
    unfold mode5
    rw [hh]
  rw [h]
  have k : n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 := by omega
  rcases k with k|k|k|k <;> rw [k] <;> decide

def covered (x y a b e f g h : ℕ) : Bool :=
  trials.any fun r => r.fits x 1 a b e f g h ||
    r.fits y (if x=51 then 2 else 0) (2-a) (2-b) (2-e) (2-f) (2-g) (2-h)

def full (x y : ℕ) : Prop :=
  ∀ a b e f g h : Fin 3, covered x y a b e f g h = true

instance (x y : ℕ) : Decidable (full x y) := by unfold full; infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem table5121 : full 51 21 := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem table5122 : full 51 22 := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem table5221 : full 52 21 := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem table5222 : full 52 22 := by decide +kernel

theorem covers {m n : ℤ} (hm : m = 3*n) (h5 : ¬ 5 ∣ m) (h9 : ¬ 9 ∣ m) :
    ∃ r ∈ trials, r.applies n := by
  have nn3 : ¬ 3 ∣ n := by omega
  have nn5 : ¬ 5 ∣ n := by omega
  obtain ⟨a,b,c,d⟩ := small n nn3 nn5
  have f : full (mode5 n) (mode2 n) := by
    rcases a with a|a <;> rcases b with b|b <;> rw [a,b]
    · exact table5121
    · exact table5122
    · exact table5221
    · exact table5222
  have t11 := counts 11 (by decide) (by decide +kernel) n
  have e11 : supply 2 11 n = 2 - supply 5 11 (3*n) := by omega
  have t23 := counts 23 (by decide) (by decide +kernel) n
  have e23 : supply 2 23 n = 2 - supply 5 23 (3*n) := by omega
  have t31 := counts 31 (by decide) (by decide +kernel) n
  have e31 : supply 2 31 n = 2 - supply 5 31 (3*n) := by omega
  have t41 := counts 41 (by decide) (by decide +kernel) n
  have e41 : supply 2 41 n = 2 - supply 5 41 (3*n) := by omega
  have t43 := counts 43 (by decide) (by decide +kernel) n
  have e43 : supply 2 43 n = 2 - supply 5 43 (3*n) := by omega
  have t47 := counts 47 (by decide) (by decide +kernel) n
  have e47 : supply 2 47 n = 2 - supply 5 47 (3*n) := by omega
  have t := f
    ⟨supply 5 11 (3*n),by omega⟩
    ⟨supply 5 23 (3*n),by omega⟩
    ⟨supply 5 31 (3*n),by omega⟩
    ⟨supply 5 41 (3*n),by omega⟩
    ⟨supply 5 43 (3*n),by omega⟩
    ⟨supply 5 47 (3*n),by omega⟩
  obtain ⟨r,rr,ok⟩ := List.any_eq_true.mp t
  refine ⟨r,rr,?_⟩
  unfold Row.applies
  rw [c,d,e11,e23,e31,e41,e43,e47]
  exact ok

theorem selects {m : ℤ} (h3 : 3 ∣ m) (h5 : ¬ 5 ∣ m) (h9 : ¬ 9 ∣ m) :
    ∃ r ∈ trials, r.applies (m/3) := by
  apply covers (m:=m) (by omega) h5 h9

#print axioms selects
end A056828.Selection
