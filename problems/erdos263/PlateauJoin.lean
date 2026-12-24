import Plateau

/-! A mod-three obstruction spanning arbitrarily long middle intervals.
All finite state checks use kernel reduction. -/
namespace PlateauJoin263
open Plateau263 Seed263

abbrev R := ZMod 3

def incoming (a : R) : ℕ → R → R → R → Prop
  | 0, _, _, _ => True
  | k+1, x, d, b => ∃ c : R, (c+b)*x = c^2*(x-d+a)+(x+d) ∧
      incoming a k (x-d+a) (d-a) c

instance inst (a : R) (k : ℕ) (x d b : R) : Decidable (incoming a k x d b) := by
  induction k generalizing x d b with
  | zero => rw [incoming]; infer_instance
  | succ k ih =>
    rw [incoming]
    letI : ∀ u v w, Decidable (incoming a k u v w) := ih
    infer_instance

set_option maxHeartbeats 1500000 in
lemma lock : ∀ a x d b : R, a ≠ 0 → incoming a 4 x d b →
    b*x = x+d ∧ (d = 0 → x = a) := by decide

lemma line : ∀ x d b c t : R, b*x = x+d → c*(x+d) = x+d+d →
    t*(x+d+d) = x+d+d+d → d = 0 := by decide

lemma corner : ∀ a x t : R, a ≠ 0 → x ≠ 0 → t*(x+a) = x+3*a → x = a := by decide

variable {b X : ℕ → ℕ} {n i : ℕ} (p : path b X n)
include p

theorem enter (lo : n ≤ i) (a : R) (k : ℕ) (flat : ∀ j < k, (E X (i+j):R) = a) :
    incoming a k (X (i+k)) (D X (i+k)) (b (i+k)) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [incoming,← Nat.add_assoc]
    have f := flat k (by omega)
    unfold E at f
    push_cast at f
    have d : (D X (i+k+1):R)-a = D X (i+k) := by rw [← f]; ring
    have u (j : ℕ) : (X j:R)+D X j = X (j+1) := by unfold D; push_cast; ring
    have v : (X (i+k+1):R)-D X (i+k+1)+a = X (i+k) := by
      linear_combination -u (i+k) - d
    refine ⟨b (i+k),?_,?_⟩
    · rw [v,u]
      exact_mod_cast congrArg (Nat.cast : ℕ → R)
        (((p (i+k+1)).1.2 (i+k) (by omega) (by omega)).2.2.2.2.2)
    · rw [v,d]
      exact ih fun j l => flat j (by omega)

theorem persist (lo : n ≤ i) (a : R) (nz : a ≠ 0)
    (flat : ∀ j < 4, (E X (i+j):R) = a) :
    ∀ j ≥ i+4, (b j:R)*X j = X (j+1) := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base =>
    have w := (lock a _ _ _ nz (enter p lo a 4 flat)).1
    unfold D at w
    push_cast at w
    simpa using w
  | succ j hj ih =>
    have t := congrArg (Nat.cast : ℕ → R)
      (((p (j+1)).1.2 j (by omega) (by omega)).2.2.2.2.2)
    push_cast at t
    linear_combination t + (b j:R)*ih

omit p in
lemma advance (X : ℕ → ℕ) (j : ℕ) :
    (X (j+1):R) = X j+D X j ∧ (D X (j+1):R) = D X j+E X j := by
  unfold E D
  push_cast
  constructor <;> ring

theorem bridge (lo : n ≤ i) (a c : R) (na : a ≠ 0) (nc : c ≠ 0)
    (left : ∀ j < 4, (E X (i+j):R) = a)
    (L : ℕ) (len : 2 ≤ L) (mid : ∀ j < L, (E X (i+4+j):R) = 0)
    (right : ∀ j < 2, (E X (i+4+L+j):R) = c) : a = c := by
  let m := i+4
  have r := persist p lo a na left
  have z (j : ℕ) (l : j ≤ L) :
      (D X (m+j):R) = D X m ∧ (X (m+j):R) = X m+(j:R)*D X m := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,(advance X (m+j)).1,(advance X (m+j)).2,
        show (E X (m+j):R) = 0 from mid j (by omega),(ih (by omega)).1,(ih (by omega)).2]
      push_cast
      constructor <;> ring
  have d : (D X m:R) = 0 := by
    have h (j : ℕ) (l : j ≤ L) :
        (b (m+j):R)*((X m:R)+j*D X m) = (X m:R)+j*D X m+D X m := by
      have q := r (m+j) (by unfold m; omega)
      rw [(advance X (m+j)).1,(z j l).1,(z j l).2] at q
      exact q
    apply line _ _ (b (m+0)) (b (m+1)) (b (m+2))
    · simpa using h 0 (by omega)
    · simpa using h 1 (by omega)
    · convert h 2 len using 1 <;> push_cast <;> ring
  have x : (X m:R) = a := (lock a _ _ _ na (enter p lo a 4 left)).2 d
  let t := m+L
  have tx : (X t:R) = a := by rw [show (X t:R) = _ from (z L le_rfl).2,x,d]; ring
  have td : (D X t:R) = 0 := (z L le_rfl).1.trans d
  have h := r (t+2) (by unfold t m; omega)
  rw [(advance X (t+2)).1,(advance X (t+1)).1,(advance X (t+1)).2,
    (advance X t).1,(advance X t).2,tx,td,show (E X t:R) = c from right 0 (by decide),
    show (E X (t+1):R) = c from right 1 (by decide)] at h
  apply corner c a (b (t+2)) nc na
  convert h using 1 <;> ring

#print axioms lock
#print axioms line
#print axioms corner
#print axioms enter
#print axioms persist
#print axioms advance
#print axioms bridge
end PlateauJoin263
