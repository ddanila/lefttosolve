import FormalConjectures.ErdosProblems.«366»

/-!
Erdős 366. Corollary C of Santiago Pineda Montoya, Hexagon 2612.06748v1.
The analytic estimate and the large finite computation are explicit inputs.
The catalog declarations supply only their types.
-/

namespace CubeFullGap

def AtDistanceOne (a b : ℕ) := a + 1 = b ∨ b + 1 = a

def Listed (a b : ℕ) := (a = 8 ∧ b = 9) ∨ (a = 12167 ∧ b = 12168)

def U (t : ℕ) := ∀ a b : ℕ, 1 < a → a < t → 0 < b → Nat.Full 3 a →
    Nat.Full 2 b → AtDistanceOne a b → Listed a b

def Height := ∀ a b : ℕ, 1 < a → 0 < b → Nat.Full 3 a → Nat.Full 2 b →
    AtDistanceOne a b → max a b < 2 ^ 81

def Classified := ∀ a b : ℕ, 1 < a → 0 < b → Nat.Full 3 a → Nat.Full 2 b →
    AtDistanceOne a b → Listed a b

theorem positive_full {a : ℕ} (h : 0 < a) (k : ℕ) :
    Nat.Full k a ↔ ∀ p : ℕ, p.Prime → p ∣ a → p^k ∣ a := by
  constructor
  · intro hf p hp hd
    exact hf p (Nat.mem_primeFactors.mpr ⟨hp, hd, h.ne'⟩)
  · intro hf p hp
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
    exact hf p pr dv

theorem combine (h : Height) (hf : U (2^81)) : Classified := by
  intro a b ha hb h3 h2 e
  exact hf a b ha (lt_of_le_of_lt (le_max_left a b) (h a b ha hb h3 h2 e)) hb h3 h2 e

theorem trim (hf : U (2^88)) : U (2^81) := by
  intro a b ha bound
  exact hf a b ha (bound.trans (by decide))

theorem below (hf : U (2^81)) (n : ℕ) (hn : 0 < n) (hn' : n + 1 < 2^81)
    (h2 : Nat.Full 2 n) : ¬Nat.Full 3 (n+1) := by
  intro h3
  have r := hf (n+1) n (by omega) hn' hn h3 h2 (.inr rfl)
  unfold Listed at r
  omega

theorem original (h : Classified) : ¬ (type_of% @Erdos366.erdos_366) := by
  rintro ⟨n, hn, h2, h3⟩
  have r := h (n+1) n (by omega) hn h3 h2 (.inr rfl)
  unfold Listed at r
  omega

theorem weaker_implies_original :
    (type_of% @Erdos366.erdos_366.variants.weaker) → (type_of% @Erdos366.erdos_366) := by
  rintro ⟨n, hn, h, h'⟩
  exact ⟨n, hn, Nat.full_of_le_full 2 n (by decide : 2 ≤ 3) h, h'⟩

theorem weaker (h : Classified) : ¬ (type_of% @Erdos366.erdos_366.variants.weaker) :=
  fun hw => original h (weaker_implies_original hw)

theorem both (h : Height) (hf : U (2^81)) :
    ¬ (type_of% @Erdos366.erdos_366) ∧ ¬ (type_of% @Erdos366.erdos_366.variants.weaker) :=
  ⟨original (combine h hf), weaker (combine h hf)⟩

theorem examples :
    Nat.Full 3 8 ∧ Nat.Full 2 9 ∧ ¬Nat.Full 3 9 ∧
    Nat.Full 3 12167 ∧ Nat.Full 2 12168 ∧ ¬Nat.Full 3 12168 ∧ ¬Nat.Full 3 2 := by
  norm_num +contextual [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]

#print axioms positive_full
#print axioms combine
#print axioms trim
#print axioms below
#print axioms original
#print axioms weaker_implies_original
#print axioms weaker
#print axioms both
#print axioms examples

end CubeFullGap
