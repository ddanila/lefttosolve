import Mathlib

namespace DigitRows

abbrev Rows := ℕ → ℕ → ℕ → Prop

/-- At time i the request s i emits l i. Integer time allows any cyclic
word to be read across its period boundary. -/
def Covers (R : Rows) (s l : ℤ → ℕ) : Prop :=
  ∀ i, R (s i) (l i) (s (i+1))

def forced (R : Rows) (a d : ℕ) : Prop :=
  ∀ b, R a d b → b = a

def first (a : ℕ) : ℕ := if a ≤ 9 then a else 1

/-- Consecutive rows must agree on their shared request. A forced
repetition in the previous phase of b also fixes its predecessor. -/
def link (R : Rows) (a d b e : ℕ) : Prop :=
  R a d b ∧ R b e (first b + d) ∧ (a = b → e = (d+1)%10) ∧
    (forced R b ((e+9)%10) → a = b)

def trim (R : Rows) : Rows := fun a d b =>
  (∃ t q, first a + q = b ∧ link R t q a d) ∧ ∃ e, link R a d b e

theorem trim_covers {R : Rows} {s l : ℤ → ℕ}
    (cov : Covers R s l)
    (step : ∀ i, s (i+2) = first (s (i+1)) + l i)
    (advance : ∀ i, s i = s (i+1) → l (i+1) = (l i+1)%10)
    (prior : ∀ i, ∃ j < i, s j = s i ∧ l j = (l i+9)%10 ∧
       ∀ k, j < k → k < i → s k ≠ s i) : Covers (trim R) s l := by
  have adjacent (i : ℤ) : link R (s i) (l i) (s (i+1)) (l (i+1)) := by
    refine ⟨cov i, ?_, advance i, ?_⟩
    · rw [← step i]
      simpa only [show i+1+1=i+2 by omega] using cov (i+1)
    · intro forcedPrev
      obtain ⟨j,hj,same,phase,alone⟩ := prior (i+1)
      have next := cov j
      rw [same,phase] at next
      have eq := forcedPrev _ next
      have ji : j = i := by
        by_contra ne
        exact alone (j+1) (by omega) (by omega) eq
      exact ji ▸ same
  intro i
  refine ⟨⟨s (i-1),l (i-1),?_,?_⟩,l (i+1),adjacent i⟩
  · simpa [show i-1+2=i+1 by omega] using (step (i-1)).symm
  · simpa using adjacent (i-1)

theorem cyclic_trim {R : Rows} {s l : ℤ → ℕ} {p : ℤ} (pos : 0 < p)
    (period : ∀ i, s (i-p) = s i) (digits : ∀ i, l i < 10)
    (step : ∀ i, s (i+2) = first (s (i+1)) + l i)
    (rotor : ∀ i j, i < j → s i = s j →
      (∀ k, i < k → k < j → s k ≠ s j) → l j = (l i+1)%10)
    (cov : Covers R s l) (n : ℕ) : Covers (trim^[n] R) s l := by
  induction n with
  | zero => exact cov
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply trim_covers ih step (fun i same => rotor i (i+1) (by omega) same
      (fun k lo hi => by omega))
    intro i
    have ex : ∃ t : ℕ, 0 < t ∧ s (i-t) = s i :=
      ⟨p.toNat,by omega,by rw [Int.toNat_of_nonneg pos.le]; exact period i⟩
    obtain ⟨lt,eq⟩ := Nat.find_spec ex
    have empty : ∀ k, i - (Nat.find ex : ℤ) < k → k < i → s k ≠ s i := by
      intro k lo hi same
      have := Nat.find_min ex (show (i-k).toNat < Nat.find ex by omega)
      exact this ⟨by omega,by rwa [show i-((i-k).toNat : ℤ) = k by omega]⟩
    refine ⟨i-Nat.find ex, by omega, eq, ?_, empty⟩
    have := rotor _ _ (by omega) eq empty
    have := digits (i-Nat.find ex)
    omega

#print axioms cyclic_trim
end DigitRows
