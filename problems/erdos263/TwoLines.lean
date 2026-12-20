import Crossing
import Scale

/-! A single change of intercept handles any stabilization delay.
See README for the application with a growing number of moduli. -/
namespace TailCrossing

/-- Uniform propagation below two parallel lines. The first possible
collision traps X in a residue that misses every later second interval. -/
theorem twoLines (X : ℕ → ℕ) (Y : ℕ → ℝ) (N B C M r : ℕ)
    (pos : 0 < N) (hr : r < M) (mc : M ∣ C)
    (block : ∀ t : ℕ, t ≡ r [MOD M] → ∀ i < 2*B+2,
      ∃ d > 2*B+2, d ∣ M ∧ d ∣ t+i)
    (keep : ∀ n ≥ N, ∀ d, d ∣ M → d ∣ X n → d ∣ X (n+1))
    (start : Y N < (N:ℝ)*C)
    (step : ∀ n ≥ N, Y n < (M:ℝ)+1+2*B+(n:ℝ)*C →
      Y (n+1) - Y n ≤ (C:ℝ)+B)
    (obs : ∀ n ≥ N, Y n < Y (n+1) →
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 ∧ (X n : ℝ) = 2*Y n - Y (n+1) + R) :
    ∀ n ≥ N, Y n < (M:ℝ)+1+2*B+(n:ℝ)*C := by
  let below (a n : ℕ) := Y n < (a:ℝ)+2*B+(n:ℝ)*C
  have liftLine (n : ℕ) (h : below r n) : below (M+1) n := by
    have le : (r:ℝ) < M := by exact_mod_cast hr
    unfold below at *
    push_cast
    linarith
  have advance (a n : ℕ) (hn : N ≤ n) (h : below a n) (h' : below (M+1) n)
      (avoid : ∀ i < 2*B+2, X n ≠ a+(n-1)*C+i) : below a (n+1) := by
    unfold below at *
    push_cast at h' ⊢
    by_cases up : Y n < Y (n+1)
    · obtain ⟨R,l,u,o⟩ := obs n hn up
      have eq : (↑(a+(n-1)*C) : ℝ) = a + ((n:ℝ)-1)*C := by
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
      have low : Y n < (↑(a+(n-1)*C) : ℝ) + 2*B + C := by rw [eq]; linarith
      have z := noStep _ _ _ _ _ _ _ avoid low (step n hn h') o l u
      rw [eq] at z
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) C]
  have jump (n d : ℕ) (hn : N ≤ n) (h : below (M+1) n)
      (big : 2*B+2 < d) (dm : d ∣ M) (dx : d ∣ X n) :
      below (M+1) (n+1) ∧ ∃ f > 2*B+2, f ∣ M ∧ f ∣ X (n+1) := by
    refine ⟨advance _ n hn h h ?_,d,big,dm,keep n hn d dm dx⟩
    intro i hi eq
    rw [eq,show M+1+(n-1)*C+i = (M+(n-1)*C)+(1+i) by omega] at dx
    have dv : d ∣ M+(n-1)*C := dvd_add dm (dvd_mul_of_dvd_right (dm.trans mc) _)
    have := Nat.le_of_dvd (show 0 < 1+i by omega) ((Nat.dvd_add_right dv).mp dx)
    omega
  have invariant (n : ℕ) (hn : N ≤ n) : below r n ∨
      (below (M+1) n ∧ ∃ d > 2*B+2, d ∣ M ∧ d ∣ X n) := by
    induction n, hn using Nat.le_induction with
    | base =>
      left
      unfold below
      linarith [Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) B]
    | succ n hn ih =>
      rcases ih with h | ⟨h,d,big,dm,dx⟩
      · by_cases avoid : ∀ i < 2*B+2, X n ≠ r+(n-1)*C+i
        · exact Or.inl (advance _ _ hn h (liftLine n h) avoid)
        push Not at avoid
        obtain ⟨i,hi,eq⟩ := avoid
        have me : r+(n-1)*C ≡ r [MOD M] := by
          simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right mc (n-1))).add_left r
        obtain ⟨d,big,dm,dx⟩ := block _ me i hi
        exact Or.inr (jump _ d hn (liftLine n h) big dm (eq.symm ▸ dx))
      · exact Or.inr (jump _ d hn h big dm dx)
  intro n hn
  have h : below (M+1) n := (invariant n hn).elim (liftLine n) And.left
  simpa [below] using h

/-- Produce the two-line bound directly from a finite prefix. -/
theorem prefixBound (X L b : ℕ → ℕ) (Y : ℕ → ℝ) (N B C m : ℕ) (S : Finset ℕ)
    (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (inc : ∀ i, b i ∣ L (i+1)) (lp : 0 < L m)
    (early : ∀ i ∈ S, i < m)
    (good : ∀ i ∈ S, 2*B+2 < b i ∧ (L i).Coprime (b i))
    (many : 2*B+2 ≤ S.card) (pos : 0 < N) (mc : L m ∣ C)
    (keep : ∀ n ≥ N, ∀ d, d ∣ L m → d ∣ X n → d ∣ X (n+1))
    (start : Y N < (N:ℝ)*C)
    (step : ∀ n ≥ N, Y n < (L m:ℝ)+1+2*B+(n:ℝ)*C →
      Y (n+1) - Y n ≤ (C:ℝ)+B)
    (obs : ∀ n ≥ N, Y n < Y (n+1) →
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 ∧ (X n : ℝ) = 2*Y n - Y (n+1) + R) :
    ∀ n ≥ N, Y n < (L m:ℝ)+1+2*B+(n:ℝ)*C := by
  obtain ⟨a,block⟩ := TailScale.run L b _ chain inc m S early good
  refine twoLines X Y N B C (L m) (a % L m) pos (Nat.mod_lt _ lp) mc ?_ keep start step obs
  intro t ht i hi
  exact block t (ht.trans (by simp [Nat.ModEq])) i (hi.trans_le many)

#print axioms prefixBound
end TailCrossing
