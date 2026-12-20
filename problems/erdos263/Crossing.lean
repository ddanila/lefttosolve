import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-step obstruction at slopes k + 3/5. See README for the application
to the scaled prefix product. -/
namespace TailCrossing

/-- Separate the exact nonnegative error from the linear expression. -/
theorem expandError (y v t : ℝ) (hv : 0 < v) :
    y^2 / v + t = 2*y - v + ((v-y)^2 / v + t) := by
  field_simp
  ring

/-- At the first crossing the difference of the two integer observations
would be strictly between k and k+1. -/
theorem excludeCrossing (k x₀ x₁ : ℕ) (u v w e r₀ r₁ : ℝ)
    (hu : u ≤ 0) (hv : v ≤ 0) (hw : 0 ≤ w)
    (h₀ : v-u ≤ e) (h₁ : w-v ≤ e)
    (a₀ : 0 ≤ r₀) (a₁ : 0 ≤ r₁)
    (b₀ : 3*e + r₀ < 3/5) (b₁ : 2*e + r₁ < 2/5)
    (obs : (x₁ : ℝ) - x₀ = (k:ℝ) + 3/5 + 3*v - w - 2*u + r₁ - r₀) :
    False := by
  have lower : x₀ + k < x₁ := by
    exact_mod_cast (show (x₀ : ℝ) + k < x₁ by linarith)
  have upper : x₁ < x₀ + k + 1 := by
    exact_mod_cast (show (x₁ : ℝ) < x₀ + k + 1 by linarith)
  omega

/-- Given two starting values below the line, local bounds required only
at a putative crossing keep the whole sequence strictly below it. -/
theorem barrier (X : ℕ → ℕ) (Y R : ℕ → ℝ) (k N : ℕ) (C e : ℝ)
    (slope : C = (k:ℝ) + 3/5)
    (start : Y N < N*C) (nextStart : Y (N+1) < ((N:ℝ)+1)*C)
    (obs : ∀ i ≥ N, (X i : ℝ) = 2*Y i - Y (i+1) + R i)
    (step : ∀ i ≥ N, Y i < i*C → Y (i+1) - Y i ≤ C + e)
    (small : ∀ i ≥ N, Y i < i*C → Y (i+1) < ((i:ℝ)+1)*C →
      ((i:ℝ)+2)*C ≤ Y (i+2) →
      0 ≤ R i ∧ 0 ≤ R (i+1) ∧ 3*e + R i < 3/5 ∧ 2*e + R (i+1) < 2/5) :
    ∀ n ≥ N, Y n < n*C := by
  have pair (j : ℕ) : Y (N+j) < (↑(N+j) : ℝ)*C ∧
      Y (N+j+1) < ((↑(N+j) : ℝ)+1)*C := by
    induction j with
    | zero => simpa using And.intro start nextStart
    | succ j ih =>
      let i := N+j
      have hi : N ≤ i := Nat.le_add_right _ _
      have l : Y i < (i : ℝ)*C := ih.1
      have m : Y (i+1) < ((i:ℝ)+1)*C := ih.2
      have r : Y (i+2) < ((i:ℝ)+2)*C := by
        by_contra! h
        obtain ⟨a,b,c,d⟩ := small i hi l m h
        have s := step i hi l
        have t := step (i+1) (by omega) (by simpa using m)
        have f := obs i hi
        have g := obs (i+1) (by omega)
        rw [show i+1+1 = i+2 from rfl] at g t
        refine excludeCrossing k (X i) (X (i+1)) (Y i - i*C)
          (Y (i+1) - ((i:ℝ)+1)*C) (Y (i+2) - ((i:ℝ)+2)*C)
          e (R i) (R (i+1)) (sub_nonpos.mpr l.le) (sub_nonpos.mpr m.le)
          (sub_nonneg.mpr h) ?_ ?_ a b c d ?_
        all_goals linarith
      change Y (i+1) < (↑(i+1) : ℝ)*C ∧ Y (i+2) < ((↑(i+1) : ℝ)+1)*C
      rw [Nat.cast_add, Nat.cast_one, show (i:ℝ)+1+1 = i+2 by ring]
      exact ⟨m,r⟩
  intro n hn
  simpa [Nat.add_sub_of_le hn] using (pair (n-N)).1

#print axioms expandError
#print axioms excludeCrossing
#print axioms barrier
end TailCrossing

namespace TailCrossing

/-- Each new modulus excludes one more offset. The residue to avoid can
depend on the modulus, since it is determined by the tail sequence. -/
theorem forbidden (X : ℕ → ℕ)
    (fresh : ∀ M : ℕ, 0 < M → ∃ d a N : ℕ, 0 < d ∧ M.Coprime d ∧
      ∀ n ≥ N, ¬ (X n ≡ a [MOD d])) (len : ℕ) :
    ∃ M r N : ℕ, 0 < M ∧ ∀ n ≥ N, ∀ t : ℕ, t ≡ r [MOD M] →
      ∀ i < len, X n ≠ t+i := by
  induction len with
  | zero => exact ⟨1,0,0,by decide,by intros; omega⟩
  | succ len ih =>
    obtain ⟨M,r,N,hM,old⟩ := ih
    obtain ⟨d,a,B,hd,cop,avoid⟩ := fresh M hM
    obtain ⟨s,sr,sd⟩ := Nat.chineseRemainder cop r (a + (d-len%d))
    refine ⟨M*d,s,max N B,Nat.mul_pos hM hd,?_⟩
    intro n hn t ht i hi
    by_cases h : i < len
    · exact old n (by omega) t ((ht.of_dvd (dvd_mul_right M d)).trans sr) i h
    have il : i = len := by omega
    subst i
    intro eq
    apply avoid n (by omega)
    rw [eq]
    have e := ((ht.of_dvd (dvd_mul_left d M)).trans sd).add
      (show len ≡ len%d [MOD d] by simp [Nat.ModEq])
    rw [Nat.add_assoc,Nat.sub_add_cancel (Nat.mod_lt len hd).le] at e
    exact e.trans (by simp [Nat.ModEq])

/-- The line at index n is t + 2B + C. If C is a multiple of the
modulus, the corresponding starts t stay in the same forbidden class. -/
theorem noStep (x t B : ℕ) (C y v R : ℝ)
    (avoid : ∀ i < 2*B+2, x ≠ t+i)
    (below : y < (t:ℝ) + 2*B + C)
    (step : v-y ≤ C+B)
    (obs : (x:ℝ) = 2*y - v + R)
    (lo : 0 ≤ R) (hi : R ≤ 1) :
    v < (t:ℝ) + 2*B + 2*C := by
  by_contra! h
  have a : t ≤ x := by exact_mod_cast (show (t:ℝ) ≤ x by linarith)
  have b : x ≤ t + 2*B + 1 := by
    exact_mod_cast (show (x:ℝ) ≤ t + 2*(B:ℝ) + 1 by linarith)
  exact avoid (x-t) (by omega) (by omega)

#print axioms forbidden
#print axioms noStep
end TailCrossing

namespace TailCrossing

/-- Propagate an affine strict upper bound. Only rising steps need
the observation estimate. -/
private theorem propagate (X : ℕ → ℕ) (Y : ℕ → ℝ) (N A B C : ℕ)
    (pos : 0 < N)
    (avoid : ∀ n ≥ N, ∀ i < 2*B+2, X n ≠ A+(n-1)*C+i)
    (start : Y N < (A:ℝ) + 2*B + (N:ℝ)*C)
    (step : ∀ n ≥ N, Y n < (A:ℝ) + 2*B + (n:ℝ)*C →
      Y (n+1) - Y n ≤ (C:ℝ)+B)
    (obs : ∀ n ≥ N, Y n < Y (n+1) →
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 ∧ (X n : ℝ) = 2*Y n - Y (n+1) + R) :
    ∀ n ≥ N, Y n < (A:ℝ) + 2*B + (n:ℝ)*C := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact start
  | succ n hn ih =>
    rw [Nat.cast_add, Nat.cast_one]
    by_cases h : Y n < Y (n+1)
    · obtain ⟨R,l,u,o⟩ := obs n hn h
      have eq : (↑(A+(n-1)*C) : ℝ) = A + ((n:ℝ)-1)*C := by
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
      have below : Y n < (↑(A+(n-1)*C) : ℝ) + 2*B + C := by rw [eq]; linarith
      have r := noStep _ _ _ _ _ _ _ (avoid n hn) below (step n hn ih) o l u
      rw [eq] at r
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) C]

/-- If the excess of the increment over Y_n/n is bounded above and the
observation error on rising steps is eventually in [0,1], then the
avoided residues imply an eventual constant upper bound on Y. -/
theorem bounded (X : ℕ → ℕ) (Y : ℕ → ℝ) (K N : ℕ)
    (fresh : ∀ M : ℕ, 0 < M → ∃ d a N : ℕ, 0 < d ∧ M.Coprime d ∧
      ∀ n ≥ N, ¬ (X n ≡ a [MOD d]))
    (growth : ∀ n ≥ N, (n:ℝ)*(Y (n+1) - Y n) ≤ Y n + (n:ℝ)*K)
    (obs : ∀ n ≥ N, Y n < Y (n+1) →
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 ∧ (X n : ℝ) = 2*Y n - Y (n+1) + R) :
    ∃ U J : ℕ, ∀ n ≥ J, Y n < U := by
  let B := K+1
  obtain ⟨M,A,L,hM,avoid⟩ := forbidden X fresh (2*B+2)
  let H := N+L+A+2*B+1
  obtain ⟨c,hc⟩ := exists_nat_gt (Y H)
  let C := c*M
  have hp : 0 < H := by unfold H; omega
  have hN : N ≤ H := by unfold H; omega
  have init : Y H < (A:ℝ)+2*B+ (H:ℝ)*C := by
    have le : c ≤ H*C := by
      exact (Nat.le_mul_of_pos_right c hM).trans (Nat.le_mul_of_pos_left C hp)
    have h : (c:ℝ) ≤ H*(C:ℝ) := by exact_mod_cast le
    linarith [Nat.cast_nonneg (α := ℝ) A,Nat.cast_nonneg (α := ℝ) B]
  have upper (n : ℕ) (hn : H ≤ n) (hy : Y n < (A:ℝ)+2*B+ (n:ℝ)*C) :
      Y (n+1) - Y n ≤ (C:ℝ)+B := by
    have le : (A:ℝ)+2*B ≤ n := by
      exact_mod_cast (show A+2*B ≤ n by unfold H at hn; omega)
    have bp : (B:ℝ) = K+1 := by simp [B]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hp.trans_le hn)
    rw [bp]
    linarith [growth n (hN.trans hn)]
  have line := propagate X Y H A B C hp (by
    intro n hn i hi
    apply avoid n (by unfold H at hn; omega) (A+(n-1)*C) _ i hi
    simp [C,← Nat.mul_assoc,Nat.ModEq]) init upper (fun n hn => obs n (hN.trans hn))
  let D := C+B
  obtain ⟨P,r,F,hP,block⟩ := forbidden X fresh (2*D+2)
  let J := H+F
  obtain ⟨b,hb⟩ := exists_nat_gt (Y J)
  let T := r+b*P
  have first : Y J < (T:ℝ)+2*D+ (J:ℝ)*(0:ℕ) := by
    have le : b ≤ T := (Nat.le_mul_of_pos_right b hP).trans (Nat.le_add_left _ _)
    have hh : (b:ℝ) ≤ T := by exact_mod_cast le
    simp only [Nat.cast_zero,mul_zero,add_zero]
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have fixed := propagate X Y J T D 0 (by unfold J; omega) (by
    intro n hn i hi
    simp only [Nat.mul_zero,add_zero]
    apply block n (by unfold J at hn; omega) T _ i hi
    simp [T,Nat.ModEq]) first (by
    intro n hn _
    have h : H ≤ n := by unfold J at hn; omega
    simpa [D] using upper n h (line n h)) (fun n hn => obs n (by unfold J at hn; omega))
  exact ⟨T+2*D,J,fun n hn => by simpa using fixed n hn⟩

#print axioms bounded
end TailCrossing

namespace TailCrossing

private theorem logStep (x : ℝ) (hx : 0 < x) :
    (x+1)*Real.log x + 1 ≤ (x+1)*Real.log (x+1) := by
  have hp : 0 < x+1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at h
  have t := (le_div_iff₀ hp).mp (show Real.log x - Real.log (x+1) + 1 ≤ x/(x+1) by linarith)
  linarith

/-- The upper rate gives at most n log n growth. -/
theorem logBound (Y : ℕ → ℝ) (N : ℕ) (hn : 2 ≤ N)
    (rate : ∀ n ≥ N, Y (n+1) ≤ Y n *
      (1 + 1/(n:ℝ) + 1/((n:ℝ)*Real.log n))) :
    ∃ K : ℕ, ∀ n ≥ N, Y n ≤ K * ((n:ℝ)*Real.log n) := by
  have pos (i : ℕ) (hi : N ≤ i) : 0 < (i:ℝ) ∧ 0 < Real.log i := by
    have h : (1:ℝ) < i := by exact_mod_cast (show 1 < i by omega)
    exact ⟨by linarith,Real.log_pos h⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (Y N / ((N:ℝ)*Real.log N))
  have base := (div_lt_iff₀ (mul_pos (pos N le_rfl).1 (pos N le_rfl).2)).mp hK
  have bound (n : ℕ) (h : N ≤ n) : Y n ≤ K * ((n:ℝ)*Real.log n) := by
    induction n, h using Nat.le_induction with
    | base => exact base.le
    | succ i hi ih =>
      obtain ⟨p,q⟩ := pos i hi
      apply (rate i hi).trans
      apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
      rw [Nat.cast_add,Nat.cast_one]
      calc
        _ = (K:ℝ)*(((i:ℝ)+1)*Real.log i + 1) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (logStep _ p) (by positivity)
  exact ⟨K,bound⟩

/-- The coefficient-one logarithmic endpoint, conditional on the
arithmetic and observation hypotheses supplied by the series. -/
theorem endpoint (X : ℕ → ℕ) (Y : ℕ → ℝ) (N : ℕ) (hn : 2 ≤ N)
    (fresh : ∀ M : ℕ, 0 < M → ∃ d a N : ℕ, 0 < d ∧ M.Coprime d ∧
      ∀ n ≥ N, ¬ (X n ≡ a [MOD d]))
    (rate : ∀ n ≥ N, Y (n+1) ≤ Y n *
      (1 + 1/(n:ℝ) + 1/((n:ℝ)*Real.log n)))
    (obs : ∀ n ≥ N, Y n < Y (n+1) →
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 ∧ (X n : ℝ) = 2*Y n - Y (n+1) + R) :
    ∃ U J : ℕ, ∀ n ≥ J, Y n < U := by
  have pos (i : ℕ) (hi : N ≤ i) : 0 < (i:ℝ) ∧ 0 < Real.log i := by
    have h : (1:ℝ) < i := by exact_mod_cast (show 1 < i by omega)
    exact ⟨by linarith,Real.log_pos h⟩
  obtain ⟨K,bound⟩ := logBound Y N hn rate
  apply bounded X Y K N fresh _ obs
  intro i hi
  obtain ⟨p,q⟩ := pos i hi
  have h := mul_le_mul_of_nonneg_left (rate i hi) p.le
  have a : Y i / Real.log i ≤ (i:ℝ)*K := by
    apply (div_le_iff₀ q).mpr
    linarith [bound i hi]
  have e : (i:ℝ)*(Y i * (1 + 1/(i:ℝ) + 1/((i:ℝ)*Real.log i))) =
      i * Y i + Y i + Y i / Real.log i := by field_simp
  linarith

#print axioms endpoint
end TailCrossing
