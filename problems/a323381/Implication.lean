import OMAStatements.S_oeis_a323381
import Mathlib

/-!
Comparison to Rouse, Theorem 7, first form, and Pham, Theorem 1.3(a).
The certificate is for every odd input below the analytic cutoff.
The infinite implication retains a hypothesis.
-/

namespace RouseCheck
open OMA.S_oeis_a323381

def tri (w : ℕ) := w*(w+1)/2

def overlay (M : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => overlay M f n ||| (M <<< f n)

def layer (f g : ℕ → ℕ) (a b : ℕ) :=
  overlay (overlay 1 f a) g b

def I : ℕ := layer tri (fun v => 19*tri v+2) 1024 236
def II : ℕ := layer (fun w => 2*w*(w+1)) (fun v => 38*v^2) 513 119
def III : ℕ := layer (fun w => 2*w^2) (fun v => 38*v*(v+1)+9) 513 119
def cover := overlay (I ||| II ||| III) (fun y => y^2) 72
def goal := (1 <<< 524288) - 1

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem full : cover &&& goal = goal := by decide +kernel

theorem hit {M n k : ℕ} {f : ℕ → ℕ} (h : (overlay M f n).testBit k) :
    ∃ i j : ℕ, M.testBit i ∧ k = i + f j := by
  induction n with
  | zero => simp [overlay] at h
  | succ n ih =>
    rw [overlay, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨_, n, h.2, (Nat.sub_add_cancel h.1).symm⟩

theorem hitLayer {f g : ℕ → ℕ} {a b k : ℕ} (h : (layer f g a b).testBit k) :
    ∃ w v : ℕ, k = f w + g v := by
  obtain ⟨i,v,u,rfl⟩ := hit h
  obtain ⟨j,w,hj,rfl⟩ := hit u
  have h0 : j = 0 := by
    change ((2:ℕ)^0).testBit j = true at hj
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
    exact hj.symm
  exact ⟨w,v,by rw [h0,zero_add]⟩

theorem twice (w : ℕ) : 2*(tri w:ℤ) = w*((w:ℤ)+1) := by
  have e : 2 ∣ w*(w+1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self w)
  unfold tri
  exact_mod_cast Nat.mul_div_cancel' e

theorem fromBit (k : ℕ) (h : cover.testBit k) : ∃ x y z : ℤ, Q x y z = (↑(2*k+1:ℕ):ℤ) := by
  obtain ⟨j,y,m,rfl⟩ := hit h
  simp only [Nat.testBit_or, Bool.or_eq_true] at m
  rcases m with (m|m)|m
  · obtain ⟨w,v,rfl⟩ := hitLayer m
    refine ⟨(w:ℤ)-v,y,2*v+1,?_⟩
    unfold Q
    push_cast
    linear_combination -twice w - 19*twice v
  · obtain ⟨w,v,rfl⟩ := hitLayer m
    refine ⟨2*(w:ℤ)+1-2*v,y,4*v,?_⟩
    unfold Q
    push_cast
    ring
  · obtain ⟨w,v,rfl⟩ := hitLayer m
    refine ⟨2*(w:ℤ)-(2*v+1),y,4*v+2,?_⟩
    unfold Q
    push_cast
    ring

set_option exponentiation.threshold 524288 in
theorem finitePart (n : ℕ) (hn : Odd n) (hu : n ≤ 1048576) :
    ∃ x y z : ℤ, Q x y z = n := by
  obtain ⟨k,rfl⟩ := hn
  apply fromBit
  have z : goal.testBit k = true := by
    rw [goal, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have h := congrArg (fun r : ℕ => r.testBit k) full
  simpa only [Nat.testBit_and,z,Bool.and_true] using h

/-- Only the first-form, odd squarefree, large-input assertion of Rouse's
Theorem 7 remains as input. -/
def Tail := ∀ n : ℕ, 1048576 < n → Odd n → Squarefree n → ∃ x y z : ℤ, Q x y z = n

theorem scale {a : ℕ} (r : ∃ x y z : ℤ, Q x y z = a) (b : ℕ) :
    ∃ x y z : ℤ, Q x y z = ((b^2*a:ℕ):ℤ) := by
  obtain ⟨x,y,z,eq⟩ := r
  refine ⟨b*x,b*y,b*z,?_⟩
  push_cast
  rw [← eq]
  unfold Q
  ring

theorem sufficient (H : Tail) : type_of% @OMA.S_oeis_a323381.main := by
  intro n hn
  obtain ⟨a,b,rfl,ha⟩ := Nat.sq_mul_squarefree n
  have hodd := (Nat.odd_mul.mp hn).2
  apply scale
  rcases le_or_gt a 1048576 with h|h
  · exact finitePart a hodd h
  · exact H a h hodd ha

theorem necessary (h : type_of% @OMA.S_oeis_a323381.main) : Tail :=
  fun n _ hn _ => h n hn

/-- The displayed decimal bounds on p. 44 of Rouse, with slack on both
constants and the exponent. The variable R stands for the nonnegative
quotient involving the twisted central value and a Dirichlet L-value. -/
def Estimates : Prop :=
  ∀ n : ℕ, 1048576 < n → Odd n → Squarefree n → (¬ ∃ x y z : ℤ, Q x y z = n) →
    ∃ R : ℝ, 257/100 * (n:ℝ)^(1/4:ℝ) ≤ R ∧ R ≤ 14 * (n:ℝ)^(1/8:ℝ)

theorem separation {u : ℝ} (hu : 1048576 < u) :
    14 * u^(1/8:ℝ) < 257/100 * u^(1/4:ℝ) := by
  have pos : 0 < u := by linarith
  let v := u^(1/8:ℝ)
  have he : v^8 = u := by
    unfold v
    rw [← Real.rpow_mul_natCast pos.le]
    norm_num
  have low : 11/2 < v := by
    by_contra! h
    have := pow_le_pow_left₀ (show 0 ≤ v by unfold v; positivity) h 8
    rw [he] at this
    norm_num at this
    linarith
  have hv : u^(1/4:ℝ) = v^2 := by
    unfold v
    rw [← Real.rpow_mul_natCast pos.le]
    norm_num
  rw [hv]
  change 14 * v < 257/100 * v^2
  nlinarith [mul_pos (by linarith : 0 < v) (sub_pos.mpr low)]

theorem estimateTail (h : Estimates) : Tail := by
  intro n hn ho hs
  by_contra hq
  obtain ⟨R,l,u⟩ := h n hn ho hs hq
  exact (separation (show (1048576:ℝ) < n by exact_mod_cast hn)).not_ge (l.trans u)

theorem estimateSufficient (h : Estimates) : type_of% @OMA.S_oeis_a323381.main :=
  sufficient (estimateTail h)

/-- The printed positive odd integer domain includes nonsquarefree inputs. -/
def PhamQ1 : Prop :=
  ∀ t : ℤ, 0 < t → Odd t → ∃ x y z : ℤ, x^2 + 2*y^2 + 5*z^2 + x*z = t

theorem same : PhamQ1 ↔ type_of% @OMA.S_oeis_a323381.main := by
  constructor
  · intro h n hn
    obtain ⟨k,hk⟩ := hn
    exact h n (by omega) ⟨k,by omega⟩
  · intro h t ht ho
    have e : (t.toNat:ℤ) = t := by omega
    obtain ⟨k,hk⟩ := ho
    have h' : Odd t.toNat := ⟨k.toNat,by omega⟩
    simpa only [e,Q] using h t.toNat h'

theorem crossover : Q 445 0 253 = 630655 ∧ Q 445 1 253 = 630657 := by
  decide

theorem twiceSquare (x y z : ℤ) :
    4*Q x y z = (2*x+z)^2+8*y^2+19*z^2 := by
  unfold Q
  ring

theorem diagonal (n : ℤ) : (∃ x y z : ℤ, Q x y z = n) ↔
    ∃ t y z : ℤ, t^2+8*y^2+19*z^2 = 4*n := by
  constructor
  · rintro ⟨x,y,z,rfl⟩
    exact ⟨2*x+z,y,z,(twiceSquare x y z).symm⟩
  · rintro ⟨t,y,z,h⟩
    have e : (t-z) % 2 = 0 := by
      have f : ∀ a : ℤ, a^2 % 2 = a % 2 := by
        intro a
        rw [sq,Int.mul_emod]
        have := Int.emod_nonneg a (by decide : (2:ℤ) ≠ 0)
        have := Int.emod_lt_of_pos a (by decide : (0:ℤ)<2)
        interval_cases a % 2 <;> decide
      have := f t
      have := f z
      omega
    refine ⟨(t-z)/2,y,z,?_⟩
    have q := twiceSquare ((t-z)/2) y z
    rw [show 2*((t-z)/2)+z=t by omega,h] at q
    omega

#print axioms crossover
#print axioms estimateSufficient
#print axioms same
#print axioms diagonal
#print axioms full
#print axioms finitePart
#print axioms sufficient
#print axioms necessary
end RouseCheck
