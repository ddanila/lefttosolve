import PeriodShadow
import Radical
import HalfHistory

/-! Finite shadowing of a varying phase, with no periodicity assumption. -/
namespace MovingPhase263
open ReducedSeries263 Radical263 Frontier263
variable {b X : ℕ → ℕ} {S : ℕ → ℝ} {i n k : ℕ}

noncomputable def q (b X : ℕ → ℕ) (S : ℕ → ℝ) (i : ℕ) :=
  center b X i / S i

structure Phase (X : ℕ → ℕ) (S : ℕ → ℝ) (i : ℕ) : Prop where
  lower : 7*A i*X i ≤ 4*S i
  upper : 4*S i ≤ 9*A i*X i
  step : S i ^ 2 = 2*X i*S (i+1)

lemma big (l : 3 ≤ i) : 256 ≤ A i := by
  unfold A
  exact_mod_cast (show 256 ≤ (2:ℕ)^2^i from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show (2:ℕ)^3 ≤ 2^i from Nat.pow_le_pow_right (by decide) l))

lemma localData (w : window b X n k) (l : 3 ≤ i) (ni : n ≤ i) (ik : i < n+k) :
    Data b X i := by
  have a := w.1.2 i ni ik
  refine ⟨by exact_mod_cast a.1,by linarith [big l],w.1.1 i ni ik.le,?_,?_⟩
  · exact_mod_cast (w.2.2.2 i ni ik.le).2
  exact_mod_cast a.2.2.2.2.2

lemma rangeQ (a : Data b X i) (p : Phase X S i) :
    0 < S i ∧ 7/10 ≤ q b X S i ∧ q b X S i ≤ 2 := by
  have x := a.xp
  have u := ap i
  have sp : 0 < S i := by linarith [p.lower, mul_pos x u]
  refine ⟨sp,(le_div_iff₀ sp).mpr ?_,(div_le_iff₀ sp).mpr ?_⟩
  · unfold center
    linarith [a.slow.2,p.upper,mul_le_mul_of_nonneg_right a.big x.le,
      mul_le_mul_of_nonneg_right a.band.1 x.le]
  linarith [(bounds a).2,p.lower,mul_pos x u]

lemma correction (a : Data b X i) (r : Data b X (i+1))
    (p : Phase X S i) (f : Phase X S (i+1)) :
    1/(32*A i^2) ≤ q b X S (i+1) - q b X S i ^ 2 ∧
    q b X S (i+1) - q b X S i ^ 2 ≤ 1/A i^2 := by
  have x := a.xp
  have u := ap i
  have t := (rangeQ a p).1
  have v := (rangeQ r f).1
  have g := gap a r
  have h : (q b X S (i+1) - q b X S i ^ 2)*S i^2 =
      2*(X i:ℝ)*X (i+2)-(X (i+1):ℝ)^2 := by
    unfold q
    rw [sub_mul, div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 t.ne'),p.step,
      ← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ v.ne']
    linarith [identity a]
  have u1 : S i^2 ≤ 6*A i^2*(X i:ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 4*S i) p.upper 2,
      mul_pos (sq_pos_of_pos u) (sq_pos_of_pos x)]
  have l1 : 3*A i^2*(X i:ℝ)^2 ≤ S i^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 7*A i*X i) p.lower 2,
      mul_pos (sq_pos_of_pos u) (sq_pos_of_pos x)]
  rw [(eq_div_iff (pow_ne_zero 2 t.ne')).mpr h]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [g.1,mul_le_mul_of_nonneg_left g.1 (sq_nonneg (A i))]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right g.2 (sq_nonneg (A i)),
      mul_nonneg (sq_nonneg (A i)) (sq_nonneg (X (i+1):ℝ))]

lemma long (i : ℕ) : 1 < (3/2:ℝ)^(4*2^i)*(8*(1/A i^2)) := by
  have a := ap i
  rw [← mul_assoc,← div_eq_mul_one_div,lt_div_iff₀ (by positivity)]
  have l : A i ^ 2 ≤ (3/2:ℝ)^(4*2^i) := by
    unfold A
    push_cast
    rw [← pow_mul, mul_comm (2^i) 2,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  linarith [sq_pos_of_pos a]

def fits (X : ℕ → ℕ) (S : ℕ → ℝ) (n k : ℕ) :=
  ∀ j, n ≤ j → j < n+k → Phase X S j

theorem close (w : window b X n k) (p : fits X S n k)
    (l : 3 ≤ i) (ni : n ≤ i) (room : i+4*2^i < n+k) :
    |q b X S i-1| < 8*(1/A i^2) := by
  apply PeriodShadow263.shadow (fun j => q b X S (i+j)) (4*2^i) _ _ _ (long i)
  · intro j hj
    exact (rangeQ (localData w (i := i+j) (by omega) (by omega) (by omega))
      (p _ (by omega) (by omega))).2.1
  · intro j hj
    have e := correction (localData w (i := i+j) (by omega) (by omega) (by omega))
      (localData w (by omega) (by omega) (by omega))
      (p _ (by omega) (by omega)) (p _ (by omega) (by omega))
    have h : A i ≤ A (i+j) := by
      unfold A
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_add_right i j))
    have t := ap (i+j)
    rw [← Nat.add_assoc,abs_of_nonneg ((by positivity : 0 ≤ 1/(32*A (i+j)^2)).trans e.1)]
    exact e.2.trans (one_div_le_one_div_of_le (sq_pos_of_pos (ap _))
      (pow_le_pow_left₀ (ap _).le h 2))
  · have a := (rangeQ (localData w (i := i+4*2^i) (by omega) (by omega) room)
      (p _ (by omega) room)).2
    exact abs_le.mpr ⟨by linarith [a.1],by linarith [a.2]⟩

theorem separate (w : window b X n k) (p : fits X S n k)
    (l : 3 ≤ i) (ni : n ≤ i) (room : i+1+4*2^(i+1) < n+k) :
    q b X S i < 1 ∧ q b X S i < q b X S (i+1) := by
  have e := (correction (localData w l ni (by omega))
    (localData w (by omega) (by omega) (by omega))
    (p _ ni (by omega)) (p _ (by omega) (by omega))).1
  have u := ap i
  have small : 3*(8*(1/A (i+1)^2)) < 1/(32*A i^2) := by
    rw [square]
    field_simp
    nlinarith [big l]
  obtain ⟨a,c⟩ := abs_lt.mp (close w p (i := i+1) (by omega) (by omega) room)
  constructor <;> nlinarith [sq_nonneg (q b X S i-1)]

theorem integral (w : window b X n k) (p : fits X S n k)
    (l : 3 ≤ i) (ni : n ≤ i) (room : i+1+4*2^(i+1) < n+k)
    (small : 8*S i ≤ A i^2) (z : ℤ) (eq : S i = z) : False := by
  have sp := (rangeQ (localData w l ni (by omega)) (p _ ni (by omega))).1
  have lt := (div_lt_iff₀ sp).mp (separate w p l ni room).1
  have h := (abs_lt.mp (close w p l ni (by rw [pow_succ] at room; omega))).1
  unfold q at h
  have t := (lt_div_iff₀ sp).mp (show 1-8*(1/A i^2) < center b X i / S i by linarith)
  have bd : 8*(1/A i^2)*S i ≤ 1 := by
    have := ap i
    field_simp
    exact small
  have a : (z:ℝ)-1 < center b X i := by linarith
  have c : center b X i < (z:ℝ) := by linarith
  unfold center at a c
  have f : z-1 < 2*(b i:ℤ)*X i-X (i+1) := by exact_mod_cast a
  have g : 2*(b i:ℤ)*X i-X (i+1) < z := by exact_mod_cast c
  omega

#print axioms correction

theorem injective (w : window b X n k) (p : fits X S n k)
    {j : ℕ} (l : 3 ≤ i) (ni : n ≤ i) (ij : i < j)
    (room : j+4*2^j < n+k) : q b X S i < q b X S j := by
  induction j,ij using Nat.le_induction with
  | base => exact (separate w p l ni room).2
  | succ j ij ih =>
    have prev := ih (by rw [pow_succ] at room; omega)
    exact prev.trans (separate w p (by omega) (by omega) room).2

theorem excluded (w : window b X n k) (p : fits X S n k)
    (l : 4 ≤ i) (ni : n ≤ i) (room : i+1+4*2^(i+1) < n+k)
    (z : ℤ) (eq : S i = z) : False := by
  have cap (j : ℕ) (nj : n ≤ j) (ji : j ≤ i) : X j ≤ 2^j := by
    induction j,nj using Nat.le_induction with
    | base => exact w.2.1
    | succ j nj ih =>
      have t := (w.2.2.2 j nj (by omega)).2.2
      have := ih (by omega)
      rw [pow_succ]
      omega
  have huge : 32*2^i ≤ (2:ℕ)^2^i := by
    rw [show 32 = (2:ℕ)^5 by decide, ← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    clear * - l
    induction i,l using Nat.le_induction with
    | base => decide
    | succ i li ih => rw [pow_succ]; omega
  have h : 32*(X i:ℝ) ≤ A i := by
    unfold A
    exact_mod_cast (Nat.mul_le_mul_left 32 (cap i ni le_rfl)).trans huge
  apply integral w p (by omega) ni room _ z eq
  linarith [(p i ni (by omega)).upper,mul_le_mul_of_nonneg_left h (ap i).le,
    mul_nonneg (ap i).le (Nat.cast_nonneg (X i))]

theorem history {m d L : ℕ} (h : HalfHistory263.live m d L k)
    (l : 4 ≤ m) (room : 1+4*2^(m+1) < k) :
    ∃ X, ∀ S, fits X S (m/2) (m-m/2+k) → ∀ z : ℤ, S m ≠ z := by
  obtain ⟨b,Y,_,w,_⟩ := h
  exact ⟨Y,fun _ p z eq => excluded w p l (by omega) (by omega) z eq⟩

#print axioms injective
#print axioms excluded
#print axioms history
#print axioms close
#print axioms separate
#print axioms integral
end MovingPhase263
