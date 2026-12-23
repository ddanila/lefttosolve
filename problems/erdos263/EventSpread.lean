import EventSign

/-! A bounded central minor controls two neighbours on each side. -/
namespace EventSpread263
open EventRank263

def cost (K : ℤ) := 2*K^2+64*K

theorem spread {T K a b c f : ℤ}
    (hk : 0 ≤ K) (ht : 4096*K < T) (ct : 32*cost K < T)
    (hb : 0 ≤ b)
    (edge : 4096*cost K*(f+64*K) < T^2)
    (one : a^2 ≤ 2*K^2*b+2*K*T)
    (two : b^2 ≤ a*c+2*K*T)
    (three : c^2 ≤ b*f+2*K*T) : 32*a < T ∧ 32*b < T := by
  have t : 0 < T := by omega
  have co : 0 ≤ cost K := by unfold cost; positivity
  have small : 32*b < T := by
    by_contra! big
    have pb : 0 < b := by omega
    have err : 2*K*T ≤ 64*K*b := by nlinarith
    have ab : a^2 ≤ cost K*b := by unfold cost; linarith
    have cc : c^2 ≤ b*(f+64*K) := by linarith
    have mid : b^2 ≤ 2*(a*c) := by nlinarith [mul_le_mul_of_nonneg_right (show 128*K ≤ b by omega) hb]
    have cmp : b^2*b^2 ≤ (4*cost K*(f+64*K))*b^2 := by
      have m := mul_le_mul ab cc (sq_nonneg c) (mul_nonneg co hb)
      nlinarith [mul_self_le_mul_self (sq_nonneg b) mid]
    have r := le_of_mul_le_mul_right cmp (sq_pos_of_pos pb)
    nlinarith [mul_self_le_mul_self t.le big]
  refine ⟨?_,small⟩
  by_contra! big
  have bound : 32*a^2 ≤ cost K*T := by
    unfold cost
    nlinarith [mul_le_mul_of_nonneg_left small.le (sq_nonneg K)]
  nlinarith [mul_self_le_mul_self t.le big]

def cur (x : ℕ → ℤ) (i : ℕ) := x (i+2)-2*x (i+1)+x i

theorem lock {x : ℕ → ℤ} {i : ℕ} {T : ℤ}
    (ht : 0 < T) (lo : T ≤ 2*x i) (hi : x i ≤ 2*T) (next : T ≤ 2*x (i+1))
    (h : 32*|M x i| < T) (g : 32*|M x (i+1)| < T)
    (e : 32*|x (i+1)-x i|^3 ≤ T^2)
    (f : 32*|x (i+2)-x (i+1)|^3 ≤ T^2) :
    cur x (i+1) = cur x i := by
  let m := max |x (i+1)-x i| |x (i+2)-x (i+1)|
  have pm : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  have cube : 32*m^3 ≤ T^2 := by
    unfold m
    rcases le_total |x (i+1)-x i| |x (i+2)-x (i+1)| with a|a
    · rw [max_eq_right a]; exact f
    · rw [max_eq_left a]; exact e
  have mt : m ≤ T := by
    by_contra! gt
    nlinarith [mul_self_le_mul_self ht.le gt.le,
      mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (sq_nonneg m)]
  have l : x i*cur x i = M x i+(x (i+1)-x i)^2 := by unfold cur M; ring
  have b : |x i*cur x i| ≤ |M x i|+m^2 := by
    rw [l]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
  have p := mul_le_mul (show |x (i+2)-x (i+1)| ≤ m from le_max_right _ _) b
    (abs_nonneg _) pm
  have s : 16*|(x (i+2)-x (i+1))*(x i*cur x i)| ≤ T^2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul mt h.le (by positivity) ht.le]
  have id : x i*x (i+1)*(cur x (i+1)-cur x i) =
      x i*(M x (i+1)-M x i)+(x (i+2)-x (i+1))*(x i*cur x i) := by
    unfold cur M; ring
  by_contra ne
  have one : 1 ≤ |cur x (i+1)-cur x i| := by have := abs_pos.mpr (sub_ne_zero.mpr ne); omega
  have pos : 0 ≤ x i*x (i+1) := mul_nonneg (by omega) (by omega)
  have low := mul_le_mul_of_nonneg_left one pos
  rw [← abs_of_nonneg pos, ← abs_mul, id] at low
  have w := low.trans (abs_add_le _ _)
  rw [abs_of_nonneg pos, abs_mul (x i), abs_of_nonneg (show 0 ≤ x i by omega)] at w
  have diff : 16*|M x (i+1)-M x i| ≤ T := by linarith [abs_sub (M x (i+1)) (M x i)]
  nlinarith [mul_le_mul hi diff (by positivity) (by omega),
    mul_le_mul lo next ht.le (by omega)]

theorem side (x : ℕ → ℤ) (i : ℕ) {T K : ℤ}
    (_ht : 0 < T) (_hk : 0 ≤ K) (lo : 0 < x (i+2)) (hi : x (i+2) ≤ 2*T)
    (bd : |d x i| ≤ K) :
    |M x (i+1)|^2 ≤ |M x i| * |M x (i+2)|+2*K*T := by
  have eq : M x (i+1)^2 = M x i*M x (i+2)-x (i+2)*d x i := by
    unfold M d; ring
  rw [← abs_pow,eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos lo]
  nlinarith [mul_le_mul hi bd (abs_nonneg _) (by omega)]

theorem flat {x : ℕ → ℤ} {i : ℕ} (a : cur x (i+1) = cur x i)
    (b : cur x (i+2) = cur x (i+1)) : d x i = -(cur x i)^3 := by
  have e : x (i+3) = 3*x (i+2)-3*x (i+1)+x i := by unfold cur at a; linarith
  have f : x (i+4) = 6*x (i+2)-8*x (i+1)+3*x i := by unfold cur at b; linarith
  unfold d cur
  rw [e,f]; ring

theorem window (x : ℕ → ℤ) (i : ℕ) {T K : ℤ}
    (hk : 0 ≤ K) (ht : 4096*K < T) (ct : 32*cost K < T)
    (band : ∀ j ≤ 8, T ≤ 2*x (i+j) ∧ x (i+j) ≤ 2*T)
    (bd : ∀ j ≤ 6, |d x (i+j)| ≤ K)
    (edge : ∀ j ≤ 8, 4096*cost K*(|M x (i+j)|+64*K) < T^2)
    (slow : ∀ j ≤ 6, 32*|x (i+j+1)-x (i+j)|^3 ≤ T^2) :
    d x (i+2)*d x (i+4) = d x (i+3)^2 := by
  by_contra ne
  have t : 0 < T := by omega
  have h : |M x (i+4)| ≤ 2*K^2 := by
    have q := gap x (i+2) ne
    change (M x (i+4)).natAbs ≤ _ at q
    have r : |M x (i+4)| ≤ |d x (i+2)*d x (i+4)-d x (i+3)^2| := by
      simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr q)
    refine (r.trans (abs_sub _ _)).trans ?_
    rw [abs_mul,abs_pow]
    nlinarith [mul_le_mul (bd 2 (by decide)) (bd 4 (by decide)) (abs_nonneg _) hk,
      pow_le_pow_left₀ (abs_nonneg _) (bd 3 (by decide)) 2]
  have s (j : ℕ) (u : j ≤ 6) := side x (i+j) t hk
    (by have := (band (j+2) (by omega)).1; rw [← add_assoc] at this; omega)
    (by simpa only [add_assoc] using (band (j+2) (by omega)).2) (bd j u)
  have l := spread hk ht ct (abs_nonneg (M x (i+2))) (edge 0 (by decide))
    (a := |M x (i+3)|) (c := |M x (i+1)|)
    (by linarith! only [s 2 (by decide),mul_le_mul_of_nonneg_right h (abs_nonneg (M x (i+2)))])
    (by linarith! only [s 1 (by decide)]) (by nlinarith [s 0 (by decide)])
  have r := spread hk ht ct (abs_nonneg (M x (i+6))) (edge 8 (by decide))
    (a := |M x (i+5)|) (c := |M x (i+7)|)
    (by linarith! only [s 4 (by decide),mul_le_mul_of_nonneg_right h (abs_nonneg (M x (i+6)))])
    (s 5 (by decide)) (s 6 (by decide))
  have m : 32*|M x (i+4)| < T := by unfold cost at ct; linarith
  have step (j : ℕ) (u : j ≤ 5) := lock (x := x) (i := i+j) t
    (band j (by omega)).1 (band j (by omega)).2
    (by simpa only [add_assoc] using (band (j+1) (by omega)).1)
    (e := slow j (by omega)) (f := by simpa only [add_assoc] using slow (j+1) (by omega))
  have a := step 2 (by decide) l.2 l.1
  have b := step 3 (by decide) l.1 m
  have c := step 4 (by decide) m r.1
  have e := step 5 (by decide) r.1 r.2
  apply ne
  rw [flat a b,flat c e,flat b c]
  change cur x (i+4) = cur x (i+3) at b
  change cur x (i+3) = cur x (i+2) at a
  rw [b,a]; ring

#print axioms spread
#print axioms lock
#print axioms side
#print axioms flat
#print axioms window
end EventSpread263
