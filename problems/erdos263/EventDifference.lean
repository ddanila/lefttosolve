import EventPower

/-! Integer differences on a window approximated by a geometric progression. -/
namespace EventDifference263

def delta (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => x i
  | k+1, i => delta x k (i+1)-delta x k i

theorem error (x : ℕ → ℤ) (y q e : ℝ) (L : ℕ)
    (close : ∀ i ≤ L, |(x i:ℝ)-y*q^i| ≤ e) (k i : ℕ) (u : i+k ≤ L) :
    |(delta x k i:ℝ)-y*q^i*(q-1)^k| ≤ 2^k*e := by
  induction k generalizing i with
  | zero => simpa [delta] using close i (by omega)
  | succ k ih =>
    rw [delta,Int.cast_sub]
    have a := ih (i+1) (by omega)
    have b := ih i (by omega)
    rw [show (delta x k (i+1):ℝ)-delta x k i-y*q^i*(q-1)^(k+1) =
      ((delta x k (i+1):ℝ)-y*q^(i+1)*(q-1)^k) -
      ((delta x k i:ℝ)-y*q^i*(q-1)^k) by ring]
    exact (abs_sub _ _).trans ((add_le_add a b).trans (by rw [pow_succ]; linarith))

theorem vanish (x : ℕ → ℤ) (y q e : ℝ) (L : ℕ)
    (close : ∀ i ≤ L, |(x i:ℝ)-y*q^i| ≤ e) (k i : ℕ) (u : i+k ≤ L)
    (tiny : 2^k*e+|y*q^i*(q-1)^k| < 1) : delta x k i = 0 := by
  have b := error x y q e L close k i u
  have a := (abs_sub_abs_le_abs_sub (delta x k i:ℝ) (y*q^i*(q-1)^k)).trans b
  have z : |(delta x k i:ℝ)| < 1 := by linarith
  have t : |delta x k i| < 1 := by exact_mod_cast z
  by_contra ne
  have := abs_pos.mpr ne
  omega

def hank (a b c d e : ℝ) := a*(c*e-d^2)-b*(b*e-c*d)+c*(b*d-c^2)

theorem leading (r : ℝ) :
    hank 1 r (r*(r-1)) (r*(r-1)*(r-2)) (r*(r-1)*(r-2)*(r-3)) =
      -2*r^2*(r-1) := by
  unfold hank; ring

def second (a b c d e f g h i j : ℝ) :=
  f*(c*e-d^2)+a*(h*e+c*j-2*d*i)-g*(b*e-c*d)-b*(g*e+b*j-h*d-c*i)+
    h*(b*d-c^2)+c*(g*d+b*i-2*c*h)

theorem nextTerm (r t : ℝ) :
    second 1 r (r*(r-1)) (r*(r-1)*(r-2)) (r*(r-1)*(r-2)*(r-3))
      (r*t) (r*(r-1)*(t+1/2)) (r*(r-1)*(r-2)*(t+1))
      (r*(r-1)*(r-2)*(r-3)*(t+3/2)) (r*(r-1)*(r-2)*(r-3)*(r-4)*(t+2)) =
      -2*r^2*(r-1)*(3*r-6)*(t+2) := by
  unfold second; ring

#print axioms error
#print axioms vanish
#print axioms leading
#print axioms nextTerm
end EventDifference263
