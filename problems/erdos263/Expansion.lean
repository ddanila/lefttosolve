import Triples

/-! Expansion for prefixes sharing a prescribed sequence of observations. -/
namespace Expansion263
open ReducedSeries263 Triples263

def band (b : ℕ → ℕ) (n : ℕ) : Prop :=
  7*A n ≤ 8*(b n:ℝ) ∧ 8*(b n:ℝ) ≤ 9*A n

def follows (b X : ℕ → ℕ) (n k : ℕ) : Prop :=
  (∀ i, n ≤ i → i ≤ n+k → band b i) ∧
  ∀ i, n ≤ i → i < n+k → pair (b i) (b (i+1)) (X i) (X (i+1)) (X (i+2))

theorem difference {b c d e u p t : ℕ}
    (h : pair b c u p t) (g : pair d e u p t) :
    (p:ℝ)*(e-(c:ℝ)) = ((d:ℝ)-b)*(((d:ℝ)+b)*u-p) := by
  have x : ((b:ℝ)+c)*p = (b:ℝ)^2*u+t := by exact_mod_cast h.2.2.2.2.2
  have y : ((d:ℝ)+e)*p = (d:ℝ)^2*u+t := by exact_mod_cast g.2.2.2.2.2
  linear_combination y - x

theorem expand {b c d e u p t : ℕ} {a : ℝ} (big : 18 ≤ a)
    (l : 7*a ≤ 8*(b:ℝ)) (r : 7*a ≤ 8*(d:ℝ)) (slow : 8*p ≤ 9*u)
    (h : pair b c u p t) (g : pair d e u p t) :
    3/2*(|(d:ℝ)-b|/a) ≤ |(e:ℝ)-c|/a^2 := by
  have pos : 0 < a := by linarith
  have pp : (0:ℝ) < p := by exact_mod_cast h.2.1
  have s : 8*(p:ℝ) ≤ 9*u := by exact_mod_cast slow
  have f : 3/2*a*p ≤ ((d:ℝ)+b)*u-p := by
    linarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg u : (0:ℝ) ≤ u),
      mul_le_mul_of_nonneg_right r (Nat.cast_nonneg u : (0:ℝ) ≤ u),
      mul_le_mul_of_nonneg_left s pos.le, mul_le_mul_of_nonneg_right big pp.le]
  have z := congrArg abs (difference h g)
  rw [abs_mul,abs_mul,abs_of_pos pp,abs_of_nonneg (le_trans (by positivity) f)] at z
  have w := mul_le_mul_of_nonneg_left f (abs_nonneg ((d:ℝ)-b))
  field_simp
  apply le_of_mul_le_mul_left _ pp
  linarith

theorem width (b d X : ℕ → ℕ) (n k : ℕ)
    (h : follows b X n k) (g : follows d X n k)
    (late : ∀ i ≥ n, 18 ≤ A i)
    (slow : ∀ i, n ≤ i → i < n+k → 8*X (i+1) ≤ 9*X i) :
    (3/2:ℝ)^k * |(d n:ℝ)-b n| ≤ A n/4 := by
  let dist (i : ℕ) := |(d i:ℝ)-b i|/A i
  have grow (j : ℕ) (hj : j ≤ k) : (3/2:ℝ)^j * dist n ≤ dist (n+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have lo : n ≤ n+j := by omega
      have hi : n+j < n+k := by omega
      have e := expand (late _ lo) (h.1 _ lo hi.le).1 (g.1 _ lo hi.le).1
        (slow _ lo hi) (h.2 _ lo hi) (g.2 _ lo hi)
      rw [← square] at e
      rw [pow_succ',mul_assoc,← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0:ℝ) ≤ 3/2)).trans e
  have endpt : dist (n+k) ≤ 1/4 := by
    apply (div_le_iff₀ (ap _)).mpr
    obtain ⟨l,r⟩ := h.1 (n+k) (by omega) le_rfl
    obtain ⟨s,t⟩ := g.1 (n+k) (by omega) le_rfl
    rw [abs_le]
    constructor <;> linarith
  have f := (grow k le_rfl).trans endpt
  unfold dist at f
  rw [← mul_div_assoc,div_le_iff₀ (ap n)] at f
  linarith

theorem uniqueStart (b d X : ℕ → ℕ) (n k : ℕ)
    (h : follows b X n k) (g : follows d X n k)
    (late : ∀ i ≥ n, 18 ≤ A i)
    (slow : ∀ i, n ≤ i → i < n+k → 8*X (i+1) ≤ 9*X i)
    (long : A n/4 < (3/2:ℝ)^k) : d n = b n := by
  have w := width b d X n k h g late slow
  by_contra ne
  have one : (1:ℝ) ≤ |(d n:ℝ)-b n| := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact le_abs.mpr (.inr (by linarith [show (d n:ℝ)+1 ≤ b n by exact_mod_cast l]))
    · exact le_abs.mpr (.inl (by linarith [show (b n:ℝ)+1 ≤ d n by exact_mod_cast l]))
  exact long.not_ge ((le_mul_of_one_le_right (by positivity) one).trans w)

#print axioms difference
#print axioms expand
#print axioms width
#print axioms uniqueStart
end Expansion263
