import RadicalPath

/-! The prefix filter cannot reject a seed that survives two more edges. -/
namespace RadicalLookahead263
open Radical263 ReducedSeries263 Frontier263

variable {b X : ℕ → ℕ} {n i k : ℕ}

lemma terminal (h : Data b X i) (slow : (X (i+2):ℝ) < 2*X (i+1)) (next : 7*A (i+1) ≤ 8*(b (i+1):ℝ)) :
    7*A i*X i ≤ 4*center b X i ∧ 4*center b X i ≤ 9*A i*X i := by
  have x := h.xp
  have y := h.slow.1
  have z := h.slow.2
  have t := h.big
  have a := ap i
  have u := h.band
  have f : 7*A i < 8*(b i:ℝ) := by
    by_contra! no
    have e : 8*(b i:ℝ) = 7*A i := by linarith [u.1]
    rw [square] at next
    have s := mul_le_mul_of_nonneg_left y (sq_nonneg (A i))
    have m := mul_le_mul_of_nonneg_right next
      (show 0 ≤ (X (i+1):ℝ) by positivity)
    have l := mul_le_mul_of_nonneg_right (show 2 ≤ (b i:ℝ) by linarith)
      (show 0 ≤ (X (i+1):ℝ) by positivity)
    have q := mul_le_mul_of_nonneg_right (congrArg (fun r : ℝ => r^2) e).le x.le
    linarith [h.edge]
  have mult : ∃ d : ℕ, (2:ℕ)^2^i = 8*d := by
    have j : 2 ≤ i := by
      by_contra! bad
      interval_cases i <;> norm_num [A] at t
    exact pow_dvd_pow 2 (show 3 ≤ 2^i by
      have := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) j
      omega)
  obtain ⟨d,hd⟩ := mult
  have eq : A i = 8*d := by unfold A; exact_mod_cast hd
  have le : 7*d < b i := by
    exact_mod_cast (show 7*(d:ℝ) < b i by linarith)
  have f' : 7*A i+8 ≤ 8*(b i:ℝ) := by
    have w : 7*(d:ℝ)+1 ≤ b i := by exact_mod_cast le
    linarith
  unfold center
  constructor <;> linarith [mul_le_mul_of_nonneg_right f' x.le,
    mul_le_mul_of_nonneg_right u.2 x.le]

def fits (X : ℕ → ℕ) (i k : ℕ) (r : ℝ) :=
  7*(word X i k:ℝ)*X (i+k) ≤ 8*(r/(2*A i))^(2^k) ∧
  8*(r/(2*A i))^(2^k) ≤ 9*(word X i k:ℝ)*X (i+k)

lemma pull (X : ℕ → ℕ) (i k : ℕ) {r s : ℝ} (link : r^2 = 2*X i*s)
    (f : fits X (i+1) k s) : fits X i (k+1) r := by
  have e : (r/(2*A i))^(2^(k+1)) = (X i:ℝ)^(2^k)*(s/(2*A (i+1)))^(2^k) := by
    rw [pow_succ',pow_mul,div_pow,link,mul_pow,← square,← mul_pow]
    congr 1
    ring
  unfold fits
  rw [e,word,Nat.cast_mul,Nat.cast_pow,show i+(k+1) = i+1+k by omega]
  have w : 0 ≤ (X i:ℝ)^(2^k) := by positivity
  constructor <;> linarith [mul_le_mul_of_nonneg_left f.1 w,mul_le_mul_of_nonneg_left f.2 w]

lemma back (h : Data b X i) (g : Data b X (i+1)) {s : ℝ}
    (l : center b X (i+1) ≤ s) (u : s ≤ center b X (i+1)+X (i+2)) :
    let r := Real.sqrt (2*X i*s)
    center b X i ≤ r ∧ r ≤ center b X i+X (i+1) ∧
    (X i:ℝ) ≤ 24*A i*(r-center b X i) ∧ A i*(r-center b X i) ≤ 3*X i := by
  let r := Real.sqrt (2*X i*s)
  have x := h.xp
  have y := g.xp
  have a := ap i
  have sp := (mul_pos (ap (i+1)) y).trans_le ((bounds g).1.trans l)
  have link : r^2 = 2*X i*s := Real.sq_sqrt (by positivity)
  have m := mul_le_mul_of_nonneg_left l (show 0 ≤ 2*(X i:ℝ) by positivity)
  have t := mul_le_mul_of_nonneg_left u (show 0 ≤ 2*(X i:ℝ) by positivity)
  have d := mul_le_mul_of_nonneg_right h.big x.le
  have L := (bounds h).1
  have low : center b X i ≤ r := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    linarith [identity h,(gap h g).1,sq_nonneg (X i:ℝ)]
  have high : r ≤ center b X i+X (i+1) := by
    apply le_of_sq_le_sq _ (by linarith)
    have z := mul_le_mul_of_nonneg_left (show 12*(X i:ℝ) ≤ center b X i by linarith) y.le
    linarith [identity h,(gap h g).2,mul_le_mul_of_nonneg_left h.slow.1 x.le,
      sq_nonneg (X (i+1):ℝ),sq_nonneg (X i:ℝ)]
  have top : r ≤ 3*A i*X i := by
    unfold center at high
    linarith [mul_le_mul_of_nonneg_right h.band.2 x.le]
  refine ⟨low,high,?_,?_⟩
  · have j := mul_le_mul_of_nonneg_right
      (show r+center b X i ≤ 6*A i*X i by linarith [(bounds h).2]) (sub_nonneg.mpr low)
    apply le_of_mul_le_mul_left _ x
    linarith [identity h,(gap h g).1]
  have j := mul_le_mul_of_nonneg_right
    (show 2*A i*X i ≤ r+center b X i by linarith) (sub_nonneg.mpr low)
  apply le_of_mul_le_mul_left _ x
  linarith [identity h,(gap h g).2,sq_nonneg (X (i+1):ℝ)]

lemma liftWord (h : ∀ j ≥ i, j ≤ i+k → Data b X j)
    (slow : (X (i+k+2):ℝ) < 2*X (i+k+1))
    (last : 7*A (i+k+1) ≤ 8*(b (i+k+1):ℝ)) :
    ∃ r, fits X i k r ∧ center b X i ≤ r ∧ r ≤ center b X i+X (i+1) ∧
      (0 < k → (X i:ℝ) ≤ 24*A i*(r-center b X i) ∧ A i*(r-center b X i) ≤ 3*X i) := by
  induction k generalizing i with
  | zero =>
    have t := terminal (h i le_rfl le_rfl) slow last
    refine ⟨center b X i,?_,le_rfl,le_add_of_nonneg_right (by positivity),by omega⟩
    simp only [fits,word,Nat.cast_one,pow_zero,pow_one,Nat.add_zero]
    have a := ap i
    constructor <;> field_simp <;> linarith [t.1,t.2]
  | succ k ih =>
    obtain ⟨s,f,l,u,_⟩ := ih (i := i+1) (fun j hj r => h j (by omega) (by omega))
      (by rw [show i+1+k = i+(k+1) by omega]; exact slow)
      (by rw [show i+1+k = i+(k+1) by omega]; exact last)
    have g := h (i+1) (by omega) (by omega)
    have sp := (mul_pos (ap (i+1)) g.xp).trans_le ((bounds g).1.trans l)
    obtain ⟨a,d,e⟩ := back (h i le_rfl (by omega)) g l u
    exact ⟨_,pull X i k (Real.sq_sqrt (by positivity)) f,a,d,fun _ => e⟩

theorem automatic (late : 3 ≤ n) (w : window b X n (k+2)) :
    ∃ r, fits X n (k+1) r ∧ (X n:ℝ) ≤ 24*A n*(r-center b X n) ∧
      A n*(r-center b X n) ≤ 3*X n := by
  have h (j : ℕ) (nj : n ≤ j) (jk : j ≤ n+(k+1)) : Data b X j := by
    have f := w.1.2 j nj (by omega)
    have g := w.2.2.2 j nj (by omega)
    refine ⟨by exact_mod_cast f.1,?_,w.1.1 j nj (by omega),?_,by exact_mod_cast f.2.2.2.2.2⟩
    · unfold A
      exact_mod_cast (show 16 ≤ (2:ℕ)^2^j from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show 2^2 ≤ (2:ℕ)^j from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)))
    exact_mod_cast g.2
  obtain ⟨r,f,_,_,e⟩ := liftWord h (by exact_mod_cast (w.1.2 (n+(k+1)) (by omega) (by omega)).2.2.2.2.1) (w.1.1 _ (by omega) (by omega)).1
  exact ⟨r,f,e (by omega)⟩

#print axioms automatic
end RadicalLookahead263
