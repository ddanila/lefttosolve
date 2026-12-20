import Orbit

/-! A prime in the past restricts later observation words, even if the
entire word would pass the local recurrence in isolation. -/
namespace Memory263
open Filter Topology ReducedSeries263 Orbit263

theorem persist (b X : ℕ → ℕ)
    (step : ∀ i, b i^2*X i+X (i+2) = (b i+b (i+1))*X (i+1))
    (p m : ℕ) (div : p ∣ b m) (i : ℕ) (hi : m < i) :
    (X (i+1) : ZMod p) = (b i : ZMod p)*X i := by
  let D (j : ℕ) := (b j : ZMod p)*X j - X (j+1)
  have recD (j : ℕ) : D (j+1) = b j*D j := by
    have e := congrArg (fun x : ℕ => (x:ZMod p)) (step j)
    push_cast at e
    unfold D
    linear_combination -e
  have z : D i = 0 := by
    induction i, hi using Nat.le_induction with
    | base =>
      have zero : (b m:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
      rw [recD,zero,zero_mul]
    | succ i hi ih => rw [recD,ih,mul_zero]
  exact (sub_eq_zero.mp z).symm

theorem noRun (b X : ℕ → ℕ)
    (step : ∀ i, b i^2*X i+X (i+2) = (b i+b (i+1))*X (i+1))
    (p m a : ℕ) (pr : p.Prime) (div : p ∣ b m) (past : m < a)
    (d : ZMod p)
    (word : ∀ j < p, (X (a+j+1):ZMod p) = (X (a+j):ZMod p)+d) :
    d = 0 := by
  let _ : Fact p.Prime := ⟨pr⟩
  by_contra nz
  have progression (j : ℕ) (hj : j ≤ p) :
      (X (a+j):ZMod p) = X a + (j:ZMod p)*d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,word j hj,ih (by omega),Nat.cast_succ]
      ring
  let z := -(X a:ZMod p) / d
  have lt := ZMod.val_lt z
  have zero : (X (a+z.val):ZMod p) = 0 := by
    rw [progression _ lt.le,ZMod.natCast_zmod_val]
    unfold z
    rw [div_mul_cancel₀ _ nz,add_neg_cancel]
  have next := persist b X step p m div (a+z.val) (by omega)
  rw [word _ lt,zero,mul_zero,zero_add] at next
  exact nz next

/-- Input slopes can be signed. Both their sizes and the prime may
vary from one detection interval to another. -/
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (hits : ∀ N : ℕ, ∀ δ : ℝ, 0 < δ → ∃ p > N, p.Prime ∧ ∃ m a : ℕ,
      p ∣ b m ∧ m < a ∧ N ≤ a ∧ ∃ (d : ℕ → ℤ) (r : ZMod p), r ≠ 0 ∧
        ∀ j < p, (d j:ZMod p) = r ∧
          |scaledPrefix b (a+j+1)-scaledPrefix b (a+j)-d j| < δ) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨q,X,_,R,qp,approx,zero,_,_,_,_,_,step⟩ := representation b hb lim rat
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp zero (1/4) (by norm_num))
  simp only [Real.dist_eq,sub_zero] at hN
  obtain ⟨p,hp,pr,m,a,div,past,late,d,r,nz,words⟩ :=
    hits (max N q) (1/(4*q)) (by positivity)
  let _ : Fact p.Prime := ⟨pr⟩
  have qz : (q:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by exact_mod_cast qp) (by omega)
  apply (mul_ne_zero qz nz)
  apply noRun b X step p m a pr div past
  intro j hj
  obtain ⟨dr,small⟩ := words j hj
  rw [abs_lt] at small
  have x := abs_lt.mp (hN (a+j) (by omega))
  have y := abs_lt.mp (hN (a+j+1) (by omega))
  let z : ℤ := X (a+j+1) - (X (a+j):ℤ) - (q:ℤ)*d j
  have bound : |(z:ℝ)| < 1 := by
    unfold z
    push_cast
    rw [approx,approx,abs_lt]
    obtain ⟨l,h⟩ := small
    rw [← neg_div,div_lt_iff₀ (by positivity : 0 < 4*(q:ℝ))] at l
    rw [lt_div_iff₀ (by positivity : 0 < 4*(q:ℝ))] at h
    constructor <;> linarith
  have e : |z| < 1 := by exact_mod_cast bound
  rw [abs_lt] at e
  have t := congrArg (fun w : ℤ => (w:ZMod p)) (show z = 0 by omega)
  unfold z at t
  push_cast at t
  rw [dr] at t
  linear_combination t

#print axioms persist
#print axioms noRun
#print axioms irrational
end Memory263
