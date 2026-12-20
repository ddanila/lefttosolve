import Mathlib

/-! A one-sided drift obstruction for integral tails.
The real sequence Z is the scaled prefix product minus its limiting linear term. -/
namespace TailDrift
open Filter

/-- A nonnegative sequence with asymptotically nonpositive upper
increments has arbitrarily late, arbitrarily long runs of small changes. -/
theorem flat (Z : ℕ → ℝ) (N L : ℕ) (hL : 0 < L)
    (low : ∀ n ≥ N, 0 ≤ Z n)
    (slow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Z (n+1) - Z n ≤ ε) :
    ∃ n ≥ N, ∀ j < L, |Z (n+j+1) - Z (n+j)| ≤ 1/100 := by
  let δ : ℝ := 1/(200*L)
  have dp : 0 < δ := by unfold δ; positivity
  have dl : (L : ℝ)*δ = 1/200 := by unfold δ; field_simp
  have dsmall : δ ≤ 1/100 := by
    have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  obtain ⟨M,hm⟩ := eventually_atTop.1 (slow δ dp)
  let A := max M N
  have bound (n : ℕ) (hn : A ≤ n) (i : ℕ) : Z (n+i) ≤ Z n + i*δ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      have := hm (n+i) (by unfold A at hn; omega)
      linarith
  by_contra! h
  have drop (n : ℕ) (hn : A ≤ n) : Z (n+L) ≤ Z n - 1/200 := by
    obtain ⟨j,hj,bad⟩ := h n (by unfold A at hn; omega)
    have one := hm (n+j) (by unfold A at hn; omega)
    have neg : Z (n+j+1) - Z (n+j) < -(1/100) := by
      rcases lt_abs.mp bad with b|b <;> linarith
    have last := bound (n+j+1) (by omega) (L-(j+1))
    rw [show n+j+1+(L-(j+1)) = n+L by omega,Nat.cast_sub hj,Nat.cast_succ] at last
    linarith [bound n hn j]
  have many (k : ℕ) : Z (A+k*L) ≤ Z A - k/200 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_succ]
      linarith [drop (A+k*L) (by omega)]
  obtain ⟨k,hk⟩ := exists_nat_gt (200*Z A)
  linarith [many k,low (A+k*L) (by unfold A; omega)]

/-- A fixed sufficiently large prime in the prefix prevents long
arithmetic progressions of nonzero small slope. -/
theorem impossible (Z : ℕ → ℝ) (X : ℕ → ℕ) (C : ℝ) (hc : 0 ≤ C)
    (p N : ℕ) (hp : p.Prime) (big : C+1 < p)
    (low : ∀ n ≥ N, 0 ≤ Z n)
    (slow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Z (n+1) - Z n ≤ ε)
    (approx : ∀ n ≥ N, |(X n : ℝ) - (Z n + n*C - C)| ≤
      2*|Z (n+1)-Z n| + 1/100)
    (moves : ∀ n ≥ N, X n ≠ X (n+1))
    (keep : ∀ n ≥ N, p ∣ X n → p ∣ X (n+1)) : False := by
  obtain ⟨n,hn,run⟩ := flat Z N (p+1) (by omega) low slow
  have near (j : ℕ) (hj : j ≤ p) :
      |(X (n+j) : ℝ) - (Z (n+j) + (↑(n+j) : ℝ)*C - C)| ≤ 3/100 := by
    linarith [approx (n+j) (by omega),run j (by omega)]
  have slope (j : ℕ) (hj : j < p) :
      |(X (n+j+1) : ℝ) - X (n+j) - C| < 1/4 := by
    have l := abs_le.mp (near j hj.le)
    have r := abs_le.mp (near (j+1) hj)
    rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one] at r
    have z := abs_le.mp (run j (by omega))
    apply abs_lt.mpr
    constructor <;> linarith
  have init := abs_lt.mp (slope 0 hp.pos)
  simp only [add_zero] at init
  have inc : X n < X (n+1) := by
    by_contra! le
    have h : (X (n+1) : ℝ)+1 ≤ X n := by exact_mod_cast (show X (n+1)+1 ≤ X n by have := moves n hn; omega)
    linarith
  let d := X (n+1) - X n
  have eq : X (n+1) = X n + d := by unfold d; omega
  have dp : 0 < d := by omega
  have ds : d < p := by
    have e : (X (n+1) : ℝ) = X n + (d : ℝ) := by exact_mod_cast eq
    exact_mod_cast (show (d : ℝ) < p by linarith)
  have step (j : ℕ) (hj : j < p) : X (n+j+1) = X (n+j) + d := by
    have h := abs_lt.mp (slope j hj)
    have e : (X (n+1) : ℝ) = X n + (d : ℝ) := by exact_mod_cast eq
    have a : X (n+j+1) < X (n+j)+d+1 := by
      exact_mod_cast (show (X (n+j+1) : ℝ) < X (n+j)+(d:ℝ)+1 by linarith)
    have b : X (n+j)+d < X (n+j+1)+1 := by
      exact_mod_cast (show (X (n+j) : ℝ)+(d:ℝ) < X (n+j+1)+1 by linarith)
    omega
  have line (j : ℕ) (hj : j ≤ p) : X (n+j) = X n + j*d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,step j hj,ih (by omega),Nat.succ_mul,add_assoc]
  let : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := -(X n : ZMod p) / d
  have dn : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ds.not_ge (Nat.le_of_dvd dp h)
  have hit : p ∣ X (n+z.val) := by
    rw [line _ (ZMod.val_lt z).le,← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold z
    rw [div_mul_cancel₀ _ dn,add_neg_cancel]
  have after := keep (n+z.val) (by omega) hit
  rw [step _ (ZMod.val_lt z)] at after
  exact ds.not_ge (Nat.le_of_dvd dp ((Nat.dvd_add_iff_right hit).mpr after))

#print axioms impossible
end TailDrift
