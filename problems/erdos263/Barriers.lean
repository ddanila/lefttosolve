import Mathlib

/-! CRT barriers for the positive jumps of integral tails. -/
namespace TailBarriers
open Filter

/-- Build a run of arbitrary length using divisors which persist in the prefix.
Only the existence of arbitrarily late fresh factors is needed. -/
private theorem build (L : ℕ → ℕ) (K : ℕ)
    (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (fresh : ∀ N, ∃ n ≥ N, ∃ d > K, d ∣ L (n+1) ∧ (L n).Coprime d)
    (len : ℕ) :
    ∃ N r : ℕ, ∀ t : ℕ, t ≡ r [MOD L N] →
      ∀ i < len, ∃ d > K, d ∣ L N ∧ d ∣ t+i := by
  induction len with
  | zero => exact ⟨0,0,by intros; omega⟩
  | succ len ih =>
    obtain ⟨N,r,old⟩ := ih
    obtain ⟨n,hn,d,hd,dl,cop⟩ := fresh N
    have pos : 0 < d := by omega
    obtain ⟨s,sr,sd⟩ := Nat.chineseRemainder cop r (d-len%d)
    refine ⟨n+1,s,fun t ht i hi => ?_⟩
    by_cases h : i < len
    · have eq := (ht.of_dvd (chain n (n+1) (by omega))).trans sr
      obtain ⟨m,hm,ml,mt⟩ := old t (eq.of_dvd (chain N n hn)) i h
      exact ⟨m,hm,ml.trans (chain N (n+1) (by omega)),mt⟩
    have il : i = len := by omega
    subst i
    refine ⟨d,hd,dl,Nat.modEq_zero_iff_dvd.mp ?_⟩
    have e := ((ht.of_dvd dl).trans sd).add (show len ≡ len%d [MOD d] by
      simp [Nat.ModEq])
    rw [Nat.sub_add_cancel (Nat.mod_lt len pos).le] at e
    exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl d))

/-- If the sequence diverges, upward steps preserving common divisors
of the current value and the prefix cannot be eventually bounded. -/
theorem jumps (L X : ℕ → ℕ) (K : ℕ)
    (pos : ∀ n, 0 < L n) (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (fresh : ∀ N, ∃ n ≥ N, ∃ d > K, d ∣ L (n+1) ∧ (L n).Coprime d)
    (diverges : Tendsto X atTop atTop)
    (preserve : ∀ᶠ n in atTop, X n < X (n+1) →
      ∀ d, d ∣ L n → d ∣ X n → d ∣ X (n+1)) :
    ∀ N, ∃ n ≥ N, X n + K < X (n+1) := by
  intro N
  by_contra! bounded
  obtain ⟨m,hm⟩ := eventually_atTop.1 preserve
  obtain ⟨a,r,block⟩ := build L K chain fresh (K+1)
  let start := max (max N m) a
  let t := r + X start * L a
  have large : X start ≤ t := by
    have := Nat.mul_le_mul_left (X start) (pos a)
    unfold t
    omega
  have eq : t ≡ r [MOD L a] := by simp [Nat.ModEq,t]
  have trapped : ∀ j ≥ start, X j ≤ t+K := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => omega
    | succ j hj ih =>
      have nj : N ≤ j := by unfold start at hj; omega
      have step := bounded j nj
      by_cases rising : X j < X (j+1)
      · by_cases inside : t ≤ X j
        · obtain ⟨d,hd,dl,dx⟩ := block t eq (X j-t) (by omega)
          rw [Nat.add_sub_of_le inside] at dx
          have aj : a ≤ j := by unfold start at hj; omega
          have mj : m ≤ j := by unfold start at hj; omega
          have dy := hm j mj rising d (dl.trans (chain a j aj)) dx
          have := Nat.le_of_dvd (show 0 < X (j+1)-X j by omega) (Nat.dvd_sub dy dx)
          omega
        · omega
      · omega
  obtain ⟨i,hi⟩ := eventually_atTop.1 (diverges.eventually (eventually_gt_atTop (t+K)))
  exact (hi (max i start) (le_max_left _ _)).not_ge (trapped _ (le_max_right _ _))

/-- The arithmetic recurrence of a rational tail. The eventual inequality
is the tail ratio tending to one, with a fixed amount of slack. -/
theorem integral_tail (b L X : ℕ → ℕ) (q : ℕ)
    (pos : ∀ n, 0 < L n) (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (inc : ∀ n, b n ∣ L (n+1))
    (large : Tendsto b atTop atTop) (diverges : Tendsto X atTop atTop)
    (recurrence : ∀ n, X (n+1) * (L n).gcd (b n) + q * L n = b n * X n)
    (small : ∀ᶠ n in atTop, X (n+1) * (L n).gcd (b n) < 2 * X n) :
    ∀ K N : ℕ, ∃ n ≥ N, X n + K < X (n+1) := by
  intro K
  obtain ⟨m,hm⟩ := eventually_atTop.1 small
  have cop (n : ℕ) (hn : m ≤ n) (h : X n < X (n+1)) : (L n).Coprime (b n) := by
    have e := hm n hn
    have hp := Nat.gcd_pos_of_pos_left (b n) (pos n)
    change (L n).gcd (b n) = 1
    by_contra bad
    have := Nat.mul_le_mul_left (X (n+1)) (show 2 ≤ (L n).gcd (b n) by omega)
    omega
  apply jumps L X K pos chain _ diverges
  · filter_upwards [eventually_ge_atTop m] with n hn
    intro h d hd dx
    have e := recurrence n
    rw [show (L n).gcd (b n) = 1 from cop n hn h, mul_one] at e
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd q)).mpr
      (e.symm ▸ dvd_mul_of_dvd_right dx (b n))
  · intro N
    obtain ⟨i,hi⟩ := eventually_atTop.1 (large.eventually (eventually_gt_atTop K))
    let j := max N (max i m)
    have rising : ∃ n ≥ j, X n < X (n+1) := by
      by_contra! h
      have down : ∀ n ≥ j, X n ≤ X j := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact le_rfl
        | succ k hk ih => exact (h k hk).trans ih
      obtain ⟨a,ha⟩ := eventually_atTop.1 (diverges.eventually (eventually_gt_atTop (X j)))
      exact (ha (max a j) (le_max_left _ _)).not_ge (down _ (le_max_right _ _))
    obtain ⟨n,hn,h⟩ := rising
    unfold j at hn
    exact ⟨n,by omega,b n,hi n (by omega),inc n,cop n (by omega) h⟩

#print axioms integral_tail
end TailBarriers
