import Mathlib

/-! A quantitative CRT obstruction at every sufficiently large height. -/
namespace TailScale
open Filter

private theorem run (L b : ℕ → ℕ) (K : ℕ)
    (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (inc : ∀ i, b i ∣ L (i+1))
    (m : ℕ) (A : Finset ℕ) (early : ∀ i ∈ A, i < m)
    (good : ∀ i ∈ A, K < b i ∧ (L i).Coprime (b i)) :
    ∃ r : ℕ, ∀ t : ℕ, t ≡ r [MOD L m] →
      ∀ j < A.card, ∃ d > K, d ∣ L m ∧ d ∣ t+j := by
  induction m generalizing A with
  | zero =>
    have : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => (Nat.not_lt_zero i) (early i hi)
    subst A
    exact ⟨0,by simp⟩
  | succ m ih =>
    have sub (i : ℕ) (hi : i ∈ A.erase m) : i ∈ A := Finset.mem_of_mem_erase hi
    have past (i : ℕ) (hi : i ∈ A.erase m) : i < m := by
      have := early i (sub i hi)
      have := (Finset.mem_erase.mp hi).1
      omega
    obtain ⟨r,old⟩ := ih (A.erase m) past (fun i hi => good i (sub i hi))
    have step := chain m (m+1) (by omega)
    by_cases hm : m ∈ A
    · obtain ⟨big,cop⟩ := good m hm
      let k := (A.erase m).card
      obtain ⟨s,sr,sd⟩ := Nat.chineseRemainder cop r (b m-k%b m)
      refine ⟨s,fun t ht j hj => ?_⟩
      by_cases small : j < k
      · obtain ⟨d,h,l,x⟩ := old t ((ht.of_dvd step).trans sr) j small
        exact ⟨d,h,l.trans step,x⟩
      have eq : j = k := by unfold k at *; have := Finset.card_erase_add_one hm; omega
      subst j
      refine ⟨b m,big,inc m,Nat.modEq_zero_iff_dvd.mp ?_⟩
      have h := ((ht.of_dvd (inc m)).trans sd).add (show k ≡ k%b m [MOD b m] by simp [Nat.ModEq])
      rw [Nat.sub_add_cancel (Nat.mod_lt k (by omega : 0 < b m)).le] at h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    · rw [Finset.erase_eq_of_notMem hm] at old
      refine ⟨r,fun t ht j hj => ?_⟩
      obtain ⟨d,h,l,x⟩ := old t (ht.of_dvd step) j hj
      exact ⟨d,h,l.trans step,x⟩

/-- A prefix with more than K fresh large factors forces a jump above K
at every scale S at least as large as the prefix lcm and starting value. -/
theorem crossing (L X b : ℕ → ℕ) (m K S : ℕ) (A : Finset ℕ)
    (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (inc : ∀ i, b i ∣ L (i+1)) (pos : 0 < L m)
    (early : ∀ i ∈ A, i < m)
    (good : ∀ i ∈ A, K < b i ∧ (L i).Coprime (b i)) (many : K < A.card)
    (start : X m ≤ S) (scale : L m ≤ S)
    (diverges : Tendsto X atTop atTop)
    (slow : ∀ n ≥ m, X (n+1) < 2 * X n)
    (preserve : ∀ n ≥ m, X n < X (n+1) → ∀ d, d ∣ L n → d ∣ X n → d ∣ X (n+1)) :
    ∃ n ≥ m, S < 2 * X n ∧ X n < 2*S + K ∧ X n + K < X (n+1) := by
  obtain ⟨r,block⟩ := run L b K chain inc m A early good
  let t := S + ((r + L m - S % L m) % L m)
  have st : S ≤ t := Nat.le_add_right _ _
  have top : t < 2*S := by
    have := Nat.mod_lt (r + L m - S % L m) pos
    unfold t
    omega
  have eq : t ≡ r [MOD L m] := by
    have a : S ≡ S % L m [MOD L m] := by simp [Nat.ModEq]
    have c := a.add (show (r + L m - S % L m) % L m ≡ r + L m - S % L m [MOD L m] by simp [Nat.ModEq])
    rw [Nat.add_sub_of_le (by have := Nat.mod_lt S pos; omega : S % L m ≤ r + L m)] at c
    exact c.trans (by simp [Nat.ModEq])
  by_contra! no
  have trapped : ∀ n ≥ m, X n ≤ t+K := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      by_contra! exit
      have h := slow n hn
      have step := no n hn (by omega) (by omega)
      obtain ⟨d,big,l,x⟩ := block t eq (X n-t) (by omega)
      rw [Nat.add_sub_of_le (by omega : t ≤ X n)] at x
      have y := preserve n hn (by omega) d (l.trans (chain m n hn)) x
      have := Nat.le_of_dvd (show 0 < X (n+1)-X n by omega) (Nat.dvd_sub y x)
      omega
  obtain ⟨i,hi⟩ := eventually_atTop.1 (diverges.eventually (eventually_gt_atTop (t+K)))
  exact (hi (max i m) (le_max_left _ _)).not_ge (trapped _ (le_max_right _ _))

#print axioms crossing
end TailScale
