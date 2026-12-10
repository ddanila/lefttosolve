import Mathlib

namespace A331625

private theorem not_dvd_distinct_offsets {a p s t : ℕ}
    (hs : s < p) (ht : t < p) (hst : s ≠ t) (hd : p ∣ a + s) :
    ¬ p ∣ a + t := by
  intro ht'
  rcases Nat.lt_or_gt_of_ne hst with h | h
  · have hh : p ∣ t - s := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub ht' hd
    have := Nat.le_of_dvd (show 0 < t - s by omega) hh
    omega
  · have hh : p ∣ s - t := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hd ht'
    have := Nat.le_of_dvd (show 0 < s - t by omega) hh
    omega

/-- All starts in one residue class modulo the product give each row its
prescribed prime power. No other prescribed prime divides that row. -/
theorem exists_prescribed_factors {h K : ℕ} (hK : 0 < K) (p : Fin h → ℕ)
    (hprime : ∀ t, (p t).Prime) (hlarge : ∀ t, h < p t)
    (hinj : Function.Injective p) :
    let M := ∏ t : Fin h, p t ^ K
    ∃ a < M, ∀ b : ℕ, ∀ t : Fin h,
      p t ^ K ∣ a + M * b + t.val ∧ ∀ u : Fin h, u ≠ t → ¬ p u ∣ a + M * b + t.val := by
  dsimp only
  let modulus (t : Fin h) := p t ^ K
  let M := ∏ t : Fin h, modulus t
  have hn : ∀ t ∈ (Finset.univ : Finset (Fin h)), modulus t ≠ 0 :=
    fun t _ => pow_ne_zero _ (hprime t).ne_zero
  have hc : (↑(Finset.univ : Finset (Fin h)) : Set (Fin h)).Pairwise
      (fun s t => (modulus s).Coprime (modulus t)) := by
    intro s _ t _ hst
    exact Nat.coprime_pow_primes _ _ (hprime s) (hprime t) (fun he => hst (hinj he))
  let a := Nat.chineseRemainderOfFinset
    (fun t : Fin h => modulus t - t.val) modulus Finset.univ hn hc
  refine ⟨a.val, Nat.chineseRemainderOfFinset_lt_prod _ _ hn hc, ?_⟩
  have hdiv (b : ℕ) (t : Fin h) : modulus t ∣ a.val + M * b + t.val := by
    have hm : modulus t ∣ M := Finset.dvd_prod_of_mem modulus (Finset.mem_univ t)
    have ht : t.val ≤ modulus t := by
      have hpow : p t ≤ modulus t := by
        simpa [modulus] using Nat.pow_le_pow_right (hprime t).pos (show 1 ≤ K by omega)
      exact t.isLt.le.trans ((hlarge t).le.trans hpow)
    have ha := a.property t (Finset.mem_univ t)
    have hmul := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm b)
    have hall := (ha.add hmul).add (Nat.ModEq.refl t.val)
    rw [add_zero, Nat.sub_add_cancel ht] at hall
    exact Nat.modEq_zero_iff_dvd.mp (hall.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  intro b t
  refine ⟨hdiv b t, ?_⟩
  intro u hut
  have hpu : p u ∣ modulus u := dvd_pow_self _ hK.ne'
  exact not_dvd_distinct_offsets (u.isLt.trans (hlarge u)) (t.isLt.trans (hlarge u))
    (fun he => hut (Fin.ext he)) (hpu.trans (hdiv b u))

/-- Use a fixed family of distinct primes above the block length for every
exponent, so the modulus is a power of an exponent-independent base. -/
theorem exists_fixed_base {h : ℕ} (hh : 0 < h) :
    ∃ (p : Fin h → ℕ) (B : ℕ), 1 < B ∧ h < B ∧
      (∀ t, (p t).Prime ∧ h < p t) ∧ Function.Injective p ∧
      (∀ K > 0, ∃ a < B ^ K, ∀ b : ℕ, ∀ t : Fin h,
        p t ^ K ∣ a + B ^ K * b + t.val ∧ ∀ u : Fin h, u ≠ t → ¬ p u ∣ a + B ^ K * b + t.val) ∧
      (∀ q : ℕ, q.Prime → (∀ t, q ≠ p t) → q.Coprime B) := by
  let p (t : Fin h) := Nat.nth Nat.Prime (h + t.val)
  let B := ∏ t : Fin h, p t
  have hp (t : Fin h) : (p t).Prime := Nat.prime_nth_prime _
  have hlarge (t : Fin h) : h < p t := by
    have := Nat.add_two_le_nth_prime (h + t.val)
    exact (by omega : h < h + t.val + 2).trans_le this
  have hinj : Function.Injective p := by
    intro s t he
    have hv := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he
    exact Fin.ext (Nat.add_left_cancel hv)
  refine ⟨p, B, ?_, ?_, fun t => ⟨hp t, hlarge t⟩, hinj, ?_, ?_⟩
  · have hd : p ⟨0, hh⟩ ∣ B := Finset.dvd_prod_of_mem p (Finset.mem_univ _)
    have hpos : 0 < B := Finset.prod_pos (fun t _ => (hp t).pos)
    exact (hp ⟨0, hh⟩).one_lt.trans_le (Nat.le_of_dvd hpos hd)
  · have hd : p ⟨0, hh⟩ ∣ B := Finset.dvd_prod_of_mem p (Finset.mem_univ _)
    have hpos : 0 < B := Finset.prod_pos (fun t _ => (hp t).pos)
    exact (hlarge ⟨0, hh⟩).trans_le (Nat.le_of_dvd hpos hd)
  · intro K hK
    simpa [B, Finset.prod_pow] using exists_prescribed_factors hK p hp hlarge hinj
  · intro q hq hdiff
    exact Nat.Coprime.prod_right (fun t _ => (Nat.coprime_primes hq (hp t)).mpr (hdiff t))

end A331625
