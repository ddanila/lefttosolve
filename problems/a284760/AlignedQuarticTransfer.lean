import QuarticPairing

namespace OMA.A284760

open Finset

/-- An aligned squarefree divisor inherits quartic vanishing even
when the original input has repeated prime factors. -/
theorem quartic_zero_of_aligned_squarefree_dvd (n d : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hd : 7 ≤ d) (hdn : d ∣ n) (hs : Squarefree d)
    (halign : ∀ p : ℕ, p.Prime → p ∣ d →
      n ≡ d [MOD (p ^ (2 * d.factorization p)).totient])
    (hzero : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    d ^ 4 ∣ ∑ i ∈ Ico 1 d, i ^ (d - 2) := by
  apply (quartic_zero_iff_squarefree_bernoulli_tests d hd (ho.of_dvd_nat hdn) hs).mpr
  intro p hp hpd
  let : Fact p.Prime := ⟨hp⟩
  have hpn := hpd.trans hdn
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hzero).2 p hp hpn).1
  have hmod := (squarefree_alignment_iff n d (by omega) hs hdn).mp halign p hp hpd
  have hsub := hmod.sub (by omega : 3 ≤ n) (by omega : 3 ≤ d) (Nat.ModEq.refl 3)
  change (n - 3) % (p - 1) = (d - 3) % (p - 1) at hsub
  exact ⟨h5, hsub ▸ quartic_zero_bernoulli_combo_index n p hn ho h5 hpn hzero⟩

/-- In a counterexample minimal among its odd divisors, no proper
squarefree divisor can be aligned. -/
theorem no_aligned_squarefree_proper_divisor_of_minimal_quartic_zero (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hzero : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2))
    (hmin : ∀ d : ℕ, 7 ≤ d → d ∣ n → d < n →
      ¬ d ^ 4 ∣ ∑ i ∈ Ico 1 d, i ^ (d - 2))
    (d : ℕ) (hd : 1 < d) (hdn : d ∣ n) (hlt : d < n) (hs : Squarefree d) :
    ¬ ∀ p : ℕ, p.Prime → p ∣ d →
      n ≡ d [MOD (p ^ (2 * d.factorization p)).totient] := by
  intro halign
  have hd7 : 7 ≤ d := by
    by_contra! h
    obtain ⟨j, hj⟩ := ho.of_dvd_nat hdn
    have hc : d = 3 ∨ d = 5 := by omega
    rcases hc with rfl | rfl
    · have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hzero).2
        3 (by decide) hdn).1
      omega
    · have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hzero).2
        5 (by decide) hdn).1
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      have h := quartic_zero_bernoulli_combo_index n 5 hn ho h5 hdn hzero
      have hk := (Nat.mod_lt (n - 3) (by decide : 0 < 5 - 1))
      exact (by omega : ¬ 4 ≤ (n - 3) % (5 - 1)) h.1
  exact hmin d hd7 hdn hlt
    (quartic_zero_of_aligned_squarefree_dvd n d hn ho hd7 hdn hs halign hzero)

end OMA.A284760
