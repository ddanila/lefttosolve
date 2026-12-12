import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite

namespace A394500
open Classical

/-- The representation sought in the tail of A394500. -/
def Representable (n : ℕ) : Prop :=
  ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

/-- For a fixed prime square, finitely many Dirichlet witnesses give one
threshold valid in every reduced residue class. -/
theorem eventual_of_not_dvd {q : ℕ} (hq : q.Prime) :
    ∃ B : ℕ, ∀ n : ℕ, B < n → ¬ q ∣ n → Representable n := by
  classical
  let R := {r : Fin (q ^ 2) // r.val.Coprime (q ^ 2)}
  have ex (r : R) : ∃ p : ℕ, p.Prime ∧ p ≡ r.val.val [MOD q ^ 2] := by
    obtain ⟨p, _, hp, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 0 (pow_ne_zero _ hq.ne_zero) r.property
    exact ⟨p, hp, hmod⟩
  choose p hp hmod using ex
  refine ⟨Finset.univ.sup p, ?_⟩
  intro n hn hnd
  have hc : n.Coprime (q ^ 2) := (hq.coprime_iff_not_dvd.mpr hnd).symm.pow_right _
  let r : R := ⟨⟨n % (q ^ 2), Nat.mod_lt _ (pow_pos hq.pos _)⟩,
    by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hc⟩
  have hpn : p r < n := (Finset.le_sup (f := p) (Finset.mem_univ r)).trans_lt hn
  have he : n ≡ p r [MOD q ^ 2] := (Nat.mod_modEq n (q ^ 2)).symm.trans (hmod r).symm
  have hsq : q ^ 2 ∣ n - p r := by
    apply Nat.modEq_zero_iff_dvd.mp
    simpa using he.sub (Nat.le_of_lt hpn) le_rfl (Nat.ModEq.refl (p r))
  refine ⟨n - p r, p r, Nat.sub_pos_of_lt hpn, ?_, hp r, Nat.sub_add_cancel hpn.le⟩
  intro hs
  exact Nat.squarefree_iff_prime_squarefree.mp hs q hq (by simpa [pow_two] using hsq)

/-- Beyond the threshold, any exception is a multiple of the chosen prime.
Counting up to N gives at most B + floor(N/q) exceptions. -/
theorem count_exceptions {q : ℕ} (hq : q.Prime) :
    ∃ B : ℕ, ∀ N : ℕ,
      ((Finset.range N).filter (fun j => ¬ Representable (j + 1))).card ≤ B + N / q := by
  classical
  obtain ⟨B, hB⟩ := eventual_of_not_dvd hq
  refine ⟨B, fun N => ?_⟩
  let multiples := (Finset.range N).filter (fun j => q ∣ j + 1)
  have hs : (Finset.range N).filter (fun j => ¬ Representable (j + 1)) ⊆
      Finset.range B ∪ multiples := by
    intro j hj
    obtain ⟨hjN, hbad⟩ := Finset.mem_filter.mp hj
    by_cases hjB : j < B
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr hjB))
    · have hqj : q ∣ j + 1 := by
        by_contra hnd
        exact hbad (hB _ (by omega) hnd)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hjN, hqj⟩))
  calc
    _ ≤ (Finset.range B ∪ multiples).card := Finset.card_le_card hs
    _ ≤ (Finset.range B).card + multiples.card := Finset.card_union_le _ _
    _ = B + N / q := by rw [Finset.card_range]; exact congrArg (B + ·) (Nat.card_multiples N q)

/-- The exceptions have natural density zero. -/
theorem exceptions_density_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (((Finset.range N).filter (fun j => ¬ Representable (j + 1))).card : ℝ) <
        ε * (N : ℝ) := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (2 / ε)
  obtain ⟨q, hqQ, hq⟩ := Nat.exists_infinite_primes Q
  obtain ⟨B, hB⟩ := count_exceptions hq
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (B : ℝ) / ε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hqr : (2 : ℝ) / ε < (q : ℝ) := hQ.trans_le (by exact_mod_cast hqQ)
  have hNr : (2 : ℝ) * B / ε < (N : ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hNp : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hNr
  have hsmall : (1 : ℝ) / q < ε / 2 := by
    apply (div_lt_iff₀ hqp).mpr
    have h := (div_lt_iff₀ hε).mp hqr
    linarith
  have hBsmall : (B : ℝ) < ε / 2 * N := by
    have h := (div_lt_iff₀ hε).mp hNr
    linarith
  have hd : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := by
    apply (le_div_iff₀ hqp).mpr
    exact_mod_cast Nat.div_mul_le_self N q
  have hc : (((Finset.range N).filter (fun j => ¬ Representable (j + 1))).card : ℝ) ≤
      (B : ℝ) + ((N / q : ℕ) : ℝ) := by exact_mod_cast hB N
  have hdivsmall : (N : ℝ) / q < ε / 2 * N := by
    simpa [div_eq_mul_inv, mul_comm] using mul_lt_mul_of_pos_right hsmall hNp
  calc
    _ ≤ (B : ℝ) + ((N / q : ℕ) : ℝ) := hc
    _ < ε / 2 * N + ε / 2 * N := add_lt_add hBsmall (hd.trans_lt hdivsmall)
    _ = ε * N := by ring

end A394500
