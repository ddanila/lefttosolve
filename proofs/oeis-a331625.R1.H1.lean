import OMAReductions.R_oeis_a331625_R1

-- The exponent-merging argument also appears in closed PR #135541.
open scoped BigOperators ArithmeticFunction
open OMA.S_oeis_a331625

private theorem splitPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) {i j : ι} (h : i ≠ j) :
    (∏ k : ι, f k) =
      (∏ k ∈ ((Finset.univ.erase i).erase j), f k) * f j * f i := by
  rw [Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩),
    Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

theorem OMA.solution : OMA.R_oeis_a331625_R1.H1 := by
  classical
  intro n hn
  let w := n.primeFactorsList.reverse
  rintro ⟨i, j, hij, heq, hsep⟩
  change w.get i = w.get j at heq
  let p (k : Fin w.length) := Nat.nth Nat.Prime k
  let q := w.get i
  let counts (k : Fin w.length) := if k = i then q * q else if k = j then 1 else w.get k
  have hp (k : Fin w.length) : (p k).Prime := Nat.prime_nth_prime _
  have hw (k : Fin w.length) : (w.get k).Prime := by
    have hm : w.get k ∈ w := List.get_mem w k
    exact Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hm)
  have hci : counts i = q * q := if_pos rfl
  have hcj : counts j = 1 := by simp [counts, hij.symm]
  have hcount (k : Fin w.length) : 0 < counts k := by
    by_cases hi : k = i
    · subst k
      rw [hci]
      exact Nat.mul_pos (hw i).pos (hw i).pos
    · by_cases hj : k = j
      · subst k
        rw [hcj]
        decide
      · simpa [counts, hi, hj] using (hw k).pos
  let factor (k : Fin w.length) := p k ^ (counts k - 1)
  have hc : (↑(Finset.univ : Finset (Fin w.length)) : Set (Fin w.length)).Pairwise
      (fun a b => (factor a).Coprime (factor b)) := by
    intro a _ b _ hab
    apply Nat.coprime_pow_primes _ _ (hp a) (hp b)
    intro he
    exact hab (Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he))
  have hprodCounts : (∏ k : Fin w.length, counts k) = n := by
    have horig : (∏ k : Fin w.length, w.get k) = n := by
      change (∏ k : Fin w.length, w[k.val]) = n
      rw [Fin.prod_univ_getElem, show w.prod = n.primeFactorsList.prod from List.prod_reverse _,
        Nat.prod_primeFactorsList hn.ne']
    rw [← horig, splitPair counts hij, splitPair w.get hij]
    have hrest : (∏ k ∈ ((Finset.univ.erase i).erase j), counts k) =
        ∏ k ∈ ((Finset.univ.erase i).erase j), w.get k := by
      apply Finset.prod_congr rfl
      intro k hk
      simp only [Finset.mem_erase] at hk
      simp [counts, hk.1, hk.2.1]
    rw [hrest, hci, hcj, ← heq, mul_one, mul_assoc]
  refine ⟨∏ k : Fin w.length, factor k, Finset.prod_pos (fun k _ => pow_pos (hp k).pos _), ?_, ?_⟩
  · rw [← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_prod factor Finset.univ hc, ← hprodCounts]
    apply Finset.prod_congr rfl
    intro k _
    rw [show factor k = p k ^ (counts k - 1) by rfl,
      ArithmeticFunction.sigma_zero_apply_prime_pow (hp k), Nat.sub_add_cancel (hcount k)]
  · change (∏ k : Fin w.length, factor k) < ∏ k : Fin w.length, p k ^ (w.get k - 1)
    rw [splitPair factor hij, splitPair (fun k => p k ^ (w.get k - 1)) hij]
    have hrest : (∏ k ∈ ((Finset.univ.erase i).erase j), factor k) =
        ∏ k ∈ ((Finset.univ.erase i).erase j), p k ^ (w.get k - 1) := by
      apply Finset.prod_congr rfl
      intro k hk
      simp only [Finset.mem_erase] at hk
      simp [factor, counts, hk.1, hk.2.1]
    rw [← hrest, ← heq]
    rw [show factor i = p i ^ (q * q - 1) by rw [show factor i = p i ^ (counts i - 1) by rfl, hci],
      show factor j = 1 by rw [show factor j = p j ^ (counts j - 1) by rfl, hcj]; rfl, mul_one]
    have hq : 1 < q := (hw i).one_lt
    have hexp : q * q - 1 = q * (q - 1) + (q - 1) := by
      have hsum : q * q = q * (q - 1) + q := by
        conv_lhs => congr; skip; rw [← Nat.sub_add_cancel (show 1 ≤ q by omega)]
        rw [Nat.add_mul, one_mul, Nat.mul_comm (q - 1) q]
      omega
    rw [hexp, pow_add, pow_mul]
    have hpow : (p i ^ q) ^ (q - 1) < p j ^ (q - 1) :=
      Nat.pow_lt_pow_left hsep (by omega)
    have hpositive : 0 < (∏ k ∈ ((Finset.univ.erase i).erase j), factor k) * p i ^ (q - 1) :=
      Nat.mul_pos (Finset.prod_pos (fun k _ => pow_pos (hp k).pos _)) (pow_pos (hp i).pos _)
    calc
      _ = ((∏ k ∈ ((Finset.univ.erase i).erase j), factor k) * p i ^ (q - 1)) *
          (p i ^ q) ^ (q - 1) := by ac_rfl
      _ < _ := by
        simpa only [q, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_lt_mul_of_pos_left hpow hpositive
