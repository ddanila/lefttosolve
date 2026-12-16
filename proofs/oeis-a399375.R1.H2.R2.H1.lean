import OMAReductions.R_oeis_a399375_R1_H2_R2

/-! Count the trailing zero run in an accumulator. The oddness
and tree recursion lemmas follow PrimeShiftWork, upstream R1.H1
(blob ed002192bb). -/
namespace PowerRuns
open OMA.S_oeis_a399375 OMA.R_oeis_a399375_R1_H2_R2
theorem shift_odd (n : ℕ) : Odd (A003961 n) := by
  have aux (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) : Odd ((l.map nextPrime).prod) := by
    induction l with
    | nil => simp
    | cons p t ih =>
      have hp := (hl p (by simp)).two_le
      have hq := (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1
      change p + 1 ≤ nextPrime p at hq
      exact ((nextPrime_is_prime p).odd_of_ne_two (by omega)).mul
        (ih (fun q h => hl q (by simp [h])))
  exact aux _ (fun _ h => Nat.prime_of_mem_primeFactorsList h)
private theorem tree_even (k : ℕ) (hk : 0 < k) : A163511 (2*k) = 2*A163511 k := by
  rw [A163511, if_neg (by omega), if_pos (by omega), show 2*k/2 = k by omega]

private theorem tree_odd (k : ℕ) (hk : 0 < k) : A163511 (2*k+1) = A003961 (A163511 k) := by
  rw [A163511, if_neg (by omega), if_neg (by omega), show (2*k+1)/2 = k by omega]

private theorem split_power {a b d u : ℕ} (hd : 0 < d) (hb : Odd b)
    (h : 2^a*b = u^d) : d ∣ a ∧ ∃ v : ℕ, b = v^d := by
  have bp : 0 < b := by obtain ⟨j,hj⟩ := hb; omega
  have hv := congrArg (fun z : ℕ => z.factorization 2) h
  have hn : ¬ 2 ∣ b := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hb
  simp only [Nat.factorization_mul (by positivity : 2^a ≠ (0:ℕ)) bp.ne',
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hn,
    mul_one,add_zero] at hv
  refine ⟨⟨_,hv⟩,?_⟩
  let c := u.factorization 2
  have he : 2^a = (2^c)^d := by rw [hv,Nat.mul_comm d, pow_mul]
  have hg : (2^c)^d ∣ u^d := by rw [← he,← h]; exact dvd_mul_right _ _
  obtain ⟨v,hv'⟩ := (Nat.pow_dvd_pow_iff hd.ne').mp hg
  refine ⟨v,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a) ?_⟩
  rw [h,hv',mul_pow,← he]

private theorem compress {d m : ℕ} (hd : 0 < d) (hm : 2^d ≡ 1 [MOD m])
    (k : ℕ) (hk : 0 < k) (a : ℕ) (hp : ∃ u : ℕ, 2^a*A163511 k = u^d) :
    ∃ r : ℕ, 2*(2^a*k+1) ≡ 3*2^r [MOD m] := by
  have unit (j : ℕ) (hj : d ∣ j) : 2^j ≡ 1 [MOD m] := by
    obtain ⟨l,rfl⟩ := hj
    rw [pow_mul]
    simpa using hm.pow l
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    obtain ⟨u,hu⟩ := hp
    by_cases h1 : k = 1
    · subst k
      have e : 2^(a+1)*1 = u^d := by simpa [A163511,pow_succ] using hu
      have ha := unit _ (split_power hd odd_one e).1
      refine ⟨0,?_⟩
      rw [show 2*(2^a*1+1) = 2^(a+1)+2 by ring]
      simpa using ha.add_right 2
    rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [← two_mul] at hj
      subst k
      rw [tree_even j (by omega),← mul_assoc,← pow_succ] at hu
      rw [← mul_assoc,← pow_succ]
      exact ih j (by omega) (by omega) _ ⟨u,hu⟩
    · subst k
      rw [tree_odd j (by omega)] at hu
      obtain ⟨ha,hp⟩ := split_power hd (shift_odd _) hu
      have ht := (shift_power (tree_pos j)).mp hp
      obtain ⟨r,hr⟩ := ih j (by omega) (by omega) 0 (by simpa using ht)
      simp only [pow_zero,one_mul] at hr
      refine ⟨r+1,?_⟩
      have eq := (((unit _ ha).mul_right (2*j+1)).add_right 1).mul_left 2
      refine eq.trans ?_
      rw [show 2*(1*(2*j+1)+1) = 2*(j+1)*2 by ring,pow_succ,← mul_assoc]
      exact hr.mul_right 2

end PowerRuns

theorem OMA.solution : OMA.R_oeis_a399375_R1_H2_R2.H1 := by
  intro k d m hk hd hm h
  obtain ⟨r,hr⟩ := PowerRuns.compress hd hm k hk 0 (by simpa using h)
  simp only [pow_zero,one_mul] at hr
  refine ⟨r%d,Nat.mod_lt _ hd,hr.trans ?_⟩
  apply Nat.ModEq.mul_left
  conv_lhs => rw [← Nat.mod_add_div r d,pow_add,pow_mul]
  simpa using (hm.pow (r/d)).mul_left (2^(r%d))
