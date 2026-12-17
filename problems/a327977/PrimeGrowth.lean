import Fiber

open OMA.S_oeis_a327977 OMA.R_oeis_a327977_R1 Function
namespace PrimeGrowth

-- A prime power loses at most one copy of p. If the exponent is
-- divisible by p then the coefficient restores that last copy.
theorem transfer {n p k : ℕ} (hp : p.Prime) (hd : p^k ∣ n)
    (extra : p^(k+1) ∣ n ∨ p ∣ k) : p^k ∣ arithmeticDerivative n := by
  apply Finset.dvd_sum
  intro q hq
  obtain ⟨pq, qn, nz⟩ := Nat.mem_primeFactors.mp hq
  by_cases eq : p = q
  · subst q
    by_cases h : p^(k+1) ∣ n
    · rw [pow_succ'] at h
      exact dvd_mul_of_dvd_right (Nat.dvd_div_of_mul_dvd h) _
    have a := (hp.pow_dvd_iff_le_factorization nz).mp hd
    rw [hp.pow_dvd_iff_le_factorization nz] at h
    have e : n.factorization p = k := by omega
    rw [e]
    have pk : p ∣ k := extra.resolve_left (by rwa [hp.pow_dvd_iff_le_factorization nz])
    obtain ⟨m, hm⟩ := pk
    rw [hm, mul_right_comm, Nat.mul_div_cancel' qn]
    exact dvd_mul_of_dvd_left (hm ▸ hd : p^(p*m) ∣ n) _
  · have cop := ((Nat.coprime_primes hp pq).mpr eq).pow_left k
    apply dvd_mul_of_dvd_right
    apply cop.dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' qn]

theorem cap {n p d : ℕ} (hp : p.Prime) (h : arithmeticDerivative^[d] n = 7) :
    ¬ p^p ∣ n := by
  intro hd
  induction d generalizing n with
  | zero =>
    change n = 7 at h
    subst n
    have e := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp
      (dvd_trans (dvd_pow_self p hp.ne_zero) hd)
    have := hp.two_le
    rcases e with e|e
    · omega
    · subst p
      revert hd
      decide
  | succ d ih =>
    rw [iterate_succ_apply] at h
    exact ih h (transfer hp hd (Or.inr (dvd_refl _)))

theorem first {n p d : ℕ} (hp : p.Prime) (h : arithmeticDerivative^[d] n = 7)
    (hn : p ∣ n) : ∃ m j : ℕ, arithmeticDerivative^[j] m = 7 ∧ p ∣ m ∧ ¬ p^2 ∣ m := by
  induction d generalizing n with
  | zero =>
    change n = 7 at h
    subst n
    have := hp.two_le
    have e := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hn
    have : p = 7 := by omega
    subst p
    exact ⟨7, 0, rfl, hn, by decide⟩
  | succ d ih =>
    by_cases h2 : p^2 ∣ n
    · rw [iterate_succ_apply] at h
      exact ih h (by simpa using transfer (k := 1) hp (by simpa) (Or.inl h2))
    exact ⟨n, d+1, h, hn, h2⟩

def fresh : Prop := ∀ B : ℕ, ∃ p n d : ℕ,
  B < p ∧ p.Prime ∧ arithmeticDerivative^[d] n = 7 ∧ p ∣ n ∧ ¬ p^2 ∣ n

theorem necessary (path : InfinitePath) : fresh := by
  obtain ⟨f, hf, inj, step⟩ := path
  have trace (i : ℕ) : arithmeticDerivative^[i] (f i) = 7 := by
    induction i with
    | zero => exact hf
    | succ i ih => rw [iterate_succ_apply, step, ih]
  intro B
  let bound := ∏ p ∈ Finset.range (B+1), (p+1)^p
  obtain ⟨n, ⟨i, rfl⟩, big⟩ := (Set.infinite_range_of_injective inj).exists_gt bound
  have nz : f i ≠ 0 := by omega
  by_cases large : ∃ p ∈ (f i).primeFactors, B < p
  · obtain ⟨p, mem, gt⟩ := large
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp mem
    obtain ⟨m, j, hj, hm⟩ := first hp (trace i) hd
    exact ⟨p, m, j, gt, hp, hj, hm⟩
  exfalso
  apply big.not_ge
  calc
    f i = _ := Nat.prod_primeFactors_pow_factorization nz
    _ ≤ ∏ p ∈ (f i).primeFactors, (p+1)^p := by
      apply Finset.prod_le_prod' -- compare each prime power
      intro p mem
      have hp := Nat.prime_of_mem_primeFactors mem
      have h := cap hp (trace i)
      rw [hp.pow_dvd_iff_le_factorization nz] at h
      exact (Nat.pow_le_pow_right hp.pos (by omega : (f i).factorization p ≤ p)).trans
        (Nat.pow_le_pow_left (by omega : p ≤ p+1) p)
    _ ≤ bound := by
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · intro p mem
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun h => large ⟨p, mem, h⟩))
      · intros
        exact Nat.one_le_pow _ _ (by omega)

theorem above {n d : ℕ} (h : arithmeticDerivative^[d] n = 7) : 1 < n := by
  by_contra! hle
  have zero : ∀ x : ℕ, x ≤ 1 → arithmeticDerivative x ≤ 1 := by
    intro x hx
    interval_cases x <;> simp [arithmeticDerivative]
  have small : arithmeticDerivative^[d] n ≤ 1 := by
    clear h
    induction d with
    | zero => exact hle
    | succ d ih => rw [iterate_succ_apply']; exact zero _ ih
  omega

theorem bounded (k : ℕ) : ∃ B : ℕ, ∀ n d : ℕ, d ≤ k →
    arithmeticDerivative^[d] n = 7 → n ≤ B := by
  induction k with
  | zero =>
    refine ⟨7, ?_⟩
    intro n d hd h
    obtain rfl : d = 0 := by omega
    exact le_of_eq h
  | succ k ih =>
    obtain ⟨B, hb⟩ := ih
    refine ⟨max 7 (B^2), ?_⟩
    intro n d hd h
    cases d with
    | zero => exact le_trans (le_of_eq h) (le_max_left _ _)
    | succ d =>
      rw [iterate_succ_apply] at h
      exact (OMA.solution n (above h)).trans
        ((Nat.pow_le_pow_left (hb _ d (by omega) h) 2).trans (le_max_right _ _))

theorem sufficient (h : fresh) : H1 := by
  intro k
  obtain ⟨B, hb⟩ := bounded k
  obtain ⟨p, n, d, gt, _, reach, hd, _⟩ := h B
  have hn := Nat.le_of_dvd (by have := above reach; omega : 0 < n) hd
  have hk : k ≤ d := by
    by_contra! lt
    have := hb n d lt.le reach
    omega
  refine ⟨arithmeticDerivative^[d-k] n, ?_⟩
  rw [← iterate_add_apply, Nat.add_sub_of_le hk, reach]

theorem criterion : 0 < pathCount ↔ fresh := by
  constructor
  · intro h
    by_cases ne : Nonempty InfinitePath
    · exact necessary ne.some
    have : IsEmpty InfinitePath := not_nonempty_iff.mp ne
    simp [pathCount] at h
  · exact fun h => OMA.R_oeis_a327977_R1.main (sufficient h) OMA.solution

end PrimeGrowth
#print axioms PrimeGrowth.criterion
