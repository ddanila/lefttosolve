import Mathlib

namespace A331625

private theorem quotient_injective_on_hits {a m d : ℕ} (hd : 0 < d)
    (hcop : d.Coprime m) {x y : ℕ} (hx : d ∣ a + m * x) (hy : d ∣ a + m * y)
    (hq : x / d = y / d) : x = y := by
  wlog hxy : x ≤ y
  · exact (this hd hcop hy hx hq.symm (by omega)).symm
  have hdvd : d ∣ m * (y - x) := by
    have h := Nat.dvd_sub hy hx
    rwa [Nat.add_sub_add_left, ← Nat.mul_sub] at h
  have hdvd' : d ∣ y - x := hcop.dvd_of_dvd_mul_left hdvd
  have hremx := Nat.mod_add_div x d
  have hremy := Nat.mod_add_div y d
  rw [← hq] at hremy
  have hlt : y - x < d := by
    have := Nat.mod_lt y hd
    omega
  have hz := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
  omega

/-- A modulus coprime to the step hits at most one position per full
interval of its length. -/
theorem progression_hits_le (a m d length : ℕ) (hd : 0 < d) (hcop : d.Coprime m) :
    ((Finset.range length).filter (fun x => d ∣ a + m * x)).card ≤ length / d + 1 := by
  rw [← Finset.card_range (length / d + 1)]
  refine Finset.card_le_card_of_injOn (fun x : ℕ => x / d) ?_ ?_
  · intro x hx
    have hxl := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxl.le))
  · intro x hx y hy hq
    exact quotient_injective_on_hits hd hcop (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 hq

/-- There is a common position where the total number of hits over all
offsets and moduli is at most the sum of their individual average bounds. -/
theorem exists_low_progression_hits (a m length offsets : ℕ) {ι : Type*} (D : Finset ι) (modulus : ι → ℕ)
    (hlen : 0 < length) (hD : ∀ d ∈ D, 0 < modulus d ∧ (modulus d).Coprime m) :
    ∃ x < length,
      length * (∑ t ∈ Finset.range offsets, ((D.filter fun d => modulus d ∣ a + t + m * x).card)) ≤
        offsets * ∑ d ∈ D, (length / modulus d + 1) := by
  let hits (x : ℕ) := ∑ t ∈ Finset.range offsets,
    (D.filter fun d => modulus d ∣ a + t + m * x).card
  let bound := offsets * ∑ d ∈ D, (length / modulus d + 1)
  have ht : ∑ x ∈ Finset.range length, hits x ≤ bound := by
    calc
      _ = ∑ x ∈ Finset.range length, ∑ t ∈ Finset.range offsets,
          ∑ d ∈ D, if modulus d ∣ a + t + m * x then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        unfold hits
        apply Finset.sum_congr rfl
        intro t _
        exact (Finset.sum_boole (R := ℕ) (fun d => modulus d ∣ a + t + m * x) D).symm
      _ = ∑ t ∈ Finset.range offsets, ∑ d ∈ D,
          ((Finset.range length).filter (fun x => modulus d ∣ a + t + m * x)).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        exact Finset.sum_boole (R := ℕ) (fun x => modulus d ∣ a + t + m * x) _
      _ ≤ bound := by
        have hconst : (∑ _t ∈ Finset.range offsets, ∑ d ∈ D, (length / modulus d + 1)) = bound := by
          simp [bound]
        rw [← hconst]
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro d hd
        exact progression_hits_le (a + t) m (modulus d) length (hD d hd).1 (hD d hd).2
  have ht' : ∑ x ∈ Finset.range length, length * hits x ≤
      ∑ _x ∈ Finset.range length, bound := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact Nat.mul_le_mul_left _ ht
  obtain ⟨x, hx, hb⟩ := Finset.exists_le_of_sum_le
    ⟨0, Finset.mem_range.mpr hlen⟩ ht'
  exact ⟨x, Finset.mem_range.mp hx, hb⟩

/-- The expected hit count is bounded by the reciprocal sum plus the total
rounding error. The same choice of position works for the combined offsets. -/
theorem exists_low_progression_hits_real (a m length offsets : ℕ) {ι : Type*} (D : Finset ι) (modulus : ι → ℕ)
    (hlen : 0 < length) (hD : ∀ d ∈ D, 0 < modulus d ∧ (modulus d).Coprime m) :
    ∃ x < length,
      (↑(∑ t ∈ Finset.range offsets, ((D.filter fun d => modulus d ∣ a + t + m * x).card)) : ℝ) ≤
        offsets * ((∑ d ∈ D, (modulus d : ℝ)⁻¹) + D.card / (length : ℝ)) := by
  obtain ⟨x, hx, ht⟩ := exists_low_progression_hits a m length offsets D modulus hlen hD
  refine ⟨x, hx, ?_⟩
  have hh : (length : ℝ) *
      (↑(∑ t ∈ Finset.range offsets, ((D.filter fun d => modulus d ∣ a + t + m * x).card)) : ℝ) ≤
        offsets * ∑ d ∈ D, (((length / modulus d : ℕ) : ℝ) + 1) := by
    exact_mod_cast ht
  have hs : (∑ d ∈ D, (((length / modulus d : ℕ) : ℝ) + 1)) ≤
      (length : ℝ) * (∑ d ∈ D, (modulus d : ℝ)⁻¹) + D.card := by
    calc
      _ ≤ ∑ d ∈ D, ((length : ℝ) * (modulus d : ℝ)⁻¹ + 1) := by
        apply Finset.sum_le_sum
        intro d _
        rw [← div_eq_mul_inv]
        exact add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
  have hb : (0 : ℝ) < length := by exact_mod_cast hlen
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ offsets * ∑ d ∈ D, (((length / modulus d : ℕ) : ℝ) + 1) := hh
    _ ≤ offsets * ((length : ℝ) * (∑ d ∈ D, (modulus d : ℝ)⁻¹) + D.card) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [mul_left_comm (length : ℝ) (offsets : ℝ), mul_add (length : ℝ),
        mul_div_cancel₀ _ (ne_of_gt hb)]

private theorem pow_countP_le_prod (M : ℕ) (w : List ℕ) (hw : ∀ p ∈ w, 0 < p) :
    M ^ w.countP (fun p => decide (M < p)) ≤ w.prod := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have hp := hw p (by simp)
    have ht := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    by_cases h : M < p
    · simp only [List.countP_cons, h, decide_true, if_true, List.prod_cons]
      rw [pow_succ, Nat.mul_comm p]
      exact Nat.mul_le_mul ht h.le
    · simp only [List.countP_cons, h, decide_false, Bool.false_eq_true, if_false, List.prod_cons]
      exact ht.trans (by
        conv_lhs => rw [← one_mul w.prod]
        exact Nat.mul_le_mul_right _ hp)

theorem large_factors_lt {n M b : ℕ} (hn : 0 < n) (hM : 0 < M) (hsize : n < M ^ b) :
    n.primeFactorsList.countP (fun p => decide (M < p)) < b := by
  have hp := pow_countP_le_prod M n.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
  rw [Nat.prod_primeFactorsList hn.ne'] at hp
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hM h).trans hp)) hsize

/-- Each occurrence of a prime in P is counted once by the corresponding
exponent of a dividing prime power. -/
theorem sum_factorization_eq_hits (n E : ℕ) (P : Finset ℕ) (hn : 0 < n)
    (hsize : n < 2 ^ E) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, n.factorization p) =
      ((P ×ˢ Finset.Ico 1 E).filter fun pk => pk.1 ^ pk.2 ∣ n).card := by
  calc
    _ = ∑ pk ∈ P ×ˢ Finset.Ico 1 E, if pk.1 ^ pk.2 ∣ n then 1 else 0 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro p hp
      rw [show (∑ k ∈ Finset.Ico 1 E, if p ^ k ∣ n then 1 else 0) = _ from
        Finset.sum_boole (R := ℕ) (fun k => p ^ k ∣ n) _]
      exact Nat.factorization_eq_card_pow_dvd_of_lt (hP p hp) hn
        (hsize.trans_le (Nat.pow_le_pow_left (hP p hp).two_le E))
    _ = _ := Finset.sum_boole (R := ℕ) (fun pk : ℕ × ℕ => pk.1 ^ pk.2 ∣ n) _

/-- The factor list count is bounded by the large factors and the total
multiplicities of a set containing every intervening prime factor. -/
theorem count_larger_le (n q M : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ n.primeFactorsList, q < p → p ≤ M → p ∈ P) :
    n.primeFactorsList.countP (fun p => decide (q < p)) ≤
      n.primeFactorsList.countP (fun p => decide (M < p)) + ∑ p ∈ P, n.factorization p := by
  rw [← Finset.sum_filter_count_eq_countP (fun p => q < p), ← Finset.sum_filter_count_eq_countP (fun p => M < p)]
  simp only [Nat.primeFactorsList_count_eq]
  have hsub : n.primeFactorsList.toFinset.filter (fun p => q < p) ⊆
      n.primeFactorsList.toFinset.filter (fun p => M < p) ∪ P := by
    intro p hp
    obtain ⟨hm, hq⟩ := Finset.mem_filter.mp hp
    by_cases h : M < p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h⟩)
    · exact Finset.mem_union_right _ (hP p (List.mem_toFinset.mp hm) hq (by omega))
  apply (Finset.sum_le_sum_of_subset hsub).trans
  let S := n.primeFactorsList.toFinset.filter (fun p => M < p)
  change (∑ p ∈ S ∪ P, n.factorization p) ≤ (∑ p ∈ S, n.factorization p) + ∑ p ∈ P, n.factorization p
  rw [← Finset.sum_union_inter (s₁ := S) (s₂ := P)]
  exact Nat.le_add_right _ _

private theorem geometric_positive_exponents_le {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2)
    (E : ℕ) : (∑ k ∈ Finset.Ico 1 E, x ^ k) ≤ 2 * x := by
  by_cases hE : E = 0
  · subst E
    simp [hx]
  have hstrong (j : ℕ) : (∑ k ∈ Finset.Ico 1 (j + 1), x ^ k) ≤ 2 * x - 2 * x ^ (j + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]
      rw [show x ^ (j + 1 + 1) = x ^ (j + 1) * x from pow_succ _ _]
      have hpow : 0 ≤ x ^ (j + 1) := pow_nonneg hx _
      have hmul := mul_nonneg (show 0 ≤ 1 - 2 * x by linarith) hpow
      linarith only [ih, hmul]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hE
  exact (hstrong j).trans (sub_le_self _ (by positivity))

/-- The arithmetic-progression average bounds the larger-prime multiplicity
in every row at one common position. Primes above M are handled by row size,
and the remaining primes by their dividing prime powers. -/
theorem exists_low_factor_counts (a M length offsets E b : ℕ) (P : Finset ℕ)
    (hlen : 0 < length) (hM : 0 < M) (q : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime M)
    (hrows : ∀ x < length, ∀ t < offsets,
      let n := a + t + M * x
      0 < n ∧ n < M ^ b ∧ n < 2 ^ E ∧
        ∀ p ∈ n.primeFactorsList, q t < p → p ≤ M → p ∈ P) :
    ∃ x < length, ∀ t < offsets,
      (↑((a + t + M * x).primeFactorsList.countP (fun p => decide (q t < p))) : ℝ) ≤
        b + offsets * (2 * (∑ p ∈ P, (p : ℝ)⁻¹) + P.card * E / (length : ℝ)) := by
  let D := P ×ˢ Finset.Ico 1 E
  let modulus (pk : ℕ × ℕ) := pk.1 ^ pk.2
  have hD : ∀ d ∈ D, 0 < modulus d ∧ (modulus d).Coprime M := by
    intro d hd
    have hp := hP d.1 (Finset.mem_product.mp hd).1
    exact ⟨pow_pos hp.1.pos _, hp.2.pow_left _⟩
  obtain ⟨x, hx, havg⟩ := exists_low_progression_hits_real a M length offsets D modulus hlen hD
  have hrec : ∑ d ∈ D, (modulus d : ℝ)⁻¹ ≤ 2 * ∑ p ∈ P, (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    dsimp [D]
    rw [Finset.sum_product]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    simp only [modulus, Nat.cast_pow, ← inv_pow]
    have hpp : (0 : ℝ) < p := by linarith
    have hhalf : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
    exact geometric_positive_exponents_le (inv_nonneg.mpr hpp.le) hhalf E
  have hcard : D.card ≤ P.card * E := by
    simp only [D, Finset.card_product, Nat.card_Ico]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  refine ⟨x, hx, fun t ht => ?_⟩
  obtain ⟨hn, hbig, hsmall, hcover⟩ := hrows x hx t ht
  have hl := count_larger_le (a + t + M * x) (q t) M P hcover
  have hlarge := large_factors_lt hn hM hbig
  have hm := sum_factorization_eq_hits _ E P hn hsmall (fun p hp => (hP p hp).1)
  have hsingle : (∑ p ∈ P, (a + t + M * x).factorization p) ≤
      ∑ u ∈ Finset.range offsets, ((D.filter fun d => modulus d ∣ a + u + M * x).card) := by
    rw [hm]
    exact Finset.single_le_sum (f := fun u => (D.filter fun d => modulus d ∣ a + u + M * x).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
  have hl' : (↑((a + t + M * x).primeFactorsList.countP (fun p => decide (q t < p))) : ℝ) ≤
      (b : ℝ) + ↑(∑ u ∈ Finset.range offsets, ((D.filter fun d => modulus d ∣ a + u + M * x).card)) := by
    exact_mod_cast hl.trans (Nat.add_le_add hlarge.le hsingle)
  apply hl'.trans
  gcongr
  exact havg.trans (by
    gcongr
    exact_mod_cast hcard)

end A331625
