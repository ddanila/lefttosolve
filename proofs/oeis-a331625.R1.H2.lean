import OMAReductions.R_oeis_a331625_R1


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



open Filter

namespace A331625

private theorem dyadic_prime_count :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      (Nat.primeCounting (2 ^ (j + 1)) : ℝ) ≤ C * (2 : ℝ) ^ j / (j + 1) := by
  let c : ℝ := (Real.log 4 + 1) * 2 / Real.log 2
  have hc : 0 < c := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp [c]
    positivity
  have hlim : Tendsto (fun j : ℕ => (2 : ℝ) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  have he := hlim.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp he
  refine ⟨max c (2 * (J + 1 : ℕ)), hc.trans_le (le_max_left _ _), ?_⟩
  intro j
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hjJ : J ≤ j
  · have hh := hJ j hjJ
    have hfloor : ⌊(2 : ℝ) ^ (j + 1)⌋₊ = (2 : ℕ) ^ (j + 1) := by
      exact_mod_cast Nat.floor_natCast ((2 : ℕ) ^ (j + 1))
    rw [hfloor, Real.log_pow, pow_succ, Nat.cast_add, Nat.cast_one] at hh
    calc
      _ ≤ (Real.log 4 + 1) * (2 ^ j * 2) / ((j + 1) * Real.log 2) := hh
      _ = c * 2 ^ j / (j + 1) := by dsimp [c]; field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hp : (Nat.primeCounting (2 ^ (j + 1)) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast (Finset.card_le_card (show Nat.primesLE (2 ^ (j + 1)) ⊆
        Finset.Icc 1 (2 ^ (j + 1)) from fun p hp =>
          Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.le_of_mem_primesLE hp⟩))
          |>.trans_eq (by simp : (Finset.Icc 1 (2 ^ (j + 1) : ℕ)).card = 2 ^ (j + 1))
    refine hp.trans ((le_div_iff₀ hj).mpr ?_)
    rw [pow_succ]
    have hjle : (j : ℝ) + 1 ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 1 ≤ J + 1 by omega)
    calc
      _ ≤ (2 * ((J + 1 : ℕ) : ℝ)) * 2 ^ j := by
        calc
          _ = (2 * ((j : ℝ) + 1)) * 2 ^ j := by ring
          _ ≤ _ := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Summing over the dyadic intervals gives a logarithmic bound in the
exponent of the prime cutoff. -/
theorem sum_inv_primes_dyadic :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ,
      (∑ p ∈ Nat.primesLE (2 ^ J), (p : ℝ)⁻¹) ≤ C * (1 + Real.log J) := by
  obtain ⟨C, hC, hc⟩ := dyadic_prime_count
  refine ⟨C, hC, ?_⟩
  have hs (J : ℕ) : (∑ p ∈ Nat.primesLE (2 ^ J), (p : ℝ)⁻¹) ≤ C * (harmonic J : ℝ) := by
    induction J with
    | zero => simp [harmonic, Nat.primesLE_eq_filter_Icc_two]
    | succ j ih =>
      let S := Nat.primesLE (2 ^ j)
      let T := Nat.primesLE (2 ^ (j + 1))
      have hST : S ⊆ T := Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (by omega))
      have hbin : (∑ p ∈ T \ S, (p : ℝ)⁻¹) ≤ C / (j + 1) := by
        calc
          _ ≤ ∑ _p ∈ T \ S, ((2 : ℝ) ^ j)⁻¹ := by
            apply Finset.sum_le_sum
            intro p hp
            have hh := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
            have hpgt : (2 : ℕ) ^ j < p := by
              by_contra! h
              exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h, hh.2⟩)
            exact inv_anti₀ (by positivity) (by exact_mod_cast hpgt.le)
          _ = ((T \ S).card : ℝ) / (2 : ℝ) ^ j := by simp [div_eq_mul_inv]
          _ ≤ (T.card : ℝ) / (2 : ℝ) ^ j := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast (Finset.card_le_card (show T \ S ⊆ T from Finset.sdiff_subset))
          _ ≤ _ := by
            rw [div_le_iff₀ (by positivity), show T.card = Nat.primeCounting (2 ^ (j + 1))
              from Nat.primesLE_card_eq_primeCounting _, div_mul_eq_mul_div]
            exact hc j
      change ∑ p ∈ T, (p : ℝ)⁻¹ ≤ _
      rw [← Finset.sum_sdiff hST (f := fun p : ℕ => (p : ℝ)⁻¹), harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      calc
        _ ≤ C / (j + 1) + C * (harmonic j : ℝ) := add_le_add hbin ih
        _ = _ := by push_cast; ring
  intro J
  exact (hs J).trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log J) hC.le)

/-- A quadratic upper bound for the indexed primes with a fixed shift.
Only Chebyshev's lower bound on the number of primes is used. -/
theorem nth_prime_le_shifted_square :
    ∃ D : ℕ, ∀ r : ℕ, Nat.nth Nat.Prime r ≤ (r + D + 1) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
    (show 0 < Real.log 2 / 8 by positivity)
  have hn := tendsto_natCast_atTop_atTop.eventually he
  obtain ⟨D, hD⟩ := eventually_atTop.mp hn
  refine ⟨D + 2, fun r => ?_⟩
  let n : ℕ := r + (D + 2) + 1
  have hn2 : 2 ≤ n := by dsimp [n]; omega
  have hDn : D ≤ n := by dsimp [n]; omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hpos : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hl := hD n hDn
  change ‖Real.log (n : ℝ)‖ ≤ (Real.log 2 / 8) * ‖(n : ℝ) ^ (1 : ℝ)‖ at hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg hlogn,
    abs_of_nonneg hpos.le] at hl
  have hlogsq : Real.log ((n : ℝ) ^ 2 + 1) ≤ Real.log 2 + 2 * Real.log n := by
    have hu : (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    apply (Real.log_le_log (by positivity) hu).trans_eq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hbase : 0 < Real.log ((n : ℝ) ^ 2) :=
    Real.log_pos (by nlinarith)
  have hineq : (n : ℝ) ≤ (Nat.primeCounting (n ^ 2) : ℝ) := by
    have hcheb := Chebyshev.pi_ge (n ^ 2)
    push_cast at hcheb
    apply le_trans ((le_div_iff₀ hbase).mpr ?_) hcheb
    rw [Real.log_pow]
    have htwice : (n : ℝ) * (2 * Real.log n) ≤ (n : ℝ) * (2 * (Real.log 2 / 8 * n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by norm_num)) hpos.le
    have hpoly : 0 ≤ (n : ℝ) ^ 2 * Real.log 2 - (n : ℝ) * Real.log 2 - Real.log 2 := by
      have hquad : 0 ≤ (n : ℝ) ^ 2 - n - 1 := by nlinarith
      nlinarith only [mul_nonneg hquad hlog2.le]
    push_cast
    nlinarith only [hlogsq, hl, htwice, hpoly, hlog2]
  have hcount : n ≤ Nat.primeCounting (n ^ 2) := by exact_mod_cast hineq
  change Nat.nth Nat.Prime r ≤ n ^ 2
  by_contra! h
  have hc := Nat.monotone_primeCounting' (show n ^ 2 + 1 ≤ Nat.nth Nat.Prime r by omega)
  rw [← Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting'_nth_eq] at hc
  have hrn : r < n := by dsimp [n]; omega
  omega

/-- The prime indexed by a logarithmic rank, raised to any fixed exponent,
is smaller than K for all sufficiently large K. -/
theorem eventually_prime_separation {C : ℝ} (hC : 0 < C) (q : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ r : ℕ, (r : ℝ) ≤ C * (1 + Real.log K) →
      Nat.nth Nat.Prime r ^ q < K := by
  obtain ⟨D, hD⟩ := nth_prime_le_shifted_square
  let δ : ℝ := 1 / (4 * ((q : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he := (isLittleO_log_rpow_atTop hδ).bound
    (show (0 : ℝ) < 1 / (2 * C) by positivity)
  have he' := tendsto_natCast_atTop_atTop.eventually he
  have hpowlim := (tendsto_rpow_atTop hδ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hconst := hpowlim.eventually (eventually_ge_atTop (2 * (C + (D : ℝ) + 1)))
  filter_upwards [he', hconst, eventually_gt_atTop (1 : ℕ)] with K hl hc hK r hr
  have hK' : (1 : ℝ) < K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hexp : 0 ≤ (K : ℝ) ^ δ := Real.rpow_nonneg hKpos.le _
  have hx : Real.log (K : ℝ) ≤ (1 / (2 * C)) * ((K : ℝ) ^ δ) := by
    change ‖Real.log (K : ℝ)‖ ≤ (1 / (2 * C)) * ‖(K : ℝ) ^ δ‖ at hl
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hK'.le),
      abs_of_nonneg hexp] using hl
  have hcx : C * Real.log (K : ℝ) ≤ ((K : ℝ) ^ δ) / 2 := by
    calc
      _ ≤ C * ((1 / (2 * C)) * ((K : ℝ) ^ δ)) := mul_le_mul_of_nonneg_left hx hC.le
      _ = _ := by field_simp
  have hr' : (r : ℝ) + D + 1 ≤ (K : ℝ) ^ δ := by
    change 2 * (C + (D : ℝ) + 1) ≤ (K : ℝ) ^ δ at hc
    nlinarith only [hr, hc, hcx]
  have hp : (Nat.nth Nat.Prime r : ℝ) ≤ ((r : ℝ) + D + 1) ^ 2 := by exact_mod_cast hD r
  have hδq : δ * (2 * (q : ℝ)) < 1 := by
    dsimp [δ]
    have hden : 0 < 4 * ((q : ℝ) + 1) := by positivity
    rw [one_div, inv_mul_eq_div]
    exact (div_lt_one hden).mpr (by linarith : 2 * (q : ℝ) < 4 * ((q : ℝ) + 1))
  exact_mod_cast (show (Nat.nth Nat.Prime r : ℝ) ^ q < (K : ℝ) from by
    calc
      _ ≤ (((K : ℝ) ^ δ) ^ 2) ^ q :=
        pow_le_pow_left₀ (by positivity) (hp.trans (pow_le_pow_left₀ (by positivity) hr' 2)) q
      _ = (K : ℝ) ^ (δ * (2 * (q : ℝ))) := by
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
        push_cast
        norm_num
      _ < _ := Real.rpow_lt_self_of_one_lt hK' hδq)

end A331625

namespace A331625

/-- All sufficiently large exponents admit a block beyond L in which each
prescribed prime occurs at least K times and has only logarithmically many
larger factors ahead of it. -/
theorem exists_logarithmic_factor_block (h L : ℕ) (hh : 0 < h) :
    ∃ (p : Fin h → ℕ) (C : ℝ), 0 < C ∧
      ∀ K > max L 0, ∃ k > L, ∀ t : Fin h,
        K ≤ (k + t.val).primeFactorsList.count (p t) ∧
        (↑((k + t.val).primeFactorsList.countP (fun q => decide (p t < q))) : ℝ) ≤
          C * (1 + Real.log K) := by
  obtain ⟨p, B, hB, hhB, hp, _hinj, hcrt, hcop⟩ := exists_fixed_base hh
  obtain ⟨A, hA, hprimeSum⟩ := sum_inv_primes_dyadic
  let C : ℝ := 4 + h * (2 * A * (1 + Real.log B) + 4 * B)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB.le)
  refine ⟨p, C, by dsimp [C]; positivity, ?_⟩
  intro K hK
  have hK0 : 0 < K := (le_max_right L 0).trans_lt hK
  have hKL : L < K := (le_max_left L 0).trans_lt hK
  let M := B ^ K
  have hBM : B ≤ M := by
    simpa [M] using Nat.pow_le_pow_right (by omega : 0 < B) (show 1 ≤ K by omega)
  have hM : 2 ≤ M := hB.trans_le hBM
  have hKM : K ≤ M := by
    exact (Nat.le_of_lt (K.lt_two_pow_self)).trans (Nat.pow_le_pow_left (by omega : 2 ≤ B) K)
  have hhM : h < M := hhB.trans_le hBM
  obtain ⟨a, ha, hprescribed⟩ := hcrt K hK0
  let P := (Nat.primesLE M).filter fun r => ∀ t : Fin h, r ≠ p t
  let q (t : ℕ) := if ht : t < h then p ⟨t, ht⟩ else 0
  have hm2 : M ≤ 2 ^ (B * K) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (B.lt_two_pow_self)) K
  have hPs : ∀ r ∈ P, r.Prime ∧ r.Coprime M := by
    intro r hr
    obtain ⟨hrp, he⟩ := Finset.mem_filter.mp hr
    have hprime := Nat.prime_of_mem_primesLE hrp
    exact ⟨hprime, (hcop r hprime he).pow_right K⟩
  have hrows (x : ℕ) (hx : x < M ^ 2) (t : ℕ) (ht : t < h) :
      let n := a + M + t + M * x
      0 < n ∧ n < M ^ 4 ∧ n < 2 ^ (4 * B * K) ∧
        ∀ r ∈ n.primeFactorsList, q t < r → r ≤ M → r ∈ P := by
    dsimp only
    have hmul : M * x < M ^ 3 := by
      simpa [pow_succ, Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < M)
    have hM3 : 3 * M ≤ M ^ 3 := by
      have hh := Nat.mul_le_mul_left M (show 3 ≤ M ^ 2 by nlinarith)
      nlinarith
    have hM4 : 2 * M ^ 3 ≤ M ^ 4 := by
      have hh := Nat.mul_le_mul_right (M ^ 3) hM
      nlinarith
    have haM : a < M := ha
    have hsize : a + M + t + M * x < M ^ 4 := by omega
    refine ⟨by omega, hsize, hsize.trans_le ?_, ?_⟩
    · calc
        M ^ 4 ≤ (2 ^ (B * K)) ^ 4 := Nat.pow_le_pow_left hm2 4
        _ = 2 ^ (4 * B * K) := by rw [← pow_mul]; congr 1; ring
    · intro r hr hgt hrM
      refine Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hrM, Nat.prime_of_mem_primeFactorsList hr⟩, ?_⟩
      intro u he
      subst r
      let v : Fin h := ⟨t, ht⟩
      have huv : u ≠ v := by
        intro h
        subst u
        simp [q, ht, v] at hgt
      have hdvd := Nat.dvd_of_mem_primeFactorsList hr
      have hbad := (hprescribed (x + 1) v).2 u huv
      apply hbad
      convert hdvd using 1
      dsimp [v]
      ring
  obtain ⟨x, hx, hr⟩ := exists_low_factor_counts (a + M) M (M ^ 2) h (4 * B * K) 4 P
    (by positivity) (by omega) q hPs hrows
  have hsum : (∑ r ∈ P, (r : ℝ)⁻¹) ≤ A * (1 + Real.log (B * K : ℕ)) := by
    apply le_trans _ (hprimeSum (B * K))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (Nat.primesLE_mono hm2)) (fun _ _ _ => by positivity)
  have hcard : P.card ≤ M := by
    have hsub : P ⊆ Finset.Icc 1 M := by
      intro r hr
      have hm := Nat.mem_primesLE.mp (Finset.mem_filter.mp hr).1
      exact Finset.mem_Icc.mpr ⟨hm.2.one_le, hm.1⟩
    simpa using Finset.card_le_card hsub
  have herror : (P.card : ℝ) * (4 * B * K : ℕ) / (M ^ 2 : ℕ) ≤ 4 * B := by
    have hMc : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hP' : (P.card : ℝ) ≤ M := by exact_mod_cast hcard
    have hK' : (K : ℝ) ≤ M := by exact_mod_cast hKM
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (M : ℝ) * (4 * B * M) := by gcongr
      _ = _ := by ring
  let k := a + M + M * x
  refine ⟨k, by dsimp [k]; omega, fun t => ?_⟩
  have hdiv := (hprescribed (x + 1) t).1
  have hrowpos : 0 < k + t.val := by dsimp [k]; omega
  have hpval : K ≤ (k + t.val).factorization (p t) := by
    apply (hp t).1.pow_dvd_iff_le_factorization hrowpos.ne' |>.mp
    convert hdiv using 1
    dsimp [k]
    ring
  refine ⟨by simpa only [Nat.primeFactorsList_count_eq] using hpval, ?_⟩
  have hq : q t.val = p t := by simp [q, t.isLt]
  have hn : k + t.val = a + M + t.val + M * x := by dsimp [k]; omega
  rw [hn, ← hq]
  refine (hr t.val t.isLt).trans ?_
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hs : (∑ r ∈ P, (r : ℝ)⁻¹) ≤ A * ((1 + Real.log B) * (1 + Real.log K)) := by
    apply hsum.trans
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    gcongr
    nlinarith [mul_nonneg hlogB hlogK]
  dsimp [C]
  push_cast at herror ⊢
  have hconst : (4 + (h : ℝ) * (2 * (∑ r ∈ P, (r : ℝ)⁻¹) + P.card * (4 * B * K) / (M : ℝ) ^ 2)) ≤
      4 + (h : ℝ) * (2 * (A * ((1 + Real.log B) * (1 + Real.log K))) + 4 * B) := by
    gcongr
  apply hconst.trans
  calc
    _ ≤ 4 * (1 + Real.log K) + (h : ℝ) *
        (2 * (A * ((1 + Real.log B) * (1 + Real.log K))) + 4 * B * (1 + Real.log K)) := by
          apply add_le_add (by linarith) (mul_le_mul_of_nonneg_left _ (by positivity))
          apply add_le_add le_rfl
          exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

end A331625



namespace A331625

private theorem countP_rank (p : ℕ → Bool)
    (hmono : ∀ a b, a ≤ b → p a = true → p b = true)
    (w : List ℕ) (hs : w.Pairwise (· ≥ ·)) (i : ℕ) (hi : i < w.length) :
    p w[i] = true ↔ i < w.countP p := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    by_cases ha : p a = true
    · cases i with
      | zero => simp [ha]
      | succ i =>
        have hi' : i < w.length := by simpa using hi
        simpa [List.countP_cons, ha, Nat.succ_eq_add_one] using ih htail i hi'
    · have hfalse : ∀ b ∈ w, p b = false := by
        intro b hb
        cases h : p b
        · rfl
        · exact False.elim (ha (hmono b a (hhead b hb) h))
      have hc : w.countP p = 0 := List.countP_eq_zero.mpr (fun b hb => by simp [hfalse b hb])
      have hh : p a = false := Bool.eq_false_of_not_eq_true ha
      have hd : p (a :: w)[i] = false := by
        have hm := List.getElem_mem (l := a :: w) hi
        rcases List.mem_cons.mp hm with hm | hm
        · rw [hm, hh]
        · exact hfalse _ hm
      simp [hc, hh, hd]

private theorem countP_le_eq (w : List ℕ) (q : ℕ) :
    w.countP (fun n => decide (q ≤ n)) =
      w.countP (fun n => decide (q < n)) + w.count q := by
  induction w with
  | nil => simp
  | cons n w ih =>
    rcases lt_trichotomy q n with h | rfl | h
    · simp [ih, h, h.le, h.ne.symm]
      omega
    · simp [ih]
      omega
    · simp [ih, not_le.mpr h, not_lt.mpr h.le, h.ne]

/-- Every index inside the block of copies of q has value q. -/
theorem get_eq_of_between_counts (w : List ℕ) (q i : ℕ) (hi : i < w.length)
    (hs : w.Pairwise (· ≥ ·))
    (hlo : w.countP (fun n => decide (q < n)) ≤ i)
    (hhi : i < w.countP (fun n => decide (q < n)) + w.count q) :
    w[i] = q := by
  have hle := (countP_rank (fun n => decide (q ≤ n))
    (fun a b hab ha => decide_eq_true ((of_decide_eq_true ha).trans hab)) w hs i hi).mpr
    (by rwa [countP_le_eq])
  have hlt := (countP_rank (fun n => decide (q < n))
    (fun a b hab ha => decide_eq_true ((of_decide_eq_true ha).trans_le hab)) w hs i hi).mp
  have hq : q ≤ w[i] := of_decide_eq_true hle
  by_contra hn
  exact (not_lt_of_ge hlo) (hlt (decide_eq_true (lt_of_le_of_ne hq (Ne.symm hn))))

/-- The first and last copies of q give the desired pair if their indexed
prime bases satisfy the separation inequality. -/
theorem separated_pair_of_count (n q m : ℕ) (hm : 2 ≤ m)
    (hcopies : m ≤ n.primeFactorsList.count q)
    (hsep :
      let r := n.primeFactorsList.countP (fun p => decide (q < p))
      Nat.nth Nat.Prime r ^ q < Nat.nth Nat.Prime (r + m - 1)) :
    let w := n.primeFactorsList.reverse
    ∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j ∧
      Nat.nth Nat.Prime i ^ w.get i < Nat.nth Nat.Prime j := by
  let w := n.primeFactorsList.reverse
  let r := w.countP (fun p => decide (q < p))
  have hr : r = n.primeFactorsList.countP (fun p => decide (q < p)) := by
    simp [r, w]
  have hwcopies : m ≤ w.count q := by simpa [w] using hcopies
  have hs : w.Pairwise (· ≥ ·) :=
    List.pairwise_reverse.mpr (Nat.primeFactorsList_sorted n).pairwise
  have hlen : r + m ≤ w.length := by
    have hc := List.countP_le_length (l := w) (p := fun p => decide (q ≤ p))
    rw [countP_le_eq] at hc
    exact (Nat.add_le_add_left hwcopies r).trans hc
  let i : Fin w.length := ⟨r, by omega⟩
  let j : Fin w.length := ⟨r + m - 1, by omega⟩
  have hi : w.get i = q :=
    get_eq_of_between_counts w q r i.isLt hs le_rfl (by change r < r + w.count q; omega)
  have hj : w.get j = q :=
    get_eq_of_between_counts w q (r + m - 1) j.isLt hs
      (by change r ≤ r + m - 1; omega) (by change r + m - 1 < r + w.count q; omega)
  refine ⟨i, j, ?_, hi.trans hj.symm, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    change r = r + m - 1 at hv
    omega
  · rw [hi]
    change Nat.nth Nat.Prime r ^ q < Nat.nth Nat.Prime (r + m - 1)
    rw [hr]
    exact hsep

end A331625

open Filter in
theorem OMA.solution : OMA.R_oeis_a331625_R1.H2 := by
  intro h L hh
  obtain ⟨p, C, hC, hblocks⟩ := A331625.exists_logarithmic_factor_block h L hh
  have he : ∀ᶠ K : ℕ in atTop, ∀ t : Fin h, ∀ r : ℕ,
      (r : ℝ) ≤ C * (1 + Real.log K) → Nat.nth Nat.Prime r ^ p t < K :=
    eventually_all.mpr fun t => A331625.eventually_prime_separation hC (p t)
  obtain ⟨K, hlarge, hsep⟩ := (eventually_gt_atTop (max L 2)).and he |>.exists
  obtain ⟨k, hk, hrows⟩ := hblocks K (lt_of_le_of_lt (max_le_max_left _ (by decide)) hlarge)
  refine ⟨k, hk, fun t ht => ?_⟩
  let u : Fin h := ⟨t, ht⟩
  let r := (k + t).primeFactorsList.countP (fun q => decide (p u < q))
  obtain ⟨hcopies, hr⟩ := hrows u
  have hK : 2 ≤ K := (le_max_right L 2).trans hlarge.le
  apply A331625.separated_pair_of_count (k + t) (p u) K hK hcopies
  change Nat.nth Nat.Prime r ^ p u < Nat.nth Nat.Prime (r + K - 1)
  exact (hsep u r hr).trans_le
    ((show K ≤ r + K - 1 + 2 by omega).trans (Nat.add_two_le_nth_prime _))
