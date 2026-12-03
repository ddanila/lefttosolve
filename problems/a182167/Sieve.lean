import Mathlib

open scoped BigOperators

namespace A182167

theorem residue_prefix_card (N q : ℕ) (residues : Finset ℕ) :
    ((Finset.range N).filter (fun n => n % q ∈ residues)).card ≤
      residues.card * (N / q + 1) := by
  classical
  rw [← Finset.card_range (N / q + 1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun n => (n % q, n / q))
  · intro n hn
    obtain ⟨hl, hm⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_product.mpr ⟨hm, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hl).le))⟩
  · intro a _ b _ hab
    have hr : a % q = b % q := congrArg Prod.fst hab
    have hd : a / q = b / q := congrArg Prod.snd hab
    calc
      a = a % q + q * (a / q) := (Nat.mod_add_div a q).symm
      _ = b % q + q * (b / q) := by rw [hr, hd]
      _ = b := Nat.mod_add_div b q

theorem coprime_prefix_card (N q : ℕ) (hq : 0 < q) :
    ((Finset.range N).filter (fun n => q.Coprime n)).card ≤
      q.totient * (N / q + 1) := by
  rw [Nat.totient_eq_card_coprime]
  refine (Finset.card_le_card ?_).trans (residue_prefix_card N q _)
  intro n hn
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hr, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt n hq), by
      rw [← Nat.coprime_add_iff_left (dvd_mul_right q (n / q)), Nat.mod_add_div]
      exact hc⟩⟩

theorem prime_product_factors (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).primeFactors = P := by
  ext p
  have hn : (∏ q ∈ P, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hp q hq).ne_zero
  rw [Nat.mem_primeFactors_of_ne_zero hn]
  constructor
  · rintro ⟨hprime, hdvd⟩
    obtain ⟨q, hq, hd⟩ := (hprime.prime.dvd_finsetProd_iff id).mp hdvd
    exact (Nat.prime_dvd_prime_iff_eq hprime (hp q hq)).mp hd ▸ hq
  · intro h
    exact ⟨hp p h, Finset.dvd_prod_of_mem id h⟩

theorem avoid_prime_product_card (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ((Finset.range N).filter (fun n => ∀ p ∈ P, ¬p ∣ n)).card ≤
      (∏ p ∈ P, p).totient * (N / (∏ p ∈ P, p) + 1) := by
  classical
  let q := ∏ p ∈ P, p
  have hq : 0 < q := Finset.prod_pos fun p hm => (hp p hm).pos
  have hc : ∀ n : ℕ, (∀ p ∈ P, ¬p ∣ n) ↔ q.Coprime n := by
    intro n
    constructor
    · intro hn
      by_contra hnc
      obtain ⟨p, hprime, hdq, hdn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      exact hn p (prime_product_factors P hp ▸ Nat.mem_primeFactors.mpr
        ⟨hprime, hdq, hq.ne'⟩) hdn
    · intro hn p hm hd
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp p hm, Finset.dvd_prod_of_mem id hm, hd⟩) hn
  simpa only [hc] using coprime_prefix_card N q hq

theorem prime_product_totient_bound (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ((∏ p ∈ P, p).totient : ℝ) ≤
      (∏ p ∈ P, p : ℕ) * Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) := by
  let q : ℕ := ∏ p ∈ P, p
  have h : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
    have hr := Nat.totient_eq_mul_prod_factors q
    rw [prime_product_factors P hp] at hr
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (fun x : ℚ => (x : ℝ)) hr
  change (q.totient : ℝ) ≤ (q : ℝ) * _
  rw [h, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.prod_le_prod
  · intro p hm
    have hpos : (1 : ℝ) ≤ p := by exact_mod_cast (hp p hm).one_lt.le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hpos)
  · intro p _
    simpa [add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-(p : ℝ)⁻¹)

theorem exists_large_prime_reciprocal_sum (cutoff : ℕ) (target : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ cutoff < p) ∧
      target < ∑ p ∈ P, (p : ℝ)⁻¹ := by
  classical
  by_contra! h
  let f : ℕ → ℝ := Set.indicator {p | Nat.Prime p} (fun p => (1 : ℝ) / p)
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (f := f)
    (c := target + ∑ p ∈ Finset.range (cutoff + 1), f p) ?_ ?_
  · intro p
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · intro N
    let P := (Finset.range N).filter (fun p => cutoff < p ∧ p.Prime)
    have hP : ∀ p ∈ P, p.Prime ∧ cutoff < p := by
      intro p hp
      exact (Finset.mem_filter.mp hp).2.symm
    have hsum : ∑ p ∈ P, f p = ∑ p ∈ P, (p : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [f, (hP p hp).1, one_div]
    have hrest : ∑ p ∈ (Finset.range N).filter (fun p => ¬(cutoff < p ∧ p.Prime)), f p ≤
        ∑ p ∈ Finset.range (cutoff + 1), f p := by
      calc
        _ = ∑ p ∈ (Finset.range N).filter (fun p => p ≤ cutoff ∧ p.Prime), f p := by
          simp only [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : p.Prime
          · simp [hp, not_lt]
          · simp [f, hp]
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2.1)
          · intro p _ _
            exact Set.indicator_nonneg (fun _ _ => by positivity) _
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range N)
      (p := fun p => cutoff < p ∧ p.Prime) f
    change (∑ p ∈ P, f p) + _ = _ at hsplit
    rw [← hsplit, hsum]
    exact add_le_add (h P hP) hrest

theorem exists_controlled_prime_reciprocal_sum (cutoff : ℕ) {target : ℝ} (ht : 0 ≤ target) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ cutoff < p) ∧
      target ≤ (∑ p ∈ P, (p : ℝ)⁻¹) ∧ (∑ p ∈ P, (p : ℝ)⁻¹) ≤ target + 1 := by
  classical
  obtain ⟨P, hp, hs⟩ := exists_large_prime_reciprocal_sum cutoff target
  have trim (S : Finset ℕ) (hS : S ⊆ P) (hlarge : target ≤ ∑ p ∈ S, (p : ℝ)⁻¹) :
      ∃ T ⊆ S, target ≤ (∑ p ∈ T, (p : ℝ)⁻¹) ∧
        (∑ p ∈ T, (p : ℝ)⁻¹) ≤ target + 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.rfl, hlarge, by simp; linarith⟩
    | insert p S hn ih =>
      by_cases h : target ≤ ∑ q ∈ S, (q : ℝ)⁻¹
      · obtain ⟨T, hT, hlow, hhigh⟩ := ih
          (Finset.Subset.trans (Finset.subset_insert p S) hS) h
        exact ⟨T, hT.trans (Finset.subset_insert p S), hlow, hhigh⟩
      · refine ⟨insert p S, Finset.Subset.rfl, hlarge, ?_⟩
        rw [Finset.sum_insert hn]
        have hpin : p ∈ P := hS (Finset.mem_insert_self _ _)
        have hple : (1 : ℝ) ≤ p := by exact_mod_cast (hp p hpin).1.one_lt.le
        exact add_le_add (inv_le_one_of_one_le₀ hple) (le_of_not_ge h) |>.trans_eq (add_comm _ _)
  obtain ⟨T, hT, hlow, hhigh⟩ := trim P Finset.Subset.rfl hs.le
  exact ⟨T, fun p h => hp p (hT h), hlow, hhigh⟩

theorem split_prefix_count (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (Q : ℕ → Prop) [DecidablePred Q] (q : ℕ → ℕ) (residues : ℕ → Finset ℕ)
    (hc : ∀ p ∈ P, (residues p).card ≤ 8)
    (hr : ∀ p ∈ P, ∀ n, p ∣ n → Q n → n % q p ∈ residues p) (N : ℕ) :
    ((Finset.range N).filter Q).card ≤
      (∏ p ∈ P, p).totient * (N / (∏ p ∈ P, p) + 1) +
        ∑ p ∈ P, 8 * (N / q p + 1) := by
  classical
  let avoid := (Finset.range N).filter (fun n => ∀ p ∈ P, ¬p ∣ n)
  let hits (p : ℕ) := (Finset.range N).filter (fun n => n % q p ∈ residues p)
  have hsub : (Finset.range N).filter Q ⊆ avoid ∪ P.biUnion hits := by
    intro n hn
    obtain ⟨hl, hQ⟩ := Finset.mem_filter.mp hn
    by_cases h : ∀ p ∈ P, ¬p ∣ n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, h⟩)
    · push Not at h
      obtain ⟨p, hm, hd⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, hm, Finset.mem_filter.mpr ⟨hl, hr p hm n hd hQ⟩⟩)
  calc
    _ ≤ (avoid ∪ P.biUnion hits).card := Finset.card_le_card hsub
    _ ≤ avoid.card + (P.biUnion hits).card := Finset.card_union_le _ _
    _ ≤ _ := add_le_add (avoid_prime_product_card P hp N)
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hm =>
        (residue_prefix_card N (q p) (residues p)).trans (Nat.mul_le_mul_right _ (hc p hm))))

theorem split_prefix_real_bound (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (Q : ℕ → Prop) [DecidablePred Q] (q : ℕ → ℕ) (residues : ℕ → Finset ℕ)
    (hc : ∀ p ∈ P, (residues p).card ≤ 8)
    (hr : ∀ p ∈ P, ∀ n, p ∣ n → Q n → n % q p ∈ residues p) (N : ℕ) :
    (((Finset.range N).filter Q).card : ℝ) ≤
      N * (Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) + ∑ p ∈ P, 8 / (q p : ℝ)) +
        ((∏ p ∈ P, p).totient : ℝ) + 8 * P.card := by
  let d : ℕ := ∏ p ∈ P, p
  have hd : (0 : ℝ) < d := by
    exact_mod_cast (Finset.prod_pos fun p hm => (hp p hm).pos : 0 < d)
  have hcount := split_prefix_count P hp Q q residues hc hr N
  calc
    _ ≤ (d.totient : ℝ) * ((↑(N / d : ℕ) : ℝ) + 1) +
        ∑ p ∈ P, (8 : ℝ) * ((↑(N / q p : ℕ) : ℝ) + 1) := by exact_mod_cast hcount
    _ ≤ (d.totient : ℝ) * ((N : ℝ) / d + 1) +
        ∑ p ∈ P, 8 * ((N : ℝ) / q p + 1) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl)
          (Nat.cast_nonneg _)
      · exact Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl) (by norm_num)
    _ = N * ((d.totient : ℝ) / d + ∑ p ∈ P, 8 / (q p : ℝ)) +
        (d.totient : ℝ) + 8 * P.card := by
      have hs : (∑ p ∈ P, 8 * ((N : ℝ) / q p + 1)) =
          (N : ℝ) * (∑ p ∈ P, 8 / (q p : ℝ)) + 8 * P.card := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.mul_sum, mul_one]
        rw [mul_comm (8 : ℝ) (P.card : ℝ)]
        congr 1
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hs]
      ring
    _ ≤ _ := by
      gcongr
      exact (div_le_iff₀ hd).mpr (by
        rw [mul_comm]
        exact prime_product_totient_bound P hp)

end A182167
