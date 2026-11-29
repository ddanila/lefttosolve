import SplitCorrections

open Finset PowerSeries

namespace A389392

/-- The coefficient at a positive multiple of the weight is one. -/
noncomputable def positiveSeries (R : Type*) [Semiring R] (w : ℕ) : PowerSeries R := by
  classical
  exact PowerSeries.mk fun n => if ∃ k : ℕ, 0 < k ∧ w * k = n then 1 else 0

theorem coeff_positiveSeries {R : Type*} [Semiring R] (w n : ℕ)
    [Decidable (∃ k : ℕ, 0 < k ∧ w * k = n)] :
    coeff n (positiveSeries R w) = if ∃ k : ℕ, 0 < k ∧ w * k = n then 1 else 0 := by
  unfold positiveSeries
  rw [coeff_mk]
  congr

theorem positiveSeries_mul_denominator {R : Type*} [CommRing R] {w : ℕ} (hw : 0 < w) :
    positiveSeries R w * (1 - X ^ w) = X ^ w := by
  classical
  have hshift (n : ℕ) (hn : w ≤ n) :
      (∃ k : ℕ, 0 < k ∧ w * k = n - w) ↔
        (∃ k : ℕ, 1 < k ∧ w * k = n) := by
    constructor
    · rintro ⟨k, hk, he⟩
      exact ⟨k + 1, by omega, by rw [Nat.mul_succ]; omega⟩
    · rintro ⟨k, hk, he⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [Nat.mul_succ] at he
      exact ⟨i, by omega, by omega⟩
  ext n
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_positiveSeries, coeff_X_pow]
  by_cases h : n = w
  · subst n
    have hpos : ∃ k : ℕ, 0 < k ∧ w * k = w := ⟨1, by decide, by simp⟩
    have hz : ¬ ∃ k : ℕ, 0 < k ∧ w * k = 0 := by
      rintro ⟨k, hk, he⟩
      exact (Nat.ne_of_gt (Nat.mul_pos hw hk)) he
    rw [if_pos hpos, if_pos (le_refl w), Nat.sub_self, if_neg hz, if_pos rfl, sub_zero]
  · by_cases hn : w ≤ n
    · rw [if_pos hn, hshift n hn, if_neg h]
      have he : (∃ k : ℕ, 0 < k ∧ w * k = n) ↔ (∃ k : ℕ, 1 < k ∧ w * k = n) := by
        constructor
        · rintro ⟨k, hk, he⟩
          refine ⟨k, ?_, he⟩
          by_contra! hle
          have hk1 : k = 1 := by omega
          subst k
          exact h (by simpa using he.symm)
        · rintro ⟨k, hk, he⟩
          exact ⟨k, by omega, he⟩
      simp [he]
    · have hp : ¬ ∃ k : ℕ, 0 < k ∧ w * k = n := by
        rintro ⟨k, hk, he⟩
        exact hn (he ▸ Nat.le_mul_of_pos_right w hk)
      simp [hn, hp, h]

attribute [local instance] Classical.propDecidable

private theorem weightedPairs_image {u v n : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (weightedPairs u v n).image (fun (a, b) => (u * a, v * b)) =
      (antidiagonal n).filter (fun (i, j) =>
        (∃ a : ℕ, 0 < a ∧ u * a = i) ∧ (∃ b : ℕ, 0 < b ∧ v * b = j)) := by
  classical
  ext ⟨i, j⟩
  simp only [mem_image, mem_filter, mem_antidiagonal]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    obtain ⟨ha, hb, hn⟩ := (mem_weightedPairs hu hv).mp hab
    simp only [Prod.mk.injEq] at he
    exact ⟨by omega, ⟨a, ha, he.1⟩, ⟨b, hb, he.2⟩⟩
  · rintro ⟨hn, ⟨a, ha, hi⟩, ⟨b, hb, hj⟩⟩
    exact ⟨(a, b), (mem_weightedPairs hu hv).mpr ⟨ha, hb, by omega⟩, Prod.ext hi hj⟩

/-- Multiplying two positive geometric series counts the weighted pairs. -/
theorem weightedPairs_series (R : Type*) [CommSemiring R] {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    PowerSeries.mk (fun n => ((weightedPairs u v n).card : R)) =
      positiveSeries R u * positiveSeries R v := by
  classical
  have hinj : Function.Injective (fun p : ℕ × ℕ => (u * p.1, v * p.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left hu h.1, Nat.eq_of_mul_eq_mul_left hv h.2⟩
  ext n
  rw [coeff_mk, coeff_mul, ← card_image_of_injective (weightedPairs u v n) hinj,
    weightedPairs_image hu hv]
  have card_as_sum (S : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop) [DecidablePred P] :
      ((S.filter P).card : R) = ∑ p ∈ S, if P p then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  refine (card_as_sum _ _).trans ?_
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  simp only [coeff_positiveSeries]
  split_ifs <;> simp_all

theorem equalSplitLengths_series (R : Type*) [Semiring R] :
    PowerSeries.mk (fun n => ((equalSplitLengths n).card : R)) = positiveSeries R 4 := by
  classical
  ext n
  rw [coeff_mk, coeff_positiveSeries]
  split_ifs with h
  · obtain ⟨a, ha, hn⟩ := h
    have he : equalSplitLengths n = {a} := by
      ext b
      simp only [equalSplitLengths, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    simp [he]
  · have he : equalSplitLengths n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      simp only [equalSplitLengths, Finset.mem_filter, Finset.mem_range] at hb
      exact h ⟨b, hb.2.1, hb.2.2⟩
    simp [he]

theorem equalInnerLengths_series (R : Type*) [CommSemiring R] :
    PowerSeries.mk (fun n => ((equalInnerLengths n).card : R)) =
      positiveSeries R 3 * positiveSeries R 1 := by
  have he (n : ℕ) : equalInnerLengths n = weightedPairs 3 1 n := by
    simp [equalInnerLengths, weightedPairs]
  simpa only [he] using (weightedPairs_series R (u := 3) (v := 1) (by decide) (by decide))

private def pairSums (p : FourLengths) : ℕ × ℕ :=
  (p.1 + p.2.1, p.2.2.1 + p.2.2.2)

private def joinPairs (p : (ℕ × ℕ) × (ℕ × ℕ)) : FourLengths :=
  (p.1.1, p.1.2, p.2.1, p.2.2)

private theorem joinPairs_injective : Function.Injective joinPairs := by
  rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨e, f⟩, g, h⟩ he
  simpa [joinPairs, Prod.mk.injEq, and_assoc] using he

private theorem pairSums_fiber {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal n) :
    ((positiveLengths n).filter fun q => pairSums q = p).card =
      (weightedPairs 1 1 p.1).card * (weightedPairs 1 1 p.2).card := by
  obtain ⟨i, j⟩ := p
  have hij := mem_antidiagonal.mp hp
  have he : ((positiveLengths n).filter fun q => pairSums q = (i, j)) =
      ((weightedPairs 1 1 i) ×ˢ (weightedPairs 1 1 j)).image joinPairs := by
    ext ⟨a, b, c, d⟩
    simp only [mem_filter, mem_positiveLengths, pairSums, mem_image, mem_product,
      Prod.mk.injEq, Prod.exists, joinPairs, mem_weightedPairs Nat.one_pos Nat.one_pos, one_mul]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd, _⟩, hi, hj⟩
      exact ⟨a, b, c, d, ⟨⟨ha, hb, hi⟩, hc, hd, hj⟩, rfl, rfl, rfl, rfl⟩
    · rintro ⟨_, _, _, _, ⟨⟨ha, hb, hi⟩, hc, hd, hj⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨ha, hb, hc, hd, by simp at hij; omega⟩, hi, hj⟩
  rw [he, card_image_of_injective _ joinPairs_injective, card_product]

theorem positiveLengths_series (R : Type*) [CommSemiring R] :
    PowerSeries.mk (fun n => ((positiveLengths n).card : R)) = positiveSeries R 1 ^ 4 := by
  classical
  have hpair : PowerSeries.mk (fun n => ((weightedPairs 1 1 n).card : R)) =
      positiveSeries R 1 * positiveSeries R 1 :=
    weightedPairs_series R Nat.one_pos Nat.one_pos
  rw [show positiveSeries R 1 ^ 4 = (positiveSeries R 1 * positiveSeries R 1) *
      (positiveSeries R 1 * positiveSeries R 1) by ring, ← hpair]
  ext n
  rw [coeff_mk, coeff_mul]
  have hm : Set.MapsTo pairSums ↑(positiveLengths n) ↑(antidiagonal n) := by
    rintro ⟨a, b, c, d⟩ hp
    have hn := (mem_positiveLengths.mp hp).2.2.2.2
    apply mem_antidiagonal.mpr
    dsimp [pairSums]
    omega
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  rw [pairSums_fiber hp, Nat.cast_mul, coeff_mk, coeff_mk]

noncomputable def fullSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n => ((fullShapeSets n).card : R)

noncomputable def splitSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n => ((splitShapeSets n).card : R)

theorem fullSeries_count (R : Type*) [CommSemiring R] :
    3 * fullSeries R + positiveSeries R 3 * positiveSeries R 1 = positiveSeries R 1 ^ 4 := by
  rw [← equalInnerLengths_series, ← positiveLengths_series]
  ext n
  simp only [map_add, coeff_mk, fullSeries]
  rw [show (3 : PowerSeries R) = C (3 : R) from (map_natCast (C : R →+* PowerSeries R) 3).symm, coeff_C_mul, coeff_mk]
  simpa using congrArg (fun m : ℕ => (m : R)) (full_lengths_count n).symm

theorem splitSeries_count (R : Type*) [CommSemiring R] :
    positiveSeries R 1 ^ 4 + positiveSeries R 4 =
      splitSeries R + positiveSeries R 3 * positiveSeries R 2 +
        positiveSeries R 3 * positiveSeries R 1 + positiveSeries R 1 * positiveSeries R 3 +
        positiveSeries R 2 * positiveSeries R 3 + positiveSeries R 3 * positiveSeries R 3 +
        positiveSeries R 4 * positiveSeries R 2 := by
  have hp (u v : ℕ) (hu : 0 < u) (hv : 0 < v) := weightedPairs_series R hu hv
  rw [← positiveLengths_series,
    ← hp 3 2 (by decide) (by decide), ← hp 3 1 (by decide) (by decide),
    ← hp 1 3 (by decide) (by decide), ← hp 2 3 (by decide) (by decide),
    ← hp 3 3 (by decide) (by decide), ← hp 4 2 (by decide) (by decide), ← equalSplitLengths_series]
  ext n
  simp only [map_add, coeff_mk, splitSeries]
  simpa using congrArg (fun m : ℕ => (m : R)) (split_lengths_count n)

theorem totalSeries_count (R : Type*) [Semiring R] :
    PowerSeries.mk (fun n => (OMA.S_oeis_a389392.a n : R)) = fullSeries R + splitSeries R := by
  ext n
  simp only [map_add, coeff_mk, fullSeries, splitSeries]
  simpa using congrArg (fun m : ℕ => (m : R)) ((count_by_family n).trans (Nat.add_comm _ _))

end A389392
