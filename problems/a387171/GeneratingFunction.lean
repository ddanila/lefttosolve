import WeightedSeries
import FamilySeries
import Mathlib.RingTheory.Localization.FractionRing

namespace A387171

open OMA.S_oeis_a387171 PowerSeries

theorem weighted_gapSeries3 :
    euler gapSeries3-gapSeries3 = gapSeries3 *
      (5+X*geometricSeries 1+2*X^2*geometricSeries 2+3*X^3*geometricSeries 3) := by
  simp only [euler, gapSeries3, geometricProduct, mul_one, Derivation.leibniz, smul_eq_mul,
    derivative_pow, derivative_X, Nat.reduceSub]
  rw [derivative_geometricSeries 1 (by decide), derivative_geometricSeries 2 (by decide),
    derivative_geometricSeries 3 (by decide)]
  norm_num
  ring

abbrev SeriesField := FractionRing Series

noncomputable def seriesEmbedding : Series →+* SeriesField := algebraMap Series SeriesField

private theorem embedding_injective : Function.Injective seriesEmbedding :=
  IsFractionRing.injective Series SeriesField

local instance : CharZero SeriesField where
  cast_injective := by
    intro a b eq
    have plain : (a : Series) = (b : Series) :=
      embedding_injective (by simpa only [map_natCast] using eq)
    apply CharZero.cast_injective (R := ℚ)
    simpa only [map_natCast] using congrArg constantCoeff plain

@[simp] private theorem embedding_2 :
    seriesEmbedding (2 : Series) = 2 := map_natCast seriesEmbedding 2

@[simp] private theorem embedding_3 :
    seriesEmbedding (3 : Series) = 3 := map_natCast seriesEmbedding 3

@[simp] private theorem embedding_4 :
    seriesEmbedding (4 : Series) = 4 := map_natCast seriesEmbedding 4

@[simp] private theorem embedding_5 :
    seriesEmbedding (5 : Series) = 5 := map_natCast seriesEmbedding 5

@[simp] private theorem embedding_6 :
    seriesEmbedding (6 : Series) = 6 := map_natCast seriesEmbedding 6

@[simp] private theorem embedding_17 :
    seriesEmbedding (17 : Series) = 17 := map_natCast seriesEmbedding 17

@[simp] private theorem embedding_18 :
    seriesEmbedding (18 : Series) = 18 := map_natCast seriesEmbedding 18

@[simp] private theorem embedding_45 :
    seriesEmbedding (45 : Series) = 45 := map_natCast seriesEmbedding 45

@[simp] private theorem embedding_47 :
    seriesEmbedding (47 : Series) = 47 := map_natCast seriesEmbedding 47

@[simp] private theorem embedding_77 :
    seriesEmbedding (77 : Series) = 77 := map_natCast seriesEmbedding 77

@[simp] private theorem embedding_86 :
    seriesEmbedding (86 : Series) = 86 := map_natCast seriesEmbedding 86

@[simp] private theorem embedding_105 :
    seriesEmbedding (105 : Series) = 105 := map_natCast seriesEmbedding 105

@[simp] private theorem embedding_107 :
    seriesEmbedding (107 : Series) = 107 := map_natCast seriesEmbedding 107

private theorem embedding_C (q : ℚ) : seriesEmbedding (C q) = (q : SeriesField) :=
  map_ratCast (seriesEmbedding.comp (C : ℚ →+* Series)) q

private theorem one_sub_power_nonzero (d : ℕ) (positive : 0 < d) :
    1 - (seriesEmbedding X)^d ≠ 0 := by
  intro zero
  have same : seriesEmbedding (1-(X : Series)^d) = seriesEmbedding 0 := by simpa using zero
  have plain := embedding_injective same
  have coeff := congrArg constantCoeff plain
  simp [map_sub, map_pow, Nat.ne_of_gt positive] at coeff

private theorem embedding_geometric (d : ℕ) (positive : 0 < d) :
    seriesEmbedding (geometricSeries d) = (1-(seriesEmbedding X)^d)⁻¹ := by
  have identity := congrArg seriesEmbedding (geometricSeries_cancel d positive)
  simp only [map_mul, map_sub, map_one, map_pow] at identity
  exact eq_inv_of_mul_eq_one_right identity

private theorem embedding_gap3 :
    seriesEmbedding gapSeries3 = distinctPartsThree (seriesEmbedding X) := by
  simp [gapSeries3, geometricProduct, embedding_geometric, distinctPartsThree, div_eq_mul_inv]

private theorem embedding_gap4 :
    seriesEmbedding gapSeries4 = distinctPartsFour (seriesEmbedding X) := by
  simp [gapSeries4, geometricProduct, embedding_geometric, distinctPartsFour, div_eq_mul_inv]

private theorem embedding_weighted_gap3 :
    seriesEmbedding (euler gapSeries3-gapSeries3) = weightedPartsThree (seriesEmbedding X) := by
  rw [weighted_gapSeries3]
  simp [embedding_gap3, weightedPartsThree, embedding_geometric, div_eq_mul_inv]

private theorem embedding_first :
    seriesEmbedding firstEvenPowers = firstPowers ((seriesEmbedding X)^2) := by
  simp [firstEvenPowers_eq, evenGeometric, embedding_geometric, firstPowers, div_eq_mul_inv]

private theorem embedding_second :
    seriesEmbedding secondEvenPowers = secondPowers ((seriesEmbedding X)^2) := by
  rw [secondEvenPowers_eq]
  simp [evenGeometric, embedding_geometric, secondPowers]
  have h := one_sub_power_nonzero 2 (by decide)
  field_simp
  ring

private theorem embedding_third :
    seriesEmbedding thirdEvenPowers = thirdPowers ((seriesEmbedding X)^2) := by
  rw [thirdEvenPowers_eq]
  simp [evenGeometric, embedding_geometric, thirdPowers]
  have h := one_sub_power_nonzero 2 (by decide)
  field_simp
  ring

private theorem embedding_split :
    seriesEmbedding splitSeries = splitFamilies (seriesEmbedding X) := by
  rw [splitSeries_eq]
  have half : seriesEmbedding (C ((2 : ℚ)⁻¹)) = (2 : SeriesField)⁻¹ := by
    rw [embedding_C]
    norm_num
  have nine : seriesEmbedding (C (9/2 : ℚ)) = (9/2 : SeriesField) := by
    rw [embedding_C]
    norm_num
  simp [splitFamilies, embedding_first, embedding_second, embedding_third, half, nine]

private theorem embedding_plus_nonzero :
    1 + seriesEmbedding X ≠ 0 ∧ 1 + (seriesEmbedding X)^2 ≠ 0 ∧
      1 + seriesEmbedding X + (seriesEmbedding X)^2 ≠ 0 := by
  constructor
  · intro h
    have z : seriesEmbedding (1+X) = seriesEmbedding 0 := by simpa using h
    have eq := congrArg constantCoeff (embedding_injective z)
    simp at eq
  constructor
  · intro h
    have z : seriesEmbedding (1+X^2) = seriesEmbedding 0 := by simpa using h
    have eq := congrArg constantCoeff (embedding_injective z)
    simp at eq
  · intro h
    have z : seriesEmbedding (1+X+X^2) = seriesEmbedding 0 := by simpa using h
    have eq := congrArg constantCoeff (embedding_injective z)
    simp at eq

theorem generating_function : denominator * generatingFunction = numerator := by
  apply embedding_injective
  rw [map_mul, generatingFunction_decomposition, map_add, map_add, embedding_gap4,
    embedding_weighted_gap3, embedding_split]
  obtain ⟨p1,p2,p3⟩ := embedding_plus_nonzero
  have h1 := one_sub_power_nonzero 1 (by decide)
  simp only [pow_one] at h1
  rw [family_series_identity _ h1 (one_sub_power_nonzero 2 (by decide))
    (one_sub_power_nonzero 3 (by decide)) (one_sub_power_nonzero 4 (by decide)) p1 p2 p3]
  simp [denominator, numerator]
  field_simp

#print axioms generating_function

end A387171
