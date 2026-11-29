import PartitionGaps
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace A387171

open OMA.S_oeis_a387171 PowerSeries Finset

/-- A geometric factor of step d contributes one term in each degree divisible by d. -/
noncomputable def geometricSeries (d : ℕ) : Series :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

theorem geometricSeries_cancel (d : ℕ) (positive : 0 < d) :
    (1 - (X : Series)^d) * geometricSeries d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  simp only [geometricSeries, coeff_mk]
  by_cases enough : d ≤ n
  · rw [if_pos enough, if_neg (by omega : n ≠ 0)]
    have modEq : d ∣ n - d ↔ d ∣ n := by
      constructor
      · intro h
        have total := Nat.dvd_add h (dvd_refl d)
        rwa [Nat.sub_add_cancel enough] at total
      · exact fun h => Nat.dvd_sub h (dvd_refl d)
    rw [if_congr modEq rfl rfl, sub_self]
  · rw [if_neg enough, sub_zero]
    by_cases zero : n = 0
    · simp [zero]
    · have notDvd : ¬ d ∣ n := fun h => enough (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) h)
      simp [notDvd, zero]

noncomputable def geometricProduct : List ℕ → Series
  | [] => 1
  | d :: ds => geometricSeries d * geometricProduct ds

noncomputable def geometricDenominator : List ℕ → Series
  | [] => 1
  | d :: ds => (1 - (X : Series)^d) * geometricDenominator ds

theorem geometricProduct_cancel (ds : List ℕ) (positive : ∀ d ∈ ds, 0 < d) :
    geometricDenominator ds * geometricProduct ds = 1 := by
  induction ds with
  | nil => simp [geometricDenominator, geometricProduct]
  | cons d ds ih =>
    have tail := ih (fun p h => positive p (List.mem_cons_of_mem _ h))
    simp only [geometricDenominator, geometricProduct]
    calc
      _ = ((1 - (X : Series)^d) * geometricSeries d) * (geometricDenominator ds * geometricProduct ds) := by ring
      _ = 1 := by rw [geometricSeries_cancel d (positive d List.mem_cons_self), tail, one_mul]

def weightCount : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | d :: ds, n => ∑ k ∈ range (n+1), if d ∣ k then weightCount ds (n-k) else 0

theorem coeff_geometricProduct (ds : List ℕ) (n : ℕ) :
    coeff n (geometricProduct ds) = (weightCount ds n : ℚ) := by
  induction ds generalizing n with
  | nil => rw [geometricProduct, coeff_one, weightCount]; split <;> simp
  | cons d ds ih =>
    rw [geometricProduct, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, weightCount, Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    rw [geometricSeries, coeff_mk, ih]
    split <;> simp_all

def weighted (ds xs : List ℕ) : ℕ := (List.zipWith (· * ·) ds xs).sum

def weightAssignments : List ℕ → ℕ → Finset (List ℕ)
  | [], n => if n = 0 then {[]} else ∅
  | d :: ds, n =>
    (range (n+1)).biUnion fun k =>
      if d ∣ k then (weightAssignments ds (n-k)).image (List.cons (k/d)) else ∅

theorem card_weightAssignments (ds : List ℕ) (n : ℕ) :
    (weightAssignments ds n).card = weightCount ds n := by
  induction ds generalizing n with
  | nil => simp [weightAssignments, weightCount]; split <;> simp
  | cons d ds ih =>
    rw [weightAssignments, weightCount, card_biUnion]
    · apply sum_congr rfl
      intro k _
      by_cases cert : d ∣ k
      · simp only [cert, if_true]
        rw [card_image_of_injective _ (by intro a b h; exact (List.cons.inj h).2), ih]
      · simp [cert]
    · intro j _ k _ ne
      refine disjoint_left.mpr (fun xs hj hk => ?_)
      by_cases hdj : d ∣ j
      · by_cases hdk : d ∣ k
        · simp only [if_pos hdj] at hj
          simp only [if_pos hdk] at hk
          obtain ⟨a, _, ea⟩ := mem_image.mp hj
          obtain ⟨b, _, eb⟩ := mem_image.mp hk
          have headEq : j/d = k/d := (List.cons.inj (ea.trans eb.symm)).1
          apply ne
          calc
            j = (j/d)*d := (Nat.div_mul_cancel hdj).symm
            _ = (k/d)*d := by rw [headEq]
            _ = k := Nat.div_mul_cancel hdk
        · simp [hdk] at hk
      · simp [hdj] at hj

theorem mem_weightAssignments (ds : List ℕ) (positive : ∀ d ∈ ds, 0 < d)
    (n : ℕ) (xs : List ℕ) :
    xs ∈ weightAssignments ds n ↔ xs.length = ds.length ∧ weighted ds xs = n := by
  induction ds generalizing n xs with
  | nil =>
    cases xs <;> by_cases h : n = 0 <;> simp [weightAssignments, weighted, h, eq_comm]
  | cons d ds ih =>
    have tail := fun p (h : p ∈ ds) => positive p (List.mem_cons_of_mem _ h)
    have hd : 0 < d := positive d List.mem_cons_self
    constructor
    · intro h
      obtain ⟨k, hk, member⟩ := mem_biUnion.mp h
      have bounded : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      by_cases cert : d ∣ k
      · rw [if_pos cert] at member
        obtain ⟨rest, mr, rfl⟩ := mem_image.mp member
        obtain ⟨len, mass⟩ := (ih tail _ _).mp mr
        refine ⟨by simp [len], ?_⟩
        change d*(k/d) + weighted ds rest = n
        rw [Nat.mul_comm d, Nat.div_mul_cancel cert, mass]
        omega
      · simp [cert] at member
    · intro h
      cases xs with
      | nil => simp at h
      | cons x xs =>
        have mass : d*x + weighted ds xs = n := by
          simpa [weighted] using h.2
        have le : d*x ≤ n := by omega
        refine mem_biUnion.mpr ⟨d*x, mem_range.mpr (Nat.lt_succ_of_le le), ?_⟩
        rw [if_pos (dvd_mul_right d x)]
        apply mem_image.mpr
        refine ⟨xs, (ih tail _ _).mpr ⟨by simpa using h.1, by omega⟩, ?_⟩
        simp [Nat.mul_div_cancel_left _ hd]

theorem coeff_shifted_geometricProduct (ds : List ℕ) (start n : ℕ) :
    coeff n ((X : Series)^start * geometricProduct ds) =
      if start ≤ n then ((weightAssignments ds (n-start)).card : ℚ) else 0 := by
  rw [coeff_X_pow_mul']
  split
  · rw [coeff_geometricProduct, card_weightAssignments]
  · rfl

theorem coeff_gaps3 (n : ℕ) :
    coeff n ((X : Series)^6 * geometricProduct [3, 2, 1]) = ((gaps3 n).card : ℚ) := by
  rw [coeff_shifted_geometricProduct]
  by_cases enough : 6 ≤ n
  · rw [if_pos enough]
    let encode : ℕ × ℕ × ℕ → List ℕ := fun (u,v,w) => [u,v,w]
    have injective : Function.Injective encode := by
      rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ h
      simpa [encode] using h
    have image : (gaps3 n).image encode = weightAssignments [3, 2, 1] (n-6) := by
      ext xs
      rw [mem_weightAssignments _ (by decide), Finset.mem_image]
      constructor
      · rintro ⟨⟨u,v,w⟩, mem, rfl⟩
        have accepted := (Finset.mem_filter.mp mem).2
        have mass : 6+3*u+2*v+1*w = n := by simpa using accepted
        refine ⟨rfl, ?_⟩
        simp [encode, weighted]
        omega
      · rintro ⟨length, mass⟩
        have length' : xs.length = 3 := length
        obtain ⟨u,v,w,rfl⟩ := List.length_eq_three.mp length'
        refine ⟨(u,v,w), ?_, rfl⟩
        simp only [gaps3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        simp [weighted] at mass
        omega
    rw [← image, Finset.card_image_of_injective _ injective]
  · rw [if_neg enough]
    have empty : gaps3 n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v,w⟩ mem
      have impossible := (Finset.mem_filter.mp mem).2
      simp at impossible
      omega
    simp [empty]

theorem coeff_gaps4 (n : ℕ) :
    coeff n ((X : Series)^10 * geometricProduct [4, 3, 2, 1]) = ((gaps4 n).card : ℚ) := by
  rw [coeff_shifted_geometricProduct]
  by_cases enough : 10 ≤ n
  · rw [if_pos enough]
    let encode : ℕ × ℕ × ℕ × ℕ → List ℕ := fun (u,v,w,x) => [u,v,w,x]
    have injective : Function.Injective encode := by
      rintro ⟨u,v,w,x⟩ ⟨u',v',w',x'⟩ h
      simpa [encode] using h
    have image : (gaps4 n).image encode = weightAssignments [4, 3, 2, 1] (n-10) := by
      ext xs
      rw [mem_weightAssignments _ (by decide), Finset.mem_image]
      constructor
      · rintro ⟨⟨u,v,w,x⟩, mem, rfl⟩
        have accepted := (Finset.mem_filter.mp mem).2
        have mass : 10+4*u+3*v+2*w+1*x = n := by simpa using accepted
        refine ⟨rfl, ?_⟩
        simp [encode, weighted]
        omega
      · rintro ⟨length, mass⟩
        have length' : xs.length = 4 := length
        obtain ⟨u,v,w,x,rfl⟩ := List.length_eq_four.mp length'
        refine ⟨(u,v,w,x), ?_, rfl⟩
        simp only [gaps4, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        simp [weighted] at mass
        omega
    rw [← image, Finset.card_image_of_injective _ injective]
  · rw [if_neg enough]
    have empty : gaps4 n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v,w,x⟩ mem
      have impossible := (Finset.mem_filter.mp mem).2
      simp at impossible
      omega
    simp [empty]

#print axioms coeff_gaps3
#print axioms coeff_gaps4

end A387171
