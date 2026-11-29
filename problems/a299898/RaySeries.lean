import OMAStatements.S_oeis_a299898
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace A299898

open OMA.S_oeis_a299898 PowerSeries Finset

/-- A ray of period d contributes one term in each degree divisible by d. -/
noncomputable def raySeries (d : ℕ) : Series :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

theorem raySeries_cancel (d : ℕ) (positive : 0 < d) :
    (1 - (X : Series)^d) * raySeries d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  simp only [raySeries, coeff_mk]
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

noncomputable def rayProduct : List ℕ → Series
  | [] => 1
  | d :: ds => raySeries d * rayProduct ds

noncomputable def rayDenominator : List ℕ → Series
  | [] => 1
  | d :: ds => (1 - (X : Series)^d) * rayDenominator ds

theorem rayProduct_cancel (ds : List ℕ) (positive : ∀ d ∈ ds, 0 < d) :
    rayDenominator ds * rayProduct ds = 1 := by
  induction ds with
  | nil => simp [rayDenominator, rayProduct]
  | cons d ds ih =>
    have tail := ih (fun p h => positive p (List.mem_cons_of_mem _ h))
    simp only [rayDenominator, rayProduct]
    calc
      _ = ((1 - (X : Series)^d) * raySeries d) * (rayDenominator ds * rayProduct ds) := by ring
      _ = 1 := by rw [raySeries_cancel d (positive d List.mem_cons_self), tail, one_mul]

def rayCount : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | d :: ds, n => ∑ k ∈ range (n+1), if d ∣ k then rayCount ds (n-k) else 0

theorem coeff_rayProduct (ds : List ℕ) (n : ℕ) :
    coeff n (rayProduct ds) = (rayCount ds n : ℚ) := by
  induction ds generalizing n with
  | nil => rw [rayProduct, coeff_one, rayCount]; split <;> simp
  | cons d ds ih =>
    rw [rayProduct, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, rayCount, Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    rw [raySeries, coeff_mk, ih]
    split <;> simp_all

def weighted (ds xs : List ℕ) : ℕ := (List.zipWith (· * ·) ds xs).sum

def rayAssignments : List ℕ → ℕ → Finset (List ℕ)
  | [], n => if n = 0 then {[]} else ∅
  | d :: ds, n =>
    (range (n+1)).biUnion fun k =>
      if d ∣ k then (rayAssignments ds (n-k)).image (List.cons (k/d)) else ∅

theorem card_rayAssignments (ds : List ℕ) (n : ℕ) :
    (rayAssignments ds n).card = rayCount ds n := by
  induction ds generalizing n with
  | nil => simp [rayAssignments, rayCount]; split <;> simp
  | cons d ds ih =>
    rw [rayAssignments, rayCount, card_biUnion]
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

theorem mem_rayAssignments (ds : List ℕ) (positive : ∀ d ∈ ds, 0 < d)
    (n : ℕ) (xs : List ℕ) :
    xs ∈ rayAssignments ds n ↔ xs.length = ds.length ∧ weighted ds xs = n := by
  induction ds generalizing n xs with
  | nil =>
    cases xs <;> by_cases h : n = 0 <;> simp [rayAssignments, weighted, h, eq_comm]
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

theorem coeff_shifted_rayProduct (ds : List ℕ) (start n : ℕ) :
    coeff n ((X : Series)^start * rayProduct ds) =
      if start ≤ n then ((rayAssignments ds (n-start)).card : ℚ) else 0 := by
  rw [coeff_X_pow_mul']
  split
  · rw [coeff_rayProduct, card_rayAssignments]
  · rfl

#print axioms coeff_shifted_rayProduct
#print axioms mem_rayAssignments
#print axioms card_rayAssignments
#print axioms coeff_rayProduct
#print axioms rayProduct_cancel

end A299898
