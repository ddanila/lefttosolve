import RepeatedPrime

/-! Identities in a localization containing all three roots. -/
namespace RootUnits263
open RepeatedPrime263
variable {K : Type} [CommRing K]

theorem factors (d l : K) :
    F d l = (1+d)*(1-d)*((1+l)*(1-l))*((1+(l-d))*(1-(l-d))) := by
  unfold F
  ring

theorem units {d l : K} (h : IsUnit (F d l)) :
    (IsUnit (1+d) ∧ IsUnit (1-d)) ∧ (IsUnit (1+l) ∧ IsUnit (1-l)) ∧
    (IsUnit (1+(l-d)) ∧ IsUnit (1-(l-d))) := by
  rw [factors] at h
  simp only [IsUnit.mul_iff] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem exceptional {d t : K} (ht : 2*t = 1) (p : IsUnit (1+d)) (m : IsUnit (1-d)) :
    IsUnit ((1+d)*t) ∧ IsUnit (1-(1+d)*t) := by
  have u : IsUnit t := (IsUnit.mul_iff.mp (show IsUnit (2*t) by rw [ht]; exact isUnit_one)).2
  rw [show 1-(1+d)*t = (1-d)*t by linear_combination -ht]
  exact ⟨p.mul u,m.mul u⟩

theorem linked (d l t : K) (ht : 2*t = 1) :
    2*((1+d)*t + (1+(l-d))*t - (1+l)*t) = 1 := by
  linear_combination ht

theorem descent (a b c t : K) (s : a+b+c = 0)
    (h : t^2 = -delta (b-a) (b-c) (-1)*delta (b-a) (b-c) 1) :
    F (b-a) (b-c) = t^2*(1+3*b^2+4*(a*b+b*c+c*a)) := by
  rw [h, first]
  unfold F
  rw [show c = -(a+b) by linear_combination s]
  ring

theorem resolvent (a b c : K) (s : a+b+c = 0) :
    (1+(a-b))*(1+(b-c))*(1+(c-a)) =
    1+3*(a*b+b*c+c*a)+(a-b)*(b-c)*(c-a) := by
  rw [show c = -(a+b) by linear_combination s]
  ring

theorem norm (a b c : K) (s : a+b+c = 0) :
    F (b-a) (b-c) = (1+3*(a*b+b*c+c*a))^2-((a-b)*(b-c)*(c-a))^2 := by
  unfold F
  rw [show c = -(a+b) by linear_combination s]
  ring

theorem globalSign {L : Type} [CommRing L] [IsDomain L] (a b c r : L)
    (h : a^2*b^2*c^2 = r^2) : a*b*c = r ∨ a*b*c = -r := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [mul_pow,mul_pow,h]

#print axioms factors
#print axioms units
#print axioms exceptional
#print axioms linked
#print axioms descent
#print axioms resolvent
#print axioms norm
#print axioms globalSign

-- The finite-field sign tables are hypotheses. The period is unconditional.
theorem period (k : ℕ) (h : k % 180 = 150) :
    27*2^k % 11 = 9*4^4 % 11 ∧ 27*2^k % 19 = 2*4^4 % 19 := by
  obtain ⟨j,hj⟩ : ∃ j, k = 150+180*j := ⟨k/180, by omega⟩
  rw [hj,pow_add,pow_mul]
  constructor
  · rw [Nat.mul_mod, Nat.mul_mod (2^150), Nat.pow_mod (2^180)]
    rw [show (2:ℕ)^180 % 11 = 1 by decide,one_pow]
    decide
  · rw [Nat.mul_mod, Nat.mul_mod (2^150), Nat.pow_mod (2^180)]
    rw [show (2:ℕ)^180 % 19 = 1 by decide,one_pow]
    decide

theorem conflict (k : ℕ) (s : ℤ)
    (pos : 27*2^k % 11 = 9*4^4 % 11 → s = 1)
    (neg : 27*2^k % 19 = 2*4^4 % 19 → s = -1) : k % 180 ≠ 150 := by
  intro h
  obtain ⟨a,b⟩ := period k h
  have := pos a
  have := neg b
  omega

#print axioms period
#print axioms conflict
end RootUnits263

namespace RootUnits263
open Filter Topology Finset

/-- Each row has a surviving square. The signed subset averages therefore
cannot all have nonnegative limits with positive empty coefficient. -/
theorem obstruction {ι ρ : Type} (s : Finset ι) (rows : ℕ → Finset ρ)
    (w : ℕ → ρ → ℝ) (χ : ρ → ι → ℝ) (c : Finset ι → ℝ)
    (survive : ∀ n, ∀ r ∈ rows n, ∃ i ∈ s, χ r i = 1)
    (lim : ∀ t ∈ s.powerset, Tendsto
      (fun n => ∑ r ∈ rows n, w n r * ∏ i ∈ t, -χ r i) atTop (𝓝 (c t)))
    (nn : ∀ t ∈ s.powerset, 0 ≤ c t) (pos : 0 < c ∅) : False := by
  classical
  have zero (n : ℕ) :
      ∑ t ∈ s.powerset, ∑ r ∈ rows n, w n r * ∏ i ∈ t, -χ r i = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro r hr
    obtain ⟨i,hi,e⟩ := survive n r hr
    rw [← mul_sum, ← prod_one_add (f := fun j => -χ r j),
      prod_eq_zero hi (by simp [e]),mul_zero]
  have h : Tendsto (fun n => ∑ t ∈ s.powerset,
      ∑ r ∈ rows n, w n r * ∏ i ∈ t, -χ r i) atTop (𝓝 (∑ t ∈ s.powerset, c t)) :=
    tendsto_finsetSum _ lim
  simp_rw [zero] at h
  exact (sum_pos' nn ⟨∅,by simp,pos⟩).ne' (tendsto_nhds_unique h tendsto_const_nhds)

#print axioms obstruction
end RootUnits263
