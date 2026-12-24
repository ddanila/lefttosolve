import FixedPower

/-! Common denominator factors in the primitive centers of the power test. -/
namespace PowerCost263
open Finset Joint263 Aggregate263 HankelOrbit263 HistoryPrimes263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem center (i : ℕ) : Radical263.center b (X g u) i =
    (G g i:ℝ)*(v i + (b i:ℝ)*u i) := by
  have a : (b i:ℝ)*u i = v i + (g i:ℝ)*u (i+1) := by exact_mod_cast (h.move i).2.1
  unfold Radical263.center X G
  rw [prod_range_succ]
  push_cast
  linear_combination (∏ j ∈ range i, (g j:ℝ))*a

theorem exactHit {m i : ℕ} (mi : m ≤ i) :
    Nat.gcd (common v m i) (v i + b i*u i) = overlap v b m i := by
  have dv : common v m i ∣ v i := commonDvd mi le_rfl
  have cp := (h.data i).1.symm.coprime_dvd_left dv
  unfold overlap
  apply Nat.dvd_antisymm
  · have l := Nat.gcd_dvd_left (common v m i) (v i + b i*u i)
    exact Nat.dvd_gcd l ((cp.coprime_dvd_left l).dvd_of_dvd_mul_right
      ((Nat.dvd_add_right (l.trans dv)).mp (Nat.gcd_dvd_right _ _)))
  have l := Nat.gcd_dvd_left (common v m i) (b i)
  exact Nat.dvd_gcd l (dvd_add (l.trans dv) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _))

theorem price {m n : ℕ} (mn : m ≤ n) :
    lost v m n * (∏ i ∈ Ico m n, Nat.gcd (common v m i) (v i + b i*u i)) ∣
      ∏ i ∈ Ico m n, g i := by
  have e : (∏ i ∈ Ico m n, Nat.gcd (common v m i) (v i + b i*u i)) =
      ∏ i ∈ Ico m n, overlap v b m i :=
    prod_congr rfl fun i hi => exactHit h (mem_Ico.mp hi).1
  rw [e]
  exact (Aggregate263.price h mn).2

#print axioms center
#print axioms exactHit
#print axioms price
end PowerCost263
