import CubicPrime
import OriginCancellation

/-! A pivot cannot contain the last nonzero entry for a retained modulus. -/
namespace PrimePivot263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263 OriginGrid263
open OriginCancellation263

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o hb lim in
theorem survives {s : Finset ℕ} {i d k p : ℕ} (h : Pivot X d s i) (hk : k < d)
    (dv : p ∣ P b (i+k)) (zero : (X (i+k+1):ZMod p) = 0) :
    (X (i+k):ZMod p) = 0 := by
  obtain ⟨a,c,_,_,ha,la,lc,_,e⟩ := h
  have v := CubicPrime263.persist o hb lim (n := i+k+1)
    (dv.trans (Finset.prod_dvd_prod_of_subset _ _ b (range_mono (Nat.le_succ _)))) zero
  have r := congrArg (Nat.cast : ℕ → ZMod p) (e k hk)
  push_cast at r
  have a0 : ∑ j ∈ a.erase i, (X (j+k):ZMod p) = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    have := la j mem
    exact v _ (by omega)
  have c0 : ∑ j ∈ c, (X (j+k):ZMod p) = 0 := by
    apply sum_eq_zero
    intro j hj
    have := lc j hj
    exact v _ (by omega)
  rw [← sum_erase_add _ _ ha,a0,zero_add,c0] at r
  exact r

#print axioms survives
end PrimePivot263
