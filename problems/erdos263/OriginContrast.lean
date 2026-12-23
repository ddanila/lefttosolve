import QuietBlock
import OriginResidue

/-! A six-term test against the entering denominator, valid across cancellations. -/
namespace OriginContrast263
open CrossCost263 OriginResidue263 Filter Joint263 ReducedSeries263 HankelOrbit263

def left (f : ℕ → ℕ) (j : ℕ) := f (j+25)+2*f (j+12)+f (j+1)
def right (f : ℕ → ℕ) (j : ℕ) := f (j+24)+2*f (j+13)+f j
def localHeight (u g : ℕ → ℕ) (m k : ℕ) := block g m k*u (m+k)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem contrast (m j : ℕ) (lo : left (localHeight u g m) j < v m)
    (hi : right (localHeight u g m) j < v m) :
    left (block b m) j ≡ right (block b m) j [MOD v m] ↔
      left (X g u) (m+j) = right (X g u) (m+j) := by
  have e (k : ℕ) : block b m k*u m ≡ localHeight u g m k [MOD v m] := by
    rw [(transport h m k).2]
    simp [Nat.ModEq,localHeight]
  have a : left (block b m) j*u m ≡ left (localHeight u g m) j [MOD v m] := by
    unfold left
    rw [add_mul,add_mul,mul_assoc 2]
    exact ((e _).add ((e _).mul_left 2)).add (e _)
  have c : right (block b m) j*u m ≡ right (localHeight u g m) j [MOD v m] := by
    unfold right
    rw [add_mul,add_mul,mul_assoc 2]
    exact ((e _).add ((e _).mul_left 2)).add (e _)
  have sc (k : ℕ) : X g u (m+k) = HistoryPrimes263.G g m*localHeight u g m k := by
    unfold X localHeight HistoryPrimes263.G block
    rw [← mul_assoc,Finset.prod_range_mul_prod_Ico g (by omega)]
  have l : left (X g u) (m+j) = HistoryPrimes263.G g m*left (localHeight u g m) j := by
    unfold left
    simp only [add_assoc,sc]; ring
  have r : right (X g u) (m+j) = HistoryPrimes263.G g m*right (localHeight u g m) j := by
    unfold right
    simp only [add_assoc,sc]; ring
  rw [l,r,Nat.mul_right_inj (gp h m).ne']
  constructor
  · intro t
    exact (a.symm.trans ((t.mul_right _).trans c)).eq_of_lt_of_lt lo hi
  · intro t
    rw [t] at a
    have q := a.trans c.symm
    exact Nat.ModEq.cancel_right_of_coprime (h.data m).1.symm.gcd_eq_one q

theorem horizon (lim : Tendsto (fun i => A i / b i) atTop (nhds 1)) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ j, j+25 ≤ K*2^m →
      (left (block b m) j ≡ right (block b m) j [MOD v m] ↔
        left (X g u) (m+j) = right (X g u) (m+j)) := by
  obtain ⟨N,z⟩ := eventually_atTop.1 (h.escape.eventually (eventually_ge_atTop 4))
  filter_upwards [eventually_ge_atTop N, size h lim K 2] with m nm s j len
  have sm (i : ℕ) (u' : i ≤ j+25) : 4*localHeight u g m i < v m := by
    have a : localHeight u g m i ≤ X g u (m+i) := by
      unfold localHeight X HistoryPrimes263.G block
      apply Nat.mul_le_mul_right
      rw [← Finset.prod_range_mul_prod_Ico g (show m ≤ m+i by omega)]
      exact Nat.le_mul_of_pos_left _ (gp h m)
    have b : 4 ≤ X g u (m+i) :=
      (z (m+i) (by omega)).trans (Nat.le_mul_of_pos_left _ (gp h _))
    exact (Nat.mul_le_mul b a).trans_lt (by rw [← sq]; exact s _ (by omega) (by omega))
  apply contrast h
  · unfold left
    have := sm (j+25) (by omega)
    have := sm (j+12) (by omega)
    have := sm (j+1) (by omega)
    omega
  · unfold right
    have := sm (j+24) (by omega)
    have := sm (j+13) (by omega)
    have := sm j (by omega)
    omega

#print axioms contrast
#print axioms horizon
end OriginContrast263
