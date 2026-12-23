import CrossCost
import EventPower

/-! Reconstruction on an exponential horizon from a single entering denominator. -/
namespace OriginResidue263
open CrossCost263 HankelOrbit263 HistoryPrimes263 Joint263 Filter Finset
  OrbitBudget263 EventRank263 ReducedSeries263

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem size (lim : Tendsto (fun i => A i / b i) atTop (nhds 1)) (K k : ℕ) :
    ∀ᶠ m in atTop, ∀ n ≥ m, n-m ≤ K*2^m → X g u n ^ k < v m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Horizon263.prefixSmall h (k*(K+1)))
  filter_upwards [eventually_ge_atTop (N+1),Horizon263.huge h lim] with m nm big n mn len
  have l : n ≤ 2^m*(K+1) := by
    rw [mul_add,mul_one,mul_comm (2^m) K]
    have := m.lt_two_pow_self
    omega
  have t := (hN (n-1) (by omega)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show n-1 ≤ 2^m*(K+1) by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),pow_mul,pow_mul] at t
  exact lt_of_not_ge fun bad => t.not_ge (Nat.pow_le_pow_left (big.trans bad) (K+1))

theorem residue (m k : ℕ) :
    block b m k * X g u m ≡ X g u (m+k) [MOD v m] := by
  have r : G g m * block g m k = G g (m+k) := prod_range_mul_prod_Ico g (by omega)
  have e : block b m k * X g u m =
      X g u (m+k)+v m*(G g m*numerator b m k) := by
    unfold X
    rw [← r,mul_left_comm, (transport h m k).2]
    ring
  rw [e]
  simp [Nat.ModEq]

theorem decode (lim : Tendsto (fun i => A i / b i) atTop (nhds 1)) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ k ≤ K*2^m,
      (block b m k*X g u m) % v m = X g u (m+k) := by
  filter_upwards [size h lim K 1] with m z k bound
  have s := z (m+k) (by omega) (by omega)
  rw [pow_one] at s
  exact (show block b m k * X g u m % v m = X g u (m+k) % v m from residue h m k).trans (Nat.mod_eq_of_lt s)

theorem step {m i : ℕ} (mi : m ≤ i) :
    b i * X g u i ≡ X g u (i+1) [MOD v m] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le mi
  have r := residue h m (k+1)
  rw [more,mul_comm (block _ _ _),mul_assoc,← add_assoc m] at r
  exact ((residue h m k).mul_left (b (m+k))).symm.trans r

theorem pairsEq {m i j : ℕ} (mi : m ≤ i) (mj : m ≤ j)
    (eq : b i ≡ b j [MOD v m])
    (a : X g u (i+1)*X g u j < v m) (c : X g u (j+1)*X g u i < v m) :
    X g u (i+1)*X g u j = X g u (j+1)*X g u i := by
  have t := ((step h mi).symm.mul_right (X g u j)).trans
    ((eq.mul_right (X g u i)).mul_right (X g u j))
  rw [mul_right_comm (b j)] at t
  exact (t.trans ((step h mj).mul_right (X g u i))).eq_of_lt_of_lt a c

theorem noCollision (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (nhds 1)) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ i ≥ m, i+2-m ≤ K*2^m →
      ¬ b i ≡ b (i+1) [MOD v m] := by
  obtain ⟨N,z⟩ := eventually_atTop.1 (EventGrowth263.regular h hb lim)
  filter_upwards [eventually_ge_atTop N, size h lim K 2] with m nm s i mi len e
  have q : X g u (i+2)*X g u i < v m := by
    rcases le_total (X g u i) (X g u (i+2)) with l|l
    · exact (Nat.mul_le_mul_left _ l).trans_lt (by rw [← sq]; exact s _ (by omega) len)
    · exact (Nat.mul_le_mul_right _ l).trans_lt (by rw [← sq]; exact s _ mi (by omega))
  have p := pairsEq h mi (show m ≤ i+1 by omega) e
    (by rw [← sq]; exact s _ (by omega) (by omega)) q
  apply z i (by omega)
  unfold M profile
  apply sub_eq_zero.mpr
  rw [mul_comm,sq]
  exact_mod_cast p.symm

def traceAt (b : ℕ → ℕ) (m t : ℕ) (k : ℕ) : ℤ := block b m k*t

theorem determinant (m k : ℕ) :
    d (traceAt b m (X g u m)) k ≡ d (profile g u) (m+k) [ZMOD v m] := by
  have e (i : ℕ) : traceAt b m (X g u m) i ≡ profile g u (m+i) [ZMOD v m] := by
    unfold traceAt profile
    exact_mod_cast (Int.natCast_modEq_iff.mpr (residue h m i))
  have a := e k
  have c := e (k+1)
  have f := e (k+2)
  have r := e (k+3)
  have t := e (k+4)
  simp only [← add_assoc] at c f r t
  exact ((a.mul ((f.mul t).sub (r.pow 2))).sub
    (c.mul ((c.mul t).sub (f.mul r)))).add (f.mul ((c.mul r).sub (f.pow 2)))

#print axioms size
#print axioms residue
#print axioms decode
#print axioms step
#print axioms pairsEq
#print axioms noCollision
#print axioms determinant
end OriginResidue263
