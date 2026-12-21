import PrefixScale

/-! Pull back a future numerator zero through any number of reduced steps.
No division by a numerator or cancellation in the residue field is required. -/
namespace MovingRoots263
open Finset Joint263 DenominatorLift263

variable {p : ℕ} [NeZero p]

def fiber (a c w : ZMod p) : Finset (ZMod p) :=
  univ.filter fun v => v^2+a*v = c*w

def pull (a c : ZMod p) (S : Finset (ZMod p)) := S.biUnion (fiber a c)

def back (u g : ℕ → ℕ) (m : ℕ) : ℕ → Finset (ZMod p)
  | 0 => {-((g m:ZMod p)*u (m+1))}
  | k+1 => pull ((g m:ZMod p)*u (m+1)) ((g m:ZMod p)*u m) (back u g (m+1) k)

theorem binary [Fact p.Prime] (a c w : ZMod p) : (fiber a c w).card ≤ 2 := by
  by_cases e : (fiber a c w).Nonempty
  · obtain ⟨x,hx⟩ := e
    have sub : fiber a c w ⊆ {x,-a-x} := by
      intro y hy
      have s := (mem_filter.mp hx).2
      have t := (mem_filter.mp hy).2
      have z : (y-x)*(y+a+x) = 0 := by linear_combination t - s
      rcases mul_eq_zero.mp z with h|h
      · exact mem_insert.mpr (.inl (sub_eq_zero.mp h))
      exact mem_insert.mpr (.inr (mem_singleton.mpr (by linear_combination h)))
    apply (card_le_card sub).trans
    exact (card_insert_le _ _).trans (by simp)
  simp [not_nonempty_iff_eq_empty.mp e]

theorem branch [Fact p.Prime] (a c : ZMod p) (S : Finset (ZMod p)) :
    (pull a c S).card ≤ 2*S.card := by
  unfold pull
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := S) (fun w _ => binary a c w)).trans
  simp [mul_comm]

theorem capacity [Fact p.Prime] (u g : ℕ → ℕ) (m k : ℕ) :
    (back (p := p) u g m k).card ≤ 2^k := by
  induction k generalizing m with
  | zero => simp [back]
  | succ k ih =>
    rw [back,pow_succ']
    exact (branch _ _ _).trans (Nat.mul_le_mul_left _ (ih _))

theorem survives {b u v g U : ℕ → ℕ} (o : Orbit b u v g U)
    (m k : ℕ) (hit : p ∣ u (m+k)) :
    (v m:ZMod p) ∈ back u g m k := by
  induction k generalizing m with
  | zero =>
    have h := congrArg (Nat.cast : ℕ → ZMod p) (o.move m).2.1
    have z : (u m:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at h
    rw [z,mul_zero] at h
    rw [back,mem_singleton]
    exact eq_neg_of_add_eq_zero_left h.symm
  | succ k ih =>
    rw [back,pull]
    apply mem_biUnion.mpr
    refine ⟨_,ih (m+1) (by rwa [show m+1+k = m+(k+1) by omega]),?_⟩
    have h := congrArg (Nat.cast : ℕ → ZMod p) (quadratic (orbit o m))
    push_cast at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩

#print axioms binary
#print axioms branch
#print axioms capacity
#print axioms survives
end MovingRoots263
