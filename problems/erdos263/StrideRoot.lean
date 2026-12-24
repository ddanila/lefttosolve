import StrideArithmetic

/-! A rational linear factor on even one progression is impossible. -/
namespace StrideRoot263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263 OriginGrid263
open StrideArithmetic263 CubicTail263

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o hb lim

theorem fresh (sw : SparseCover b) (K : ℕ) :
    ∃ n p : ℕ, K < p ∧ p.Prime ∧ p ∣ P b n := by
  obtain ⟨B,hB⟩ := bounded o hb lim sw
  obtain ⟨u,hu⟩ := exists_nat_gt B
  obtain ⟨N,big⟩ := eventually_atTop.1
    ((CenterDivisor263.large hb lim).eventually (eventually_gt_atTop 1))
  let n := N+u+K+2
  have hh := hB n
  rw [(weight hb n).1] at hh
  have bd : C b n < u := by exact_mod_cast hh.trans_lt hu
  have h := Support263.fresh b hb big n
  have c := Density263.charge _ (fun i => Nat.gcd_pos_of_pos_right
    ((Finset.range i).lcm b) (hb i)) n
  have f := (Density263.count (Density263.shared b) n).lt_two_pow_self.trans_le c
  change Density263.count (Density263.shared b) n < C b n at f
  by_contra! no
  have sub : (RecordSeries263.lcmB b n).primeFactors ⊆ Finset.range (K+1) := by
    intro p hp
    have t := Nat.prime_of_mem_primeFactors hp
    have d : p ∣ P b n := (Nat.dvd_of_mem_primeFactors hp).trans
      (Finset.lcm_dvd fun j hj => Finset.dvd_prod_of_mem b hj)
    exact Finset.mem_range.mpr (by by_contra! u; exact no n p (by omega) t d)
  have e := Finset.card_le_card sub
  rw [Finset.card_range] at e
  unfold n at *
  omega

theorem avoid (sw : SparseCover b) (K : ℕ) :
    ∃ n p : ℕ, K < p ∧ p.Prime ∧ p ∣ P b n ∧ ∀ j ≥ n, ¬ p ∣ X j := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (necessary o hb lim)
  obtain ⟨M,w⟩ := eventually_atTop.1 (sw (2*q))
  let a := M+31*N+36
  obtain ⟨n,p,high,pr,dv⟩ := fresh o hb lim sw (K+X a)
  refine ⟨n,p,by omega,pr,dv,?_⟩
  intro j hj hit
  have u := CubicPrime263.persist o hb lim (n := j)
    (dv.trans (prod_dvd_prod_of_subset _ _ b (range_mono hj)))
    ((ZMod.natCast_eq_zero_iff _ _).mpr hit)
  have all (t : ℕ) (l : a ≤ t) : p ∣ X t := by
    generalize e : j-t = d
    induction d using Nat.strong_induction_on generalizing t with
    | h d ih =>
      by_cases jt : j ≤ t
      · exact (ZMod.natCast_eq_zero_iff _ _).mp (u t jt)
      obtain ⟨r,y,v,c⟩ := w t (by unfold a at l; omega)
      apply h r (by unfold a at l; omega) t y v c
      intro k lt
      exact ih (j-k) (by omega) k (by omega) rfl
  have := Nat.le_of_dvd (OriginPath263.pos o hb a) (all a le_rfl)
  omega

theorem noLinear (sw : SparseCover b) (m s v D : ℕ) (u : ℤ)
    (sp : 0 < s) (vp : 0 < v) (dp : 0 < D) :
    ¬ ∀ᶠ k : ℕ in atTop, ((v:ℤ)*k-u) ∣ (D:ℤ)*X (m+s*k) := by
  intro fac
  obtain ⟨M,h⟩ := eventually_atTop.1 fac
  obtain ⟨n,p,hi,pr,_,avoidX⟩ := avoid o hb lim sw (v+D)
  let : Fact p.Prime := ⟨pr⟩
  have nz (x : ℕ) (xp : 0 < x) (lt : x < p) : (x:ZMod p) ≠ 0 := by
    intro e
    exact lt.not_ge (Nat.le_of_dvd xp ((ZMod.natCast_eq_zero_iff _ _).mp e))
  obtain ⟨k,l,_,e⟩ := DyadicCover263.align (M+n) ((u:ZMod p)/(v:ZMod p))
  obtain ⟨z,hz⟩ := h k (by omega)
  have c := congrArg (Int.cast : ℤ → ZMod p) hz
  push_cast at c
  have eq := (eq_div_iff (nz v vp (by omega))).mp e
  rw [mul_comm (v:ZMod p),eq,sub_self,zero_mul] at c
  have l' : n ≤ m+s*k := by
    have := Nat.mul_le_mul_right k sp
    omega
  exact avoidX _ l' ((ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp c).resolve_left (nz D dp (by omega))))

#print axioms fresh
#print axioms avoid
#print axioms noLinear
end StrideRoot263
