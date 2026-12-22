import HankelRank
import HistoryDecode

/-! Every convergent surviving seed must have infinitely many nonzero
three by three Hankel determinants. The scale of the seed is immaterial. -/
namespace HankelOrbit263
open Filter Finset Joint263 HistoryPrimes263 HankelRank263 Topology Triples263
  ReducedSeries263

def X (g u : ℕ → ℕ) (i : ℕ) := G g i*u i
def lift (a : ℕ → ℕ) (i : ℕ) : ℝ := a i

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem gp (i : ℕ) : 0 < G g i := prod_pos fun j _ => (h.move j).1

theorem xp (i : ℕ) : 0 < X g u i := Nat.mul_pos (gp h _) (SylvesterBridge263.pos h i)

theorem jump (d : ℝ) : ∃ᶠ i in atTop, lift (X g u) i + d < lift (X g u) (i+1) := by
  obtain ⟨K,k⟩ := exists_nat_gt d
  have step (i : ℕ) : G g (i+1) = G g i*g i := prod_range_succ _ _
  have inc : Monotone (G g) := monotone_nat_of_le_succ fun i => by
    rw [step]; exact Nat.le_mul_of_pos_right _ (h.move i).1
  apply frequently_atTop.2
  intro N
  suffices ∃ i ≥ N, X g u i + K < X g u (i+1) by
    obtain ⟨i,hi,t⟩ := this
    exact ⟨i,hi,(add_lt_add_right k _).trans (by unfold lift; exact_mod_cast t)⟩
  have done (i : ℕ) (l : N ≤ i) (j : G g i*u i + K < G g i*u (i+1)) :
      ∃ i ≥ N, X g u i + K < X g u (i+1) :=
    ⟨i,l,j.trans_le (Nat.mul_le_mul_right _ (inc (Nat.le_succ i)))⟩
  rcases h.alternative K N with ⟨i,hi,r⟩ | ⟨m,hm,p,gt,_,_,_,_,loss⟩
  · apply done i hi
    nlinarith [Nat.mul_le_mul_left (G g i) r, gp h i]
  have high : K < G g (m+1) := by
    rw [step]
    exact gt.trans_le (((Nat.le_self_pow (by decide : 2 ≠ 0) p).trans
      (Nat.le_of_dvd (h.move m).1 loss)).trans (Nat.le_mul_of_pos_left _ (gp h m)))
  have rise : ∃ i ≥ m+1, u i < u (i+1) := by
    by_contra! no
    obtain ⟨j,l,w⟩ := ((eventually_ge_atTop (m+1)).and
      (h.escape.eventually (eventually_gt_atTop (u (m+1))))).exists
    apply w.not_ge
    clear w
    induction j,l using Nat.le_induction with
    | base => exact le_rfl
    | succ i le ih => exact (no i le).trans ih
  obtain ⟨i,l,r⟩ := rise
  apply done i (by omega)
  nlinarith [high.trans_le (inc l), Nat.mul_le_mul_left (G g i) r]

theorem limit : Tendsto (fun i => lift (X g u) (i+1)/lift (X g u) i) atTop (𝓝 1) := by
  apply h.limit.congr'
  filter_upwards with i
  symm
  apply (div_eq_iff (by exact_mod_cast (xp h i).ne' : (X g u i : ℝ) ≠ 0)).mpr
  unfold lift X G
  rw [prod_range_succ,mul_assoc,Nat.cast_mul,Nat.cast_mul,h.ru,Nat.cast_mul]
  ring

theorem recurrent : ∃ᶠ i in atTop, det (lift (X g u)) i ≠ 0 := by
  have esc : Tendsto (X g u) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (u i) (gp h i)) h.escape
  exact frequent (fun i => by unfold lift; exact_mod_cast xp h i) (limit h)
    (tendsto_natCast_atTop_atTop.comp esc) (jump h)

theorem edge (i : ℕ) :
    (b i+b (i+1))*X g u (i+1) = b i^2*X g u i + X g u (i+2) := by
  have e := Reduced263.consecutive (h.move i).2.1 (h.move i).2.2 (h.move (i+1)).2.1
  unfold X G
  rw [prod_range_succ g (i+1),prod_range_succ g i]
  linear_combination (norm := ring) (∏ j ∈ range i, g j)*e.symm

theorem pairs (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, pair (b i) (b (i+1)) (X g u i) (X g u (i+1)) (X g u (i+2)) := by
  filter_upwards [GapDecode263.hits h hb lim,Horizon263.prefixSmall h 1,
    (tendsto_add_atTop_nat 1).eventually (PrimeCollapse263.rateBound h)] with i hi sm bd
  rw [pow_one] at sm
  refine ⟨xp h i,xp h _,(Nat.mul_lt_mul_of_pos_left sm (by decide)).trans hi.big,
    xp h _,?_,edge h i⟩
  have t := bd (i+1) le_rfl
  change X g u (i+1+1) < 2*X g u (i+1)
  unfold X
  rw [show G g (i+1+1) = G g (i+1)*g (i+1) from prod_range_succ _ _,
    mul_assoc,mul_left_comm 2]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (gp h _)

omit h
theorem seed {n : ℕ} {Y : ℕ → ℕ} (p : Seed263.path b Y n)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    ∃ᶠ i in atTop, det (lift Y) i ≠ 0 := by
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim (Seed263.rational p hb lim)
  obtain ⟨M,ok⟩ := eventually_atTop.1 (pairs o hb lim)
  let N := max n M
  let c := lift Y N/lift (X g u) N
  have yp : 0 < Y N := ((p (N+1)).1.2 N (le_max_left _ _) (by omega)).1
  have pos (i : ℕ) : 0 < lift (X g u) i := by unfold lift; exact_mod_cast xp o i
  have cp : 0 < c := div_pos (by unfold lift; exact_mod_cast yp) (pos N)
  have scale (i : ℕ) (l : N ≤ i) : lift Y i = c*lift (X g u) i := by
    induction i,l using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (pos N).ne').symm
    | succ i le ih =>
      have e := Triples263.unique _ _ _ _ _ _ _ _ ((p (i+1)).1.2 i ((le_max_left _ _).trans le) (by omega))
        (ok i ((le_max_right _ _).trans le))
      have w : lift Y i * lift (X g u) (i+1) = lift (X g u) i * lift Y (i+1) := by
        unfold lift
        exact_mod_cast e
      rw [ih] at w
      apply mul_left_cancel₀ (pos i).ne'
      linear_combination -w
  intro no
  apply recurrent o
  filter_upwards [eventually_ge_atTop N,no] with i l bad
  have e : det (lift Y) i = c^3*det (lift (X g u)) i := by
    unfold det
    rw [scale i l,scale (i+1) (by omega),scale (i+2) (by omega),scale (i+3) (by omega),
      scale (i+4) (by omega)]
    ring
  rw [e] at bad
  exact fun ne => bad (mul_ne_zero (pow_ne_zero _ cp.ne') ne)

#print axioms jump
#print axioms limit
#print axioms recurrent
#print axioms edge
#print axioms pairs
#print axioms seed
end HankelOrbit263
