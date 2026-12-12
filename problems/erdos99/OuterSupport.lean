import OppositeDarts

namespace Erdos99Local

open SimpleGraph Set
open scoped InnerProductSpace

/-- Signed transverse coordinate relative to an oriented line. -/
noncomputable def transverse (a b z : ℂ) : ℝ := ((z - a) / (b - a)).im

/-- The line through two exposed points meets the drawing only
between those points. -/
theorem exposed_chord {a b q u v : ℂ} (ne : a ≠ b)
    (ua : ⟪b - a, u⟫_ℝ < 0) (vb : ⟪a - b, v⟫_ℝ < 0)
    (hu : ⟪q - a, u⟫_ℝ ≤ 0) (hv : ⟪q - b, v⟫_ℝ ≤ 0)
    (line : transverse a b q = 0) : q ∈ segment ℝ a b := by
  let t := ((q - a) / (b - a)).re
  have real : (t : ℂ) = (q - a) / (b - a) := by
    apply Complex.ext
    · rfl
    · exact line.symm
  have eq : q - a = t • (b - a) := by
    rw [Complex.real_smul, real, div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
  have eq' : q - b = (1 - t) • (a - b) := by
    rw [sub_smul, one_smul, ← neg_sub b a, smul_neg, ← eq]
    abel
  rw [eq, real_inner_smul_left] at hu
  rw [eq', real_inner_smul_left] at hv
  rw [segment_eq_image_lineMap]
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · exact nonneg_of_mul_nonpos_left hu ua
  · exact sub_nonneg.mp (nonneg_of_mul_nonpos_left hv vb)
  · rw [AffineMap.lineMap_apply_module', ← eq, sub_add_cancel]

variable {V : Type*} {G : SimpleGraph V}

/-- The endpoints of a disjoint edge have strictly matching signs
relative to the line of an exposed contact edge. -/
theorem disjoint_edge_side (p : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (d e : G.Dart) (away : d.fst ≠ e.fst ∧ d.fst ≠ e.snd ∧ d.snd ≠ e.fst ∧ d.snd ≠ e.snd)
    (exposed : ∀ a ∈ ({d.fst,d.snd} : Set V), ∃ u : ℂ,
      ∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0) :
    let L := transverse (p d.fst) (p d.snd)
    (0 < L (p e.fst) → 0 < L (p e.snd)) ∧
    (L (p e.fst) < 0 → L (p e.snd) < 0) := by
  intro L
  have inj : Function.Injective p := by
    intro x y he
    by_contra h
    have bad := separated h
    norm_num [he] at bad
  have miss (q : ℂ) (hq : q ∈ segment ℝ (p e.fst) (p e.snd)) : L q ≠ 0 := by
    intro line
    have support (a : V) (ha : a ∈ ({d.fst,d.snd} : Set V)) :
        ∃ u : ℂ, (∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0) ∧ ⟪q - p a, u⟫_ℝ ≤ 0 := by
      obtain ⟨u, hu⟩ := exposed a ha
      refine ⟨u, hu, ?_⟩
      have bound (w : V) : ⟪p w, u⟫_ℝ ≤ ⟪p a, u⟫_ℝ := by
        by_cases h : w = a
        · rw [h]
        · simpa only [inner_sub_left, sub_nonpos] using (hu w h).le
      obtain ⟨s,t,hs,ht,sum,eq⟩ := hq
      rw [← eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_left (bound e.fst) hs,
        mul_le_mul_of_nonneg_left (bound e.snd) ht, congrArg (· * ⟪p a,u⟫_ℝ) sum]
    obtain ⟨u, hu, uq⟩ := support d.fst (by simp)
    obtain ⟨v, hv, vq⟩ := support d.snd (by simp)
    have h := exposed_chord (inj.ne d.adj.ne) (hu _ d.adj.ne.symm) (hv _ d.adj.ne) uq vq line
    have cross := contact_segments_meet_at_vertex (unit d.adj) (unit e.adj) (by
      intro x hx y hy ne
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        exact separated (fun he => ne (congrArg p he))) (by
      simp only [inj.eq_iff]; tauto) h hq
    rcases cross with ⟨rfl | rfl, he⟩ <;> simp only [inj.eq_iff] at he <;> tauto
  have cont : Continuous L := by unfold L transverse; fun_prop
  have conn := (convex_segment (p e.fst) (p e.snd)).isPreconnected
  constructor
  · intro hp
    by_contra! hn
    obtain ⟨q,hq,eq⟩ := conn.intermediate_value (right_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) cont.continuousOn (show 0 ∈ Icc _ _ from ⟨hn,hp.le⟩)
    exact miss q hq eq
  · intro hn
    by_contra! hp
    obtain ⟨q,hq,eq⟩ := conn.intermediate_value (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _) cont.continuousOn (show 0 ∈ Icc _ _ from ⟨hn.le,hp⟩)
    exact miss q hq eq

#print axioms disjoint_edge_side

/-- The only vertices on the exposed chord line are its endpoints. -/
theorem exposed_chord_vertex (p : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (d : G.Dart) (exposed : ∀ a ∈ ({d.fst,d.snd} : Set V), ∃ u : ℂ,
      ∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0)
    (w : V) (line : transverse (p d.fst) (p d.snd) (p w) = 0) :
    w = d.fst ∨ w = d.snd := by
  by_contra! h
  obtain ⟨u,hu⟩ := exposed d.fst (by simp)
  obtain ⟨v,hv⟩ := exposed d.snd (by simp)
  have ne : p d.fst ≠ p d.snd := by
    intro eq
    have bad := unit d.adj
    simp [eq] at bad
  have seg := exposed_chord ne (hu _ d.adj.ne.symm) (hv _ d.adj.ne)
    (hu w h.1).le (hv w h.2).le line
  rcases contact_segment_vertex (unit d.adj) (fun _ => separated h.1) seg with eq | eq
  · have bad := separated h.1
    norm_num [eq] at bad
  · have bad := separated h.2
    norm_num [eq] at bad

/-- On a single exterior walk visiting each exposed vertex once,
the rest of the walk stays strictly on one side of any chosen edge. -/
theorem exterior_support [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : G.Dart → Prop)
    (step : ∀ d, outer (faceSuccessor rotation d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → (faceSuccessor rotation).SameCycle d e)
    (unique : ∀ d e, outer d → outer e → d.fst = e.fst → d = e)
    (expose : ∀ d, outer d → ∃ u : ℂ, ∀ w, w ≠ d.fst → ⟪p w - p d.fst, u⟫_ℝ < 0)
    (d : G.Dart) (hd : outer d) :
    let L := transverse (p d.fst) (p d.snd)
    (∀ e, outer e → 0 ≤ L (p e.fst)) ∨ (∀ e, outer e → L (p e.fst) ≤ 0) := by
  intro L
  let f := faceSuccessor rotation
  have next (e : G.Dart) (he : outer e) : outer (f e) := (step e).mpr he
  have exposed : ∀ a ∈ ({d.fst,d.snd} : Set V), ∃ u : ℂ,
      ∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0 := by
    intro a ha
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact expose d hd
    · exact expose (f d) (next d hd)
  have zeroA : L (p d.fst) = 0 := by simp [L, transverse]
  have zeroB : L (p d.snd) = 0 := by
    have ne : p d.snd - p d.fst ≠ 0 := sub_ne_zero.mpr (by
      intro h
      have bad := unit d.adj
      simp [h] at bad)
    simp [L, transverse, ne]
  have propagate (P : ℝ → Prop) (zero : P 0) (initial : P (L (p (f d).snd)))
      (move : ∀ e : G.Dart, d.fst ≠ e.fst ∧ d.fst ≠ e.snd ∧ d.snd ≠ e.fst ∧ d.snd ≠ e.snd →
        L (p e.fst) ≠ 0 → P (L (p e.fst)) → P (L (p e.snd))) :
      ∀ e, outer e → P (L (p e.fst)) := by
    intro e he
    obtain ⟨n, hn⟩ := (cycle d e hd he).exists_nat_pow_eq
    have iterate (k : ℕ) : outer (f^[k] d) ∧ P (L (p (f^[k] d).fst)) := by
      induction k with
      | zero => exact ⟨hd, zeroA.symm ▸ zero⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        let a := f^[k] d
        refine ⟨next a ih.1, ?_⟩
        change P (L (p a.snd))
        by_cases h : d.fst = a.snd
        · rwa [← h, zeroA]
        by_cases j : d.snd = a.snd
        · rwa [← j, zeroB]
        by_cases l : d.fst = a.fst
        · exact (j (congrArg (fun t : G.Dart => t.snd) (unique d a hd ih.1 l))).elim
        by_cases m : d.snd = a.fst
        · rw [← unique (f d) a (next d hd) ih.1 m]
          exact initial
        refine move a ⟨l,h,m,j⟩ (fun heq => ?_) ih.2
        exact (exposed_chord_vertex p unit separated d exposed _ heq).elim
          (Ne.symm l) (Ne.symm m)
    rw [← hn, Equiv.Perm.coe_pow]
    exact (iterate n).2
  rcases le_total 0 (L (p (f d).snd)) with pos | neg
  · left
    exact propagate (0 ≤ ·) le_rfl pos fun e away ne h =>
      ((disjoint_edge_side p unit separated d e away exposed).1 (lt_of_le_of_ne h ne.symm)).le
  · right
    exact propagate (· ≤ 0) le_rfl neg fun e away ne h =>
      ((disjoint_edge_side p unit separated d e away exposed).2 (lt_of_le_of_ne h ne)).le

#print axioms exterior_support

open scoped ComplexConjugate

theorem transverse_eq_inner (a b z : ℂ) (unit : dist a b = 1) :
    transverse a b z = ⟪z - a, Complex.I * (b - a)⟫_ℝ := by
  have norm : ‖b - a‖ = 1 := by rw [← dist_eq_norm, _root_.dist_comm, unit]
  rw [transverse, div_eq_mul_inv, Complex.inv_eq_conj norm, real_inner_comm]
  change ((z - a) * conj (b - a)).im = ((z - a) * conj (Complex.I * (b - a))).re
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A supporting inequality on exterior darts extends to the full
drawing, since a maximizer of any nonzero projection is exterior. -/
theorem exterior_support_all [Fintype V] (p : V → ℂ) (outer : G.Dart → Prop)
    (top : ∀ a : V, ∀ u : ℂ, u ≠ 0 → (∀ w, ⟪p w - p a, u⟫_ℝ ≤ 0) →
      ∃ d, outer d ∧ d.fst = a)
    (d : G.Dart) (unit : dist (p d.fst) (p d.snd) = 1)
    (side : (∀ e, outer e → 0 ≤ transverse (p d.fst) (p d.snd) (p e.fst)) ∨
      (∀ e, outer e → transverse (p d.fst) (p d.snd) (p e.fst) ≤ 0)) :
    let N := Complex.I * dartVector p d
    (∀ v, 0 ≤ ⟪p v - p d.fst, N⟫_ℝ) ∨ (∀ v, ⟪p v - p d.fst, N⟫_ℝ ≤ 0) := by
  classical
  intro N
  have ne : N ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (by
    intro h
    simp [h] at unit))
  have bound (u : ℂ) (hu : u ≠ 0) (h : ∀ e, outer e → ⟪p e.fst - p d.fst, u⟫_ℝ ≤ 0) :
      ∀ v, ⟪p v - p d.fst, u⟫_ℝ ≤ 0 := by
    obtain ⟨a, _, best⟩ := Finset.exists_max_image Finset.univ (fun w => ⟪p w,u⟫_ℝ)
      ⟨d.fst, Finset.mem_univ _⟩
    obtain ⟨e, he, rfl⟩ := top a u hu (fun w => by
      rw [inner_sub_left, sub_nonpos]; exact best w (Finset.mem_univ _))
    intro v
    rw [inner_sub_left, sub_nonpos]
    exact (best v (Finset.mem_univ _)).trans (by simpa only [inner_sub_left, sub_nonpos] using h e he)
  simp only [transverse_eq_inner _ _ _ unit] at side
  rcases side with pos | neg
  · left
    have h := bound (-N) (neg_ne_zero.mpr ne) (fun e he => by
      rw [inner_neg_right, neg_nonpos]; exact pos e he)
    simpa only [inner_neg_right, neg_nonpos] using h
  · exact Or.inr (bound N ne neg)

#print axioms exterior_support_all
end Erdos99Local
