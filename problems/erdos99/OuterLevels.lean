import OuterTurns

namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

variable {V : Type*} {G : SimpleGraph V}

def SupportsWalk (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop) (s : ℝ) :=
  ∀ d, outer d →
    (∀ v, 0 ≤ turn s (dartVector p d) (p v - p d.fst)) ∧
    (∀ v, turn s (dartVector p d) (p v - p d.fst) = 0 → v = d.fst ∨ v = d.snd) ∧
    0 < turn s (dartVector p d) (dartVector p (f d))

/-- The two supporting edges supply two minimizers and two maximizers.
Consequently no intermediate corner can reverse the projection strictly. -/
theorem exterior_no_flip (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (noBack : ∀ d, outer d → (f d).snd ≠ d.fst)
    (s : ℝ) (support : SupportsWalk p f outer s)
    (a b : G.Dart) (ha : outer a) (hb : outer b) (opp : dartVector p b = -dartVector p a)
    (d : G.Dart) (hd : outer d) :
    let H := fun e => turn s (dartVector p a) (dartVector p e)
    ¬ (0 < H d ∧ H (f d) < 0) ∧ ¬ (H d < 0 ∧ 0 < H (f d)) := by
  apply turn_no_flip (support d hd).2.2
  intro t ht
  have candidate : ∃ v, v ≠ d.snd ∧ 0 ≤ t * turn s (dartVector p a) (p v - p d.snd) := by
    have low (c : G.Dart) (hc : outer c) :
        ∃ v, v ≠ d.snd ∧ turn s (dartVector p c) (p v - p d.snd) ≤ 0 := by
      have h := (support c hc).1 d.snd
      by_cases eq : c.fst = d.snd
      · refine ⟨c.snd, eq ▸ c.adj.ne.symm, ?_⟩
        rw [← eq]
        exact (turn_self s (dartVector p c)).le
      · exact ⟨c.fst,eq,by rw [← neg_sub,turn_neg_right]; exact neg_nonpos.mpr h⟩
    rcases ht with rfl | rfl
    · obtain ⟨v,hv,h⟩ := low b hb
      rw [opp,turn_neg,neg_nonpos] at h
      exact ⟨v,hv,by rwa [one_mul]⟩
    · obtain ⟨v,hv,h⟩ := low a ha
      exact ⟨v,hv,by rwa [neg_one_mul,neg_nonneg]⟩
  obtain ⟨v,hv,h⟩ := candidate
  have eq : turn s (dartVector p d) (p v - p d.snd) =
      turn s (dartVector p d) (p v - p d.fst) := by
    rw [show p v - p d.snd = p v - p d.fst - dartVector p d by unfold dartVector; abel,
      turn_sub,turn_self,sub_zero]
  have next := support (f d) ((step d).mpr hd)
  have he := next.1 v
  rw [link] at he
  refine ⟨p v - p d.snd, eq.symm ▸ (support d hd).1 v, he, ?_, h⟩
  rw [eq]
  rcases (support d hd).1 v |>.eq_or_lt with z | pos
  · have fst := ((support d hd).2.1 v z.symm).resolve_right hv
    right
    refine lt_of_le_of_ne he fun bad => ?_
    have hit := next.2.1 v (by rw [link]; exact bad.symm)
    rw [link] at hit
    exact noBack d hd ((hit.resolve_left hv).symm.trans fst)
  · exact Or.inl pos

/-- On a rising edge the tail has the lower potential. Include the
negative parallel edge at the end of the rising arc. -/
noncomputable def arcLevel (s : ℝ) (u v : ℂ) : ℝ := by
  classical
  exact if 0 < turn s u v ∨ v = -u then 1 else 0

theorem arcLevel_step {s : ℝ} (hs : s ≠ 0) {u v w : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (corner : 0 < turn s v w)
    (noFlip : ¬ (0 < turn s u v ∧ turn s u w < 0) ∧
      ¬ (turn s u v < 0 ∧ 0 < turn s u w)) :
    arcLevel s u w - arcLevel s u v = directionWeight u v := by
  classical
  have ne : u ≠ -u := by
    intro h
    have eq : u = 0 := by linear_combination h / 2
    simp [eq] at hu
  by_cases same : v = u
  · subst v
    simp [arcLevel,directionWeight,ne,corner]
  by_cases opp : v = -u
  · subst v
    rw [turn_neg] at corner
    have neg := neg_pos.mp corner
    have diff : w ≠ -u := by intro h; simp [h] at neg
    simp [arcLevel,directionWeight,ne.symm,diff,not_lt.mpr neg.le]
  have nz : turn s u v ≠ 0 := fun h =>
    (turn_zero_unit hs hu hv h).elim same opp
  have iff : (0 < turn s u w ∨ w = -u) ↔ 0 < turn s u v := by
    rcases lt_or_gt_of_ne nz with h | h
    · have le : turn s u w ≤ 0 := le_of_not_gt fun hw' => noFlip.2 ⟨h,hw'⟩
      have diff : w ≠ -u := by
        intro eq
        rw [eq,turn_neg_right,turn_skew,neg_neg] at corner
        exact (not_lt_of_ge h.le) corner
      simp [not_lt.mpr le,not_lt.mpr h.le,diff]
    · have le : 0 ≤ turn s u w := le_of_not_gt fun hw' => noFlip.1 ⟨h,hw'⟩
      refine iff_of_true ?_ h
      rcases le.eq_or_lt with eq | pos
      · right
        apply (turn_zero_unit hs hu hw eq.symm).resolve_left
        intro same'
        rw [same',turn_skew] at corner
        linarith
      · exact .inl pos
  simp [arcLevel,directionWeight,same,opp,iff]

#print axioms exterior_no_flip
#print axioms arcLevel_step

theorem arcLevel_opposite {s : ℝ} {u v : ℂ} (nz : turn s u v ≠ 0) :
    arcLevel s u v ≠ arcLevel s u (-v) := by
  have n₁ : v ≠ u := fun h => nz (by simp [h])
  have n₂ : v ≠ -u := fun h => nz (by simp [h])
  rcases lt_or_gt_of_ne nz with h | h
  · simp [arcLevel, n₁, n₂, h, not_lt.mpr h.le]
  · simp [arcLevel, n₁, n₂, h, not_lt.mpr h.le]

/-- On the exterior the potential plus the arc indicator is constant.
Opposite edges in a transverse direction therefore have distinct levels. -/
theorem opposite_levels [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → f.SameCycle d e)
    (noBack : ∀ d, outer d → (f d).snd ≠ d.fst)
    (s : ℝ) (hs : s ≠ 0) (support : SupportsWalk p f outer s)
    (unit : ∀ e : G.Dart, ‖dartVector p e‖ = 1)
    (a b : G.Dart) (ha : outer a) (hb : outer b) (opp : dartVector p b = -dartVector p a)
    (P : V → ℝ)
    (level : ∀ e : G.Dart, P e.fst - P e.snd = directionWeight (dartVector p a) (dartVector p e))
    (d e : G.Dart) (hd : outer d) (he : outer e) (rev : dartVector p e = -dartVector p d)
    (nz : turn s (dartVector p a) (dartVector p d) ≠ 0) : P d.fst ≠ P e.snd := by
  let L (x : G.Dart) := arcLevel s (dartVector p a) (dartVector p x)
  have changeL (x : G.Dart) (hx : outer x) : P (f x).fst + L (f x) = P x.fst + L x := by
    have h : L (f x) - L x = directionWeight (dartVector p a) (dartVector p x) :=
      arcLevel_step hs (unit a) (unit x) (unit (f x)) (support x hx).2.2
        (exterior_no_flip p f outer link step noBack s support a b ha hb opp x hx)
    rw [link]
    linarith [level x]
  have along (n : ℕ) : outer (f^[n] d) ∧ P (f^[n] d).fst + L (f^[n] d) = P d.fst + L d := by
    induction n with
    | zero => exact ⟨hd,rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(step _).mpr ih.1, (changeL _ ih.1).trans ih.2⟩
  obtain ⟨n, hn⟩ := (cycle d e hd he).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  have equal := (along n).2
  rw [hn] at equal
  have ne : L d ≠ L e := by unfold L; rw [rev]; exact arcLevel_opposite nz
  have n₁ : dartVector p e ≠ dartVector p a := by
    intro h
    apply nz
    rw [show dartVector p d = -dartVector p a by rw [← h,rev,neg_neg]]
    simp
  have n₂ : dartVector p e ≠ -dartVector p a := by
    intro h
    apply nz
    rw [neg_injective (rev.symm.trans h)]
    simp
  have h := level e
  simp only [directionWeight, if_neg n₁, if_neg n₂, sub_zero] at h
  intro eq
  apply ne
  linarith

#print axioms opposite_levels
end Erdos99Local
