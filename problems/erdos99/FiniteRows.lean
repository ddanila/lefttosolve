import StrictBound

namespace Erdos99Local

open Finset Metric Relation
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def distanceGraph (S : Finset Plane) (r : ℝ) : SimpleGraph S where
  Adj x y := x ≠ y ∧ dist (x : Plane) (y : Plane) = r
  symm := ⟨fun _ _ h => ⟨h.1.symm, dist_comm _ _ |>.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem row_count (S : Finset Plane) (r : ℝ) [DecidableRel (distanceGraph S r).Adj] :
    (((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = r).image
      (fun z => Sym2.mk z.1 z.2)).card = (distanceGraph S r).edgeFinset.card := by
  classical
  let val : S → Plane := Subtype.val
  rw [← card_image_of_injective (distanceGraph S r).edgeFinset
    (Sym2.map.injective (show Function.Injective val from Subtype.val_injective))]
  congr 1
  ext e
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨hp,ne,eq⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    refine mem_image.mpr ⟨s((⟨a,ha⟩ : S),(⟨b,hb⟩ : S)), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨fun h => ne (congrArg val h),eq⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    induction z using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at hz
      change a ≠ b ∧ dist (val a) (val b) = r at hz
      exact mem_image.mpr ⟨(val a,val b), mem_filter.mpr
        ⟨mem_product.mpr ⟨a.property,b.property⟩,fun h => hz.1 (Subtype.ext h),hz.2⟩,rfl⟩

theorem distance_connected (S : Finset Plane) (ne : S.Nonempty)
    (connected : ∀ p ∈ S, ∀ q ∈ S,
      ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) :
    (distanceGraph S 1).Connected := by
  have hne : Nonempty S := ne.to_subtype
  refine ⟨?_⟩
  intro a b
  have move {y : Plane} (h : ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) a.val y)
      (hy : y ∈ S) : (distanceGraph S 1).Reachable a ⟨y,hy⟩ := by
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail x y _ edge ih =>
      have ad : (distanceGraph S 1).Adj ⟨x,edge.1⟩ ⟨y,hy⟩ := by
        refine ⟨?_,edge.2.2⟩
        intro eq
        have same : x = y := congrArg Subtype.val eq
        have bad := edge.2.2
        simp [same] at bad
      exact (ih edge.1).trans ad.reachable
  exact move (connected a a.property b b.property) b.property

theorem finite_diameter_pair (S : Finset Plane) (large : 2 ≤ diam (S : Set Plane)) :
    ∃ a b : S, a ≠ b ∧ dist a.val b.val = diam (S : Set Plane) := by
  classical
  have ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at large
    norm_num at large
  obtain ⟨⟨a,b⟩,hab,best⟩ := exists_max_image (S ×ˢ S) (fun z => dist z.1 z.2) (ne.product ne)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have d : dist a b = diam (S : Set Plane) :=
    le_antisymm (dist_le_diam_of_mem S.finite_toSet.isBounded ha hb)
      (diam_le_of_forall_dist_le dist_nonneg fun x hx y hy => best (x,y) (mem_product.mpr ⟨hx,hy⟩))
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_,d⟩
  intro eq
  have same : a = b := congrArg Subtype.val eq
  rw [same, dist_self] at d
  linarith

def finiteTarget : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let rows (S : Finset E) (d : ℝ) : ℕ := by
    classical
    exact (((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = d).image
      (fun z => Sym2.mk z.1 z.2)).card
  ∀ S : Finset E,
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) →
    (¬ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (¬ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧
      dist p q = diam (S : Set E) ∧ dist p r = diam (S : Set E)) →
    (∀ p ∈ S, ∀ q ∈ S, ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) →
    2 ≤ diam (S : Set E) → rows S 1 + rows S (diam (S : Set E)) + 2 < 2 * S.card

theorem finite_mixed_bound : finiteTarget := by
  classical
  unfold finiteTarget
  intro E rows S sep free matchD connected large
  let D := diam (S : Set Plane)
  let G := distanceGraph S 1
  let H := distanceGraph S D
  obtain ⟨a,b,ne,far⟩ := finite_diameter_pair S large
  have count (r : ℝ) : rows S r = (distanceGraph S r).edgeFinset.card := row_count S r
  rw [count, count, ← Fintype.card_coe S]
  change G.edgeFinset.card + H.edgeFinset.card + 2 < 2 * Fintype.card S
  by_cases size : 4 ≤ Fintype.card S
  · let L := Complex.orthonormalBasisOneI.repr.symm
    let p : S → ℂ := fun v => L v.val
    have distP (u v : S) : dist (p u) (p v) = dist u.val v.val := L.dist_map _ _
    let dart : H.Dart := ⟨(a,b),ne,far⟩
    apply strict_mixed_bound G H p (distance_connected S ⟨a,a.property⟩ connected) size
      _ _ _ _ _ dart
    · change 2 ≤ dist (p a) (p b)
      rwa [distP,far]
    · rintro ⟨x,y,z,h₁,h₂,h₃⟩
      exact free ⟨x,x.property,y,y.property,z,z.property,h₁.2,h₂.2,(dist_comm _ _).trans h₃.2⟩
    · intro x y
      rw [distP]
      refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
      intro he
      simp [he] at h
    · intro x y h
      rw [distP]
      exact sep x x.property y y.property (fun e => h (Subtype.ext e))
    · intro x y z hy hz
      by_contra h
      exact matchD ⟨x,x.property,y,y.property,z,z.property,fun e => h (Subtype.ext e),hy.2,hz.2⟩
    · intro x y h u
      rw [distP,distP,h.2]
      exact dist_le_diam_of_mem S.finite_toSet.isBounded u.property y.property
  · have dis : Disjoint G.edgeFinset H.edgeFinset := by
      apply disjoint_left.mpr
      intro e he hf
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset] at he hf
        have h : (1 : ℝ) = diam (S : Set Plane) := he.2.symm.trans hf.2
        linarith
    have bound := (G ⊔ H).card_edgeFinset_le_card_choose_two
    rw [SimpleGraph.edgeFinset_sup, card_union_of_disjoint dis] at bound
    have low : 1 < Fintype.card S := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨a,b,ne⟩⟩
    have cases : Fintype.card S = 2 ∨ Fintype.card S = 3 := by omega
    rcases cases with h | h <;> rw [h] at bound ⊢ <;> norm_num [Nat.choose] at bound <;> omega

#print axioms finite_mixed_bound
end Erdos99Local
