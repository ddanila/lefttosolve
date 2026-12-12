import FaceWalks

namespace Erdos99Local

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Vertex differences are orthogonal to functions constant on face walks. -/
theorem sum_vertex_face (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (p : V → ℝ) (q : G.Dart → ℝ) (step : ∀ d, q (faceSuccessor rotation d) = q d) :
    ∑ d : G.Dart, (p d.fst - p d.snd) * q d = 0 := by
  simp only [sub_mul, sum_sub_distrib]
  have h := Equiv.sum_comp (faceSuccessor rotation) (fun d => p d.fst * q d)
  simp only [step, faceSuccessor_fst] at h
  exact sub_eq_zero.mpr h.symm

/-- A face difference orthogonal to its defining label vanishes. -/
theorem zero_face_difference (g q : G.Dart → ℝ)
    (rev : ∀ d, g d.symm = -g d)
    (h : ∀ d, g d = q d - q d.symm)
    (zero : ∑ d, g d * q d = 0) : ∀ d, g d = 0 := by
  have flip := Equiv.sum_comp (Dart.symm_involutive (G := G)).toPerm (fun d => g d * q d)
  have other : ∑ d, g d * q d.symm = 0 := by
    change ∑ d : G.Dart, g d.symm * q d.symm = ∑ d, g d * q d at flip
    simpa only [rev, neg_mul, sum_neg_distrib, zero, neg_eq_zero] using flip
  have sq : ∑ d, (g d)^2 = 0 := by
    calc
      _ = ∑ d, g d * (q d - q d.symm) := by
        apply sum_congr rfl
        intro d _
        rw [← h, pow_two]
      _ = 0 := by simp only [mul_sub, sum_sub_distrib, zero, other, sub_zero]
  intro d
  exact sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sq d (mem_univ _))

/-- A vertex difference that is also a face difference vanishes. -/
theorem zero_common_difference (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (p : V → ℝ) (q : G.Dart → ℝ) (step : ∀ d, q (faceSuccessor rotation d) = q d)
    (h : ∀ d : G.Dart, p d.fst - p d.snd = q d - q d.symm) :
    ∀ d : G.Dart, p d.fst = p d.snd := by
  let g (d : G.Dart) := p d.fst - p d.snd
  have zero : ∑ d, g d * q d = 0 := sum_vertex_face rotation p q step
  exact fun d => sub_eq_zero.mp (zero_face_difference g q
    (fun _ => (neg_sub _ _).symm) h zero d)

omit [Fintype V] [DecidableRel G.Adj] in
/-- A label constant under face successor and reversal is constant on
all darts, by transitivity at vertices and connectivity. -/
theorem dart_label_constant (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (q : G.Dart → ℝ) (step : ∀ d, q (faceSuccessor rotation d) = q d)
    (rev : ∀ d, q d = q d.symm) (a b : G.Dart) : q a = q b := by
  have localEq (v : V) (x y : G.neighborSet v) :
      q (G.dartOfNeighborSet v x) = q (G.dartOfNeighborSet v y) := by
    obtain ⟨n, rfl⟩ := orbit v x y
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((rev _).trans (step _).symm)
  have same (d e : G.Dart) (h : d.fst = e.fst) : q d = q e := by
    rcases d with ⟨⟨u,v⟩,hu⟩
    rcases e with ⟨⟨w,z⟩,hw⟩
    change u = w at h
    subst w
    exact localEq u ⟨v,hu⟩ ⟨z,hw⟩
  have travel {u v : V} (walk : G.Walk u v) (d : G.Dart) (hd : d.fst = u)
      (hv : b.fst = v) : q d = q b := by
    induction walk generalizing d with
    | nil => exact same d b (hd.trans hv.symm)
    | @cons x y z h _ ih =>
      let e : G.Dart := ⟨(x,y),h⟩
      exact (same d e hd).trans ((rev e).trans (ih e.symm rfl hv))
  exact travel (conn a.fst b.fst).some a rfl rfl

#print axioms zero_common_difference
#print axioms dart_label_constant

/-- The vertex and face differences, together with a symmetric edge
value, embed into dart functions once two additive constants are fixed. -/
theorem rotation_euler_upper (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] (region : G.Dart → C) (onto : Function.Surjective region)
    (step : ∀ d, region (faceSuccessor rotation d) = region d)
    (base : G.Dart) :
    Fintype.card V + Fintype.card C ≤ G.edgeFinset.card + 2 ∧
    (G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C →
      ∀ w : G.Dart → ℝ, (∀ d, w d.symm = -w d) →
      ∃ (p : V → ℝ) (q : C → ℝ), q (region base) = 0 ∧
        ∀ d : G.Dart, p d.fst - p d.snd - w d = q (region d) - q (region d.symm)) := by
  classical
  let edge (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  let L : ((V → ℝ) × (C → ℝ) × (G.edgeSet → ℝ)) →ₗ[ℝ] ((G.Dart → ℝ) × ℝ × ℝ) :=
    { toFun := fun x => (fun d => x.1 d.fst - x.1 d.snd -
          (x.2.1 (region d) - x.2.1 (region d.symm)) + x.2.2 (edge d),
        x.1 base.fst, x.2.1 (region base))
      map_add' := by
        intro x y
        apply Prod.ext
        · funext d; simp; ring
        · rfl
      map_smul' := by
        intro r x
        apply Prod.ext
        · funext d; simp; ring
        · rfl }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨p,q,z⟩ h
    have eq (d : G.Dart) :
        p d.fst - p d.snd - (q (region d) - q (region d.symm)) + z (edge d) = 0 :=
      congrArg (fun x => x.1 d) h
    have zp : p base.fst = 0 := congrArg (fun x => x.2.1) h
    have zq : q (region base) = 0 := congrArg (fun x => x.2.2) h
    have ze (d : G.Dart) : z (edge d) = 0 := by
      have flip := eq d.symm
      rw [show edge d.symm = edge d from Subtype.ext d.edge_symm] at flip
      change p d.snd - p d.fst - (q (region d.symm) - q (region d)) + z (edge d) = 0 at flip
      linarith [eq d]
    have diff (d : G.Dart) : p d.fst - p d.snd = q (region d) - q (region d.symm) := by
      linarith [eq d, ze d]
    have qs (d : G.Dart) : q (region (faceSuccessor rotation d)) = q (region d) :=
      congrArg q (step d)
    have flat := zero_common_difference rotation p (q ∘ region) qs diff
    have walkEq {a b : V} (w : G.Walk a b) : p a = p b := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (flat ⟨(_, _), h⟩).trans ih
    have rev (d : G.Dart) : q (region d) = q (region d.symm) := by
      linarith [flat d, diff d]
    have ep : p = 0 := funext fun v => (walkEq (conn v base.fst).some).trans zp
    have eq' : q = 0 := by
      funext c
      obtain ⟨d, rfl⟩ := onto c
      exact (dart_label_constant conn rotation orbit (q ∘ region) qs rev d base).trans zq
    have ez : z = 0 := by
      funext e
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ a b => exact ze ⟨(a,b),he⟩
    rw [ep, eq', ez]
    rfl
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    G.dart_card_eq_twice_card_edges, G.card_edgeSet] at dim
  refine ⟨by omega, ?_⟩
  intro lower w rev
  have sur : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
    simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      G.dart_card_eq_twice_card_edges, G.card_edgeSet]
    omega
  obtain ⟨⟨p,q,z⟩, h⟩ := sur (w,0,0)
  have eq (d : G.Dart) :
      p d.fst - p d.snd - (q (region d) - q (region d.symm)) + z (edge d) = w d :=
    congrArg (fun x => x.1 d) h
  refine ⟨p, q, congrArg (fun x => x.2.2) h, fun d => ?_⟩
  have flip := eq d.symm
  rw [show edge d.symm = edge d from Subtype.ext d.edge_symm, rev] at flip
  change p d.snd - p d.fst - (q (region d.symm) - q (region d)) + z (edge d) = -w d at flip
  linarith [eq d]

#print axioms rotation_euler_upper

/-- If two walks carry one label, assigning a fresh label to just one
walk violates the upper bound. -/
theorem one_walk_per_region (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] (region : G.Dart → C) (onto : Function.Surjective region)
    (step : ∀ d, region (faceSuccessor rotation d) = region d)
    (same : ∀ d e, (faceSuccessor rotation).SameCycle d e → region d = region e)
    (lower : G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C)
    (a b : G.Dart) (eq : region a = region b) : (faceSuccessor rotation).SameCycle a b := by
  classical
  by_contra diff
  let f := faceSuccessor rotation
  let split (d : G.Dart) : Option C := if f.SameCycle a d then none else some (region d)
  have covers : Function.Surjective split := by
    rintro (_ | c)
    · exact ⟨a, by simp [split, Equiv.Perm.SameCycle.rfl]⟩
    · obtain ⟨d, rfl⟩ := onto c
      by_cases h : f.SameCycle a d
      · exact ⟨b, by rw [← same a d h, eq]; simp [split, f, diff]⟩
      · exact ⟨d, by simp [split, h]⟩
  have stable (d : G.Dart) : split (faceSuccessor rotation d) = split d := by
    simp [split, f, Equiv.Perm.sameCycle_apply_right, step]
  have upper := (rotation_euler_upper conn rotation orbit split covers stable a).1
  rw [Fintype.card_option] at upper
  omega

#print axioms one_walk_per_region

/-- A signed dart weight that cancels on opposite sides of every
non-exterior quadrilateral integrates to a vertex potential. -/
theorem integrate_dart_weight (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] (region : G.Dart → C) (onto : Function.Surjective region)
    (step : ∀ d, region (faceSuccessor rotation d) = region d)
    (lower : G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C)
    (outer : C) (w : G.Dart → ℝ) (rev : ∀ d, w d.symm = -w d)
    (cancel : ∀ d, region d ≠ outer → w (faceSuccessor rotation (faceSuccessor rotation d)) = -w d) :
    ∃ p : V → ℝ, ∀ d : G.Dart, p d.fst - p d.snd = w d := by
  obtain ⟨base, rfl⟩ := onto outer
  obtain ⟨p,q,z,h⟩ := (rotation_euler_upper conn rotation orbit region onto step base).2 lower w rev
  let f := faceSuccessor rotation
  let Q := q ∘ region
  have stable (d : G.Dart) : Q (f d) = Q d := congrArg q (step d)
  have orth : ∑ d, w d * Q d = 0 := by
    have swap (d : G.Dart) : w (f (f d)) * Q (f (f d)) = -(w d * Q d) := by
      rw [stable, stable]
      by_cases he : region d = region base
      · simp [Q, he, z]
      · rw [show w (f (f d)) = -w d from cancel d he, neg_mul]
    have perm := Equiv.sum_comp (f.trans f) (fun d => w d * Q d)
    change ∑ d, w (f (f d)) * Q (f (f d)) = ∑ d, w d * Q d at perm
    simp only [swap, sum_neg_distrib] at perm
    linarith
  let g (d : G.Dart) := p d.fst - p d.snd - w d
  have flip (d : G.Dart) : g d.symm = -g d := by
    change p d.snd - p d.fst - w d.symm = -(p d.fst - p d.snd - w d)
    rw [rev]; ring
  have zero : ∑ d, g d * Q d = 0 := by
    simp only [g, sub_mul, sum_sub_distrib]
    have aux := sum_vertex_face rotation p Q stable
    simp only [sub_mul, sum_sub_distrib] at aux
    linarith
  exact ⟨p, fun d => sub_eq_zero.mp (zero_face_difference g Q flip h zero d)⟩

#print axioms integrate_dart_weight
end Erdos99Local
