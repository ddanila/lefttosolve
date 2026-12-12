import Mathlib

namespace Erdos99Local

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private def dartNeighbors : G.Dart ≃ Σ v, G.neighborSet v where
  toFun d := ⟨d.fst, d.snd, d.adj⟩
  invFun s := G.dartOfNeighborSet s.1 s.2
  left_inv d := by cases d; rfl
  right_inv s := by cases s; rfl

/-- Traverse a dart, then take the successor of its reverse in the local
cyclic order at the arrival vertex. -/
def faceSuccessor (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) : Equiv.Perm G.Dart :=
  ((Dart.symm_involutive.toPerm.trans dartNeighbors).trans
    (Equiv.sigmaCongrRight rotation)).trans dartNeighbors.symm

@[simp]
theorem faceSuccessor_fst (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    (faceSuccessor rotation d).fst = d.snd := rfl

@[simp]
theorem faceSuccessor_snd (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    (faceSuccessor rotation d).snd = (rotation d.snd ⟨d.fst, d.adj.symm⟩).val := rfl

theorem faceSuccessor_ne (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    faceSuccessor rotation d ≠ d := by
  intro h
  exact d.snd_ne_fst ((faceSuccessor_fst rotation d).symm.trans (congrArg (fun e : G.Dart => e.fst) h))

/-- A three-dart face walk exhibits a triangle in the contact graph. -/
theorem triangle_of_faceSuccessor_three (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (d : G.Dart) (h : faceSuccessor rotation (faceSuccessor rotation (faceSuccessor rotation d)) = d) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  let e := faceSuccessor rotation d
  let f := faceSuccessor rotation e
  have he : e.fst = d.snd := faceSuccessor_fst rotation d
  have hf : f.fst = e.snd := faceSuccessor_fst rotation e
  have hend : f.snd = d.fst := by
    rw [← faceSuccessor_fst rotation f, h]
  exact ⟨d.fst, d.snd, e.snd, d.adj, he ▸ e.adj, hf ▸ hend ▸ f.adj⟩

/-- A two-dart face walk runs along a single edge twice. When each local
rotation has no fixed point at vertices of degree greater than one,
neither endpoint has any other neighbor. -/
theorem isolated_edge_of_faceSuccessor_two (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (hrotation : ∀ v (x : G.neighborSet v), rotation v x = x → ∀ y, y = x)
    (d : G.Dart) (h : faceSuccessor rotation (faceSuccessor rotation d) = d) :
    (∀ x, G.Adj d.fst x → x = d.snd) ∧ (∀ x, G.Adj d.snd x → x = d.fst) := by
  let e := faceSuccessor rotation d
  have he : e = d.symm := by
    apply Dart.ext
    apply Prod.ext
    · exact faceSuccessor_fst rotation d
    · exact (faceSuccessor_fst rotation e).symm.trans (congrArg (fun e : G.Dart => e.fst) h)
  have he' : faceSuccessor rotation d.symm = d := by
    change faceSuccessor rotation e = d at h
    simpa only [he] using h
  constructor
  · intro x hx
    have fixed : rotation d.fst ⟨d.snd, d.adj⟩ = ⟨d.snd, d.adj⟩ :=
      Subtype.ext (congrArg (fun e : G.Dart => e.snd) he')
    exact congrArg Subtype.val (hrotation d.fst _ fixed ⟨x, hx⟩)
  · intro x hx
    have fixed : rotation d.snd ⟨d.fst, d.adj.symm⟩ = ⟨d.fst, d.adj.symm⟩ :=
      Subtype.ext (congrArg (fun e : G.Dart => e.snd) he)
    exact congrArg Subtype.val (hrotation d.snd _ fixed ⟨x, hx⟩)

/-- If a four-dart face walk returns to its first vertex after two
steps, its three vertices form a set closed under adjacency. The local
rotations are assumed to act transitively on each neighbor set. -/
theorem closed_three_of_faceSuccessor_four
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (d₀ d₁ d₂ d₃ : G.Dart)
    (h₀ : faceSuccessor rotation d₀ = d₁) (h₁ : faceSuccessor rotation d₁ = d₂)
    (h₂ : faceSuccessor rotation d₂ = d₃) (h₃ : faceSuccessor rotation d₃ = d₀)
    (hrepeated : d₀.fst = d₂.fst) :
    ∃ S : Finset V, S.card ≤ 3 ∧ d₀.fst ∈ S ∧
      ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
  classical
  have e₀ : d₁.fst = d₀.snd := h₀ ▸ faceSuccessor_fst rotation d₀
  have e₁ : d₂.fst = d₁.snd := h₁ ▸ faceSuccessor_fst rotation d₁
  have e₂ : d₃.fst = d₂.snd := h₂ ▸ faceSuccessor_fst rotation d₂
  have e₃ : d₀.fst = d₃.snd := h₃ ▸ faceSuccessor_fst rotation d₃
  have flip₀ : d₁ = d₀.symm := Dart.ext _ _
    (Prod.ext e₀ (e₁.symm.trans hrepeated.symm))
  have flip₂ : d₃ = d₂.symm := Dart.ext _ _
    (Prod.ext e₂ (e₃.symm.trans hrepeated))
  have leaf (d : G.Dart) (h : faceSuccessor rotation d = d.symm) :
      ∀ y, G.Adj d.snd y → y = d.fst := by
    let x : G.neighborSet d.snd := ⟨d.fst, d.adj.symm⟩
    have fixed : rotation d.snd x = x :=
      Subtype.ext (congrArg (fun e : G.Dart => e.snd) h)
    intro y hy
    obtain ⟨n, hn⟩ := orbit d.snd x ⟨y, hy⟩
    have hnx : (rotation d.snd)^[n] x = x := Function.IsFixedPt.iterate fixed n
    exact (congrArg Subtype.val (hnx.symm.trans hn)).symm
  have leaf₀ := leaf d₀ (h₀.trans flip₀)
  have leaf₂ := leaf d₂ (h₂.trans flip₂)
  let a := d₀.fst
  let b : G.neighborSet a := ⟨d₀.snd, d₀.adj⟩
  let c : G.neighborSet a := ⟨d₂.snd, by
    change G.Adj d₀.fst d₂.snd
    rw [hrepeated]
    exact d₂.adj⟩
  have bc : rotation a b = c := by
    apply Subtype.ext
    have h := flip₀ ▸ h₁
    exact congrArg (fun e : G.Dart => e.snd) h
  have cb : rotation a c = b := by
    have h := flip₂ ▸ h₃
    have hd : faceSuccessor rotation (G.dartOfNeighborSet d₂.snd
        ⟨a, c.property.symm⟩) = d₀ := by
      convert h using 2
      exact Dart.ext _ _ (Prod.ext rfl hrepeated)
    exact Subtype.ext (congrArg (fun e : G.Dart => e.snd) hd)
  have center (y : V) (hy : G.Adj a y) : y = b.val ∨ y = c.val := by
    obtain ⟨n, hn⟩ := orbit a b ⟨y, hy⟩
    have both : ∀ k : ℕ, (rotation a)^[k] b = b ∨ (rotation a)^[k] b = c := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · exact Or.inr ((congrArg (rotation a) h).trans bc)
        · exact Or.inl ((congrArg (rotation a) h).trans cb)
    rcases both n with h | h
    · exact Or.inl (congrArg Subtype.val (hn.symm.trans h))
    · exact Or.inr (congrArg Subtype.val (hn.symm.trans h))
  refine ⟨{a, b.val, c.val}, ?_, by simp [a], ?_⟩
  · exact Finset.card_le_three
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (center y hy)
    · exact Or.inl (leaf₀ y hy)
    · exact Or.inl ((leaf₂ y hy).trans hrepeated.symm)

/-- Four-edge face walks are simple in a connected graph with at
least four vertices and cyclic local rotations. -/
theorem faceSuccessor_four_distinct_vertices [Fintype V]
    (connected : G.Connected) (hcard : 4 ≤ Fintype.card V)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (d₀ d₁ d₂ d₃ : G.Dart)
    (h₀ : faceSuccessor rotation d₀ = d₁) (h₁ : faceSuccessor rotation d₁ = d₂)
    (h₂ : faceSuccessor rotation d₂ = d₃) (h₃ : faceSuccessor rotation d₃ = d₀) :
    Function.Injective ![d₀.fst, d₁.fst, d₂.fst, d₃.fst] := by
  classical
  have large {S : Finset V} {x : V} (hx : x ∈ S)
      (closed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S) : 4 ≤ S.card := by
    have stays {u v : V} (walk : G.Walk u v) : u ∈ S → v ∈ S := by
      induction walk with
      | nil => exact id
      | cons h _ ih => exact fun hm => ih (closed _ hm _ h)
    have full : S = Finset.univ := by
      ext v
      obtain ⟨walk⟩ := connected x v
      simp [stays walk hx]
    simpa [full] using hcard
  have e₀₂ : d₀.fst ≠ d₂.fst := by
    intro he
    obtain ⟨S, hS, hm, hc⟩ :=
      closed_three_of_faceSuccessor_four rotation orbit d₀ d₁ d₂ d₃ h₀ h₁ h₂ h₃ he
    exact (by have := large hm hc; omega : False)
  have e₁₃ : d₁.fst ≠ d₃.fst := by
    intro he
    obtain ⟨S, hS, hm, hc⟩ :=
      closed_three_of_faceSuccessor_four rotation orbit d₁ d₂ d₃ d₀ h₁ h₂ h₃ h₀ he
    exact (by have := large hm hc; omega : False)
  have adjacent {d e : G.Dart} (h : faceSuccessor rotation d = e) : d.fst ≠ e.fst := by
    rw [← h, faceSuccessor_fst]
    exact d.fst_ne_snd
  have e₀₁ := adjacent h₀
  have e₁₂ := adjacent h₁
  have e₂₃ := adjacent h₂
  have e₃₀ := adjacent h₃
  intro i j he
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    first | exact e₀₁ he | exact e₀₁ he.symm
          | exact e₀₂ he | exact e₀₂ he.symm
          | exact e₃₀ he | exact e₃₀ he.symm
          | exact e₁₂ he | exact e₁₂ he.symm
          | exact e₁₃ he | exact e₁₃ he.symm
          | exact e₂₃ he | exact e₂₃ he.symm

/-- The length recorded by a cycle factor really is a return time
for the face walk at each dart in that cycle. -/
theorem faceSuccessor_cycle_returns [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    {c : Equiv.Perm G.Dart} (hc : c ∈ (faceSuccessor rotation).cycleFactorsFinset)
    {d : G.Dart} (hd : d ∈ c.support) :
    (faceSuccessor rotation)^[c.support.card] d = d := by
  classical
  let σ := faceSuccessor rotation
  have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have he := (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff c hc d).mpr hd
  calc
    _ = (σ ^ c.support.card) d := by rw [Equiv.Perm.coe_pow]
    _ = (c ^ c.support.card) d := by rw [he, Equiv.Perm.cycleOf_pow_apply_self]
    _ = d := by rw [← hcycle.orderOf, pow_orderOf_eq_one, Equiv.Perm.one_apply]

#print axioms faceSuccessor_cycle_returns

/-- Once an exterior cycle is identified, the sum of all face lengths
counts the two darts of each edge. Euler's relation and the individual
face-length lower bounds then force equality face by face. -/
theorem faceSuccessor_count [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : Equiv.Perm G.Dart) (m : ℕ)
    (houter : outer ∈ (faceSuccessor rotation).cycleFactorsFinset)
    (heuler : G.edgeFinset.card + 1 = Fintype.card V +
      ((faceSuccessor rotation).cycleFactorsFinset.erase outer).card)
    (hends : 2 * m ≤ outer.support.card)
    (hbounded : ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer,
      4 ≤ c.support.card) :
    G.edgeFinset.card + m + 2 ≤ 2 * Fintype.card V ∧
      (G.edgeFinset.card + m + 2 = 2 * Fintype.card V →
        outer.support.card = 2 * m ∧
        ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer, c.support.card = 4) := by
  let σ := faceSuccessor rotation
  let bounded := σ.cycleFactorsFinset.erase outer
  let length (c : Equiv.Perm G.Dart) := c.support.card
  have full : σ.support = Finset.univ := by
    ext d
    simp [σ, faceSuccessor_ne]
  have total : ∑ c ∈ σ.cycleFactorsFinset, length c = 2 * G.edgeFinset.card := by
    calc
      _ = σ.cycleType.sum := rfl
      _ = σ.support.card := σ.sum_cycleType
      _ = _ := by rw [full, Finset.card_univ, G.dart_card_eq_twice_card_edges]
  have split : (∑ c ∈ bounded, length c) + length outer = 2 * G.edgeFinset.card :=
    (Finset.sum_erase_add _ _ houter).trans total
  have floor : (∑ _c ∈ bounded, (4 : ℕ)) = 4 * bounded.card := by
    simp [Nat.mul_comm]
  have hmin : (∑ _c ∈ bounded, (4 : ℕ)) ≤ ∑ c ∈ bounded, length c :=
    Finset.sum_le_sum hbounded
  change G.edgeFinset.card + 1 = Fintype.card V + bounded.card at heuler
  change 2 * m ≤ length outer at hends
  constructor
  · omega
  · intro equality
    have hexact : (∑ _c ∈ bounded, (4 : ℕ)) = ∑ c ∈ bounded, length c := by omega
    refine ⟨?_, ?_⟩
    · change length outer = 2 * m
      omega
    · intro c hc
      exact ((Finset.sum_eq_sum_iff_of_le hbounded).mp hexact c hc).symm

/-- Once the exterior walk visits all endpoints of the diameter
matching, it has at least twice as many slots as diameter pairs.
At equality every slot is a distinct diameter endpoint. -/
theorem exterior_slots_of_matching [Fintype V] [DecidableEq V]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (outer : Finset G.Dart)
    (covers : ∀ d : diameter.Dart, ∃ e ∈ outer, e.fst = d.fst) :
    2 * diameter.edgeFinset.card ≤ outer.card ∧
      (outer.card = 2 * diameter.edgeFinset.card →
        outer.image (fun e => e.fst) =
          Finset.univ.image (fun d : diameter.Dart => d.fst) ∧
        Set.InjOn (fun e : G.Dart => e.fst) outer) := by
  let ends := Finset.univ.image (fun d : diameter.Dart => d.fst)
  let visited := outer.image (fun e => e.fst)
  have injective : Function.Injective (fun d : diameter.Dart => d.fst) := by
    intro d e h
    change d.fst = e.fst at h
    apply Dart.ext
    exact Prod.ext h (matching d.adj (h.symm ▸ e.adj))
  have endsCard : ends.card = 2 * diameter.edgeFinset.card := by
    rw [show ends.card = Fintype.card diameter.Dart by
      exact (Finset.card_image_of_injective _ injective).trans Finset.card_univ]
    exact diameter.dart_card_eq_twice_card_edges
  have subset : ends ⊆ visited := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, he, heq⟩ := covers d
    exact Finset.mem_image.mpr ⟨e, he, heq⟩
  have h₁ := Finset.card_le_card subset
  have h₂ : visited.card ≤ outer.card := Finset.card_image_le
  constructor
  · omega
  · intro equality
    have eq : visited.card = ends.card := by omega
    exact ⟨(Finset.eq_of_subset_of_card_le subset eq.le).symm,
      Finset.injOn_of_card_image_eq (by
        change visited.card = outer.card
        omega)⟩

/-- The non-strict mixed bound and its equality structure follow
from the Euler relation and the two face-incidence bounds. -/
theorem mixed_count_of_face_cycles [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (outer : Equiv.Perm G.Dart)
    (houter : outer ∈ (faceSuccessor rotation).cycleFactorsFinset)
    (heuler : G.edgeFinset.card + 1 = Fintype.card V +
      ((faceSuccessor rotation).cycleFactorsFinset.erase outer).card)
    (covers : ∀ d : diameter.Dart, ∃ e ∈ outer.support, e.fst = d.fst)
    (hbounded : ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer,
      4 ≤ c.support.card) :
    G.edgeFinset.card + diameter.edgeFinset.card + 2 ≤ 2 * Fintype.card V ∧
      (G.edgeFinset.card + diameter.edgeFinset.card + 2 = 2 * Fintype.card V →
        outer.support.image (fun e => e.fst) =
          Finset.univ.image (fun d : diameter.Dart => d.fst) ∧
        Set.InjOn (fun e : G.Dart => e.fst) outer.support ∧
        ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer, c.support.card = 4) := by
  obtain ⟨hb, hslots⟩ := exterior_slots_of_matching diameter matching outer.support covers
  obtain ⟨hle, hfaces⟩ := faceSuccessor_count rotation outer diameter.edgeFinset.card
    houter heuler hb hbounded
  refine ⟨hle, fun he => ?_⟩
  obtain ⟨houterEq, hinnerEq⟩ := hfaces he
  obtain ⟨hverts, hinj⟩ := hslots houterEq
  exact ⟨hverts, hinj, hinnerEq⟩

#print axioms mixed_count_of_face_cycles
#print axioms exterior_slots_of_matching
#print axioms faceSuccessor_count
#print axioms faceSuccessor_four_distinct_vertices
#print axioms closed_three_of_faceSuccessor_four
#print axioms faceSuccessor_ne
#print axioms triangle_of_faceSuccessor_three
#print axioms isolated_edge_of_faceSuccessor_two

end Erdos99Local
