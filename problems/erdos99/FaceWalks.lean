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

#print axioms faceSuccessor_ne
#print axioms triangle_of_faceSuccessor_three
#print axioms isolated_edge_of_faceSuccessor_two

end Erdos99Local
