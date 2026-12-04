import OMAStatements.S_mo_485811

namespace PolytopeSkeleton

open OMA.S_mo_485811

universe u

inductive PolygonFace {V : Type u} (G : SimpleGraph V) (k : ℕ) : Type u
  | bottom
  | vertex (v : V)
  | edge (e : G.edgeSet)
  | face (i : Fin k)
  | top

namespace PolygonFace

variable {V : Type u} {G : SimpleGraph V} {k : ℕ}

def code : PolygonFace G k → Option (Option (V ⊕ G.edgeSet ⊕ Fin k))
  | .bottom => none
  | .top => some none
  | .vertex v => some (some (.inl v))
  | .edge e => some (some (.inr (.inl e)))
  | .face i => some (some (.inr (.inr i)))

instance [Finite V] : Finite (PolygonFace G k) :=
  Finite.of_injective code (by intro a b h; cases a <;> cases b <;> simp_all [code])

def rank : PolygonFace G k → ℕ
  | .bottom => 0
  | .vertex _ => 1
  | .edge _ => 2
  | .face _ => 3
  | .top => 4

def Below (F : Fin k → Polygon G) : PolygonFace G k → PolygonFace G k → Prop
  | .bottom, _ => True
  | _, .top => True
  | .vertex v, .vertex w => v = w
  | .edge e, .edge f => e = f
  | .face i, .face j => i = j
  | .vertex v, .edge e => v ∈ e.val
  | .vertex v, .face i => ∃ j : Fin (F i).length, (F i).vertex j = v
  | .edge e, .face i => ∃ x y, e.val = s(x, y) ∧ UsesEdge (F i) x y
  | _, _ => False

theorem vertex_of_edge_face {F : Fin k → Polygon G} {v : V} {e : G.edgeSet} {i : Fin k}
    (hv : v ∈ e.val) (he : Below F (.edge e) (.face i)) : Below F (.vertex v) (.face i) := by
  obtain ⟨x, y, heq, hxy⟩ := he
  rw [heq, Sym2.mem_iff] at hv
  obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := polygon_edge_endpoints hxy
  rcases hv with rfl | rfl
  · exact ⟨j, hj⟩
  · exact ⟨l, hl⟩

@[instance_reducible]
def order (F : Fin k → Polygon G) : PartialOrder (PolygonFace G k) where
  le := Below F
  le_refl := by intro a; cases a <;> simp [Below]
  le_trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp_all [Below]
    · exact vertex_of_edge_face hab hbc
    · subst_vars; assumption
  le_antisymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp_all [Below]

@[instance_reducible]
def orderBot (F : Fin k → Polygon G) :
    letI := order F
    OrderBot (PolygonFace G k) := by
  letI := order F
  exact { bot := .bottom, bot_le := fun _ => trivial }

@[instance_reducible]
def orderTop (F : Fin k → Polygon G) :
    letI := order F
    OrderTop (PolygonFace G k) := by
  letI := order F
  exact { top := .top, le_top := fun a => by cases a <;> trivial }

theorem rank_strict (F : Fin k → Polygon G) :
    letI := order F
    StrictMono (rank : PolygonFace G k → ℕ) := by
  let := order F
  intro a b hab
  have hle : Below F a b := hab.le
  have hne := hab.ne
  cases a <;> cases b <;> simp_all [Below, rank]

def vertexEquiv : V ≃ {p : PolygonFace G k // p.rank = 1} where
  toFun v := ⟨.vertex v, rfl⟩
  invFun p := match p with
    | ⟨.vertex v, _⟩ => v
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨p, hp⟩
    cases p <;> first | rfl | (simp only [rank] at hp; omega)

theorem edge_endpoints (e : G.edgeSet) : ∃ x y : V, G.Adj x y ∧ e.val = s(x, y) := by
  obtain ⟨x, y, he⟩ : ∃ x y : V, e.val = s(x, y) := by
    exact Sym2.exists.mp ⟨e.val, rfl⟩
  exact ⟨x, y, G.mem_edgeSet.mp (he ▸ e.property), he⟩

theorem bottom_edge_diamond (F : Fin k → Polygon G) (f : G.edgeSet) :
    letI := order F
    Nat.card {a : PolygonFace G k // PolygonFace.bottom < a ∧ a < PolygonFace.edge f} = 2 := by
  let := order F
  obtain ⟨x, y, hxy, hf⟩ := edge_endpoints f
  let I := {a : PolygonFace G k // PolygonFace.bottom < a ∧ a < PolygonFace.edge f}
  have rank_one (a : I) : a.val.rank = 1 := by
    have hl := rank_strict F a.property.1
    have hh := rank_strict F a.property.2
    change 0 < a.val.rank at hl
    change a.val.rank < 2 at hh
    omega
  have inside (v : V) (hv : v ∈ f.val) :
      PolygonFace.bottom < (PolygonFace.vertex v : PolygonFace G k) ∧
        (PolygonFace.vertex v : PolygonFace G k) < PolygonFace.edge f := by
    exact ⟨lt_of_le_of_ne (show Below F .bottom (.vertex v) from trivial) (by intro he; cases he),
      lt_of_le_of_ne (show Below F (.vertex v) (.edge f) from hv) (by intro he; cases he)⟩
  let a : I := ⟨.vertex x, inside x (hf.symm ▸ Sym2.mem_mk_left x y)⟩
  let b : I := ⟨.vertex y, inside y (hf.symm ▸ Sym2.mem_mk_right x y)⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨a, b, fun h => hxy.ne (PolygonFace.vertex.inj (congrArg Subtype.val h)), ?_⟩
  apply Set.eq_univ_of_forall
  intro z
  have hr := rank_one z
  obtain ⟨z, hz⟩ := z
  cases z with
  | vertex v =>
    have hv : v ∈ f.val := hz.2.le
    rw [hf, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_singleton b)
  | bottom => simp [rank] at hr
  | edge e => simp [rank] at hr
  | face i => simp [rank] at hr
  | top => simp [rank] at hr

theorem edge_top_diamond (F : Fin k → Polygon G)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2)
    (f : G.edgeSet) :
    letI := order F
    Nat.card {a : PolygonFace G k // PolygonFace.edge f < a ∧ a < PolygonFace.top} = 2 := by
  let := order F
  obtain ⟨x, y, hxy, hf⟩ := edge_endpoints f
  let I := {a : PolygonFace G k // PolygonFace.edge f < a ∧ a < PolygonFace.top}
  have rank_three (a : I) : a.val.rank = 3 := by
    have hl := rank_strict F a.property.1
    have hh := rank_strict F a.property.2
    change 2 < a.val.rank at hl
    change a.val.rank < 4 at hh
    omega
  let toInterval (i : {i : Fin k // UsesEdge (F i) x y}) : I :=
    ⟨.face i.val, lt_of_le_of_ne
      (show Below F (.edge f) (.face i.val) from ⟨x, y, hf, i.property⟩) (by intro he; cases he),
      lt_of_le_of_ne (show Below F (.face i.val) .top from trivial) (by intro he; cases he)⟩
  have hinj : Function.Injective toInterval := by
    intro i j h
    exact Subtype.ext (PolygonFace.face.inj (congrArg Subtype.val h))
  have hsurj : Function.Surjective toInterval := by
    intro a
    have hr := rank_three a
    obtain ⟨a, ha⟩ := a
    cases a with
    | face i =>
      have hbelow : Below F (.edge f) (.face i) := ha.1.le
      obtain ⟨u, v, huv, huse⟩ := hbelow
      have hh := Sym2.eq_iff.mp (hf.symm.trans huv)
      have huse' : UsesEdge (F i) x y := by
        rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huse
        · obtain ⟨j, h | h⟩ := huse
          · exact ⟨j, Or.inr h⟩
          · exact ⟨j, Or.inl h⟩
      exact ⟨⟨i, huse'⟩, rfl⟩
    | bottom => simp [rank] at hr
    | vertex w => simp [rank] at hr
    | edge e => simp [rank] at hr
    | top => simp [rank] at hr
  exact (Nat.card_congr (Equiv.ofBijective toInterval ⟨hinj, hsurj⟩)).symm.trans (htwo x y hxy)

theorem vertex_face_diamond (F : Fin k → Polygon G) (v : V) (i : Fin k)
    (hv : Below F (.vertex v) (.face i)) :
    letI := order F
    Nat.card {a : PolygonFace G k // PolygonFace.vertex v < a ∧ a < PolygonFace.face i} = 2 := by
  let := order F
  let B := F i
  obtain ⟨j, hj⟩ := hv
  change B.vertex j = v at hj
  let : NeZero B.length := ⟨by have := B.length_ge; omega⟩
  have hn := B.length_ge
  have next (l : Fin B.length) : nextIndex l = l + 1 := by
    apply Fin.ext
    simp [nextIndex, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < B.length)]
  let prev : Fin B.length := j - 1
  have hprev : nextIndex prev = j := by rw [next]; exact sub_add_cancel _ _
  have hsep : nextIndex j ≠ prev := by
    intro he
    have hh := congrArg (fun z : Fin B.length => z + 1) he
    rw [next, show prev + 1 = j from sub_add_cancel _ _, add_assoc] at hh
    have hzero : (1 : Fin B.length) + 1 = 0 :=
      add_left_cancel (hh.trans (add_zero j).symm)
    have hval := congrArg (fun z : Fin B.length => z.val) hzero
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < B.length),
      Nat.mod_eq_of_lt (by omega : 2 < B.length)] at hval
  let edgeAt (l : Fin B.length) : G.edgeSet :=
    ⟨s(B.vertex l, B.vertex (nextIndex l)), G.mem_edgeSet.mpr (B.edge l)⟩
  have distinct : edgeAt j ≠ edgeAt prev := by
    intro he
    have he' : s(B.vertex j, B.vertex (nextIndex j)) =
        s(B.vertex prev, B.vertex (nextIndex prev)) := congrArg Subtype.val he
    rw [hprev] at he'
    rcases Sym2.eq_iff.mp he' with h | h
    · exact (B.edge j).ne h.2.symm
    · exact hsep (B.vertex.injective h.2)
  let I := {a : PolygonFace G k // PolygonFace.vertex v < a ∧ a < PolygonFace.face i}
  let middle (l : Fin B.length) (h : B.vertex l = v ∨ B.vertex (nextIndex l) = v) : I := by
    refine ⟨.edge (edgeAt l), ?_, ?_⟩
    · apply lt_of_le_of_ne _ (by intro he; cases he)
      change v ∈ (edgeAt l).val
      rw [Sym2.mem_iff]
      exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    · apply lt_of_le_of_ne _ (by intro he; cases he)
      change Below F (.edge (edgeAt l)) (.face i)
      exact ⟨_, _, rfl, l, Or.inl ⟨rfl, rfl⟩⟩
  let a := middle j (Or.inl hj)
  let b := middle prev (Or.inr (by rw [hprev]; exact hj))
  apply Nat.card_eq_two_iff.mpr
  refine ⟨a, b, fun h => distinct (PolygonFace.edge.inj (congrArg (fun t : I => t.val) h)), ?_⟩
  apply Set.eq_univ_of_forall
  intro z
  have hlo := rank_strict F z.property.1
  have hhi := rank_strict F z.property.2
  obtain ⟨z, hz⟩ := z
  cases z with
  | edge f =>
    have hmem : v ∈ f.val := hz.1.le
    have hbelow : Below F (.edge f) (.face i) := hz.2.le
    obtain ⟨x, y, hxy, l, h | h⟩ := hbelow
    all_goals
      have he : f = edgeAt l := by
        apply Subtype.ext
        change f.val = s(B.vertex l, B.vertex (nextIndex l))
        rw [hxy]
        exact Sym2.eq_iff.mpr (by aesop)
      have hm : v = B.vertex l ∨ v = B.vertex (nextIndex l) := by
        simpa [he, edgeAt, Sym2.mem_iff] using hmem
      rcases hm with hm | hm
      · have hl : l = j := B.vertex.injective (hm.symm.trans hj.symm)
        exact Or.inl (Subtype.ext (congrArg PolygonFace.edge (he.trans (congrArg edgeAt hl))))
      · have hl : nextIndex l = j := B.vertex.injective (hm.symm.trans hj.symm)
        have hl' : l = prev := by
          apply add_right_cancel (b := (1 : Fin B.length))
          rw [← next, ← next, hl, hprev]
        exact Or.inr (Set.mem_singleton_iff.mpr
          (Subtype.ext (congrArg PolygonFace.edge (he.trans (congrArg edgeAt hl')))))
  | bottom => simp [rank] at hlo
  | vertex w => simp [rank] at hlo
  | face p => simp [rank] at hhi
  | top => simp [rank] at hhi

theorem diamonds (F : Fin k → Polygon G)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2) :
    letI := order F
    ∀ a b : PolygonFace G k, a ≤ b → b.rank = a.rank + 2 →
      Nat.card {z : PolygonFace G k // a < z ∧ z < b} = 2 := by
  let := order F
  intro a b hab hr
  cases a <;> cases b <;> simp only [rank] at hr <;> try omega
  · exact bottom_edge_diamond F _
  · exact vertex_face_diamond F _ _ hab
  · exact edge_top_diamond F htwo _

theorem cover_rank (F : Fin k → Polygon G) (hk : 0 < k) (hc : G.Connected)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2) :
    letI := order F
    ∀ a b : PolygonFace G k, a ⋖ b → b.rank = a.rank + 1 := by
  let := order F
  intro a b hab
  have hlt := rank_strict F hab.1
  by_contra hn
  have hgap : a.rank + 2 ≤ b.rank := by omega
  by_cases he : b.rank = a.rank + 2
  · obtain ⟨z, _, _, _⟩ := Nat.card_eq_two_iff.mp (diamonds F htwo a b hab.1.le he)
    exact hab.2 z.property.1 z.property.2
  have hlarge : a.rank + 3 ≤ b.rank := by omega
  have missing {x y z : PolygonFace G k} (h : x ⋖ z) (hxy : Below F x y)
      (hyz : Below F y z) (hne₁ : x ≠ y) (hne₂ : y ≠ z) : False :=
    h.2 (lt_of_le_of_ne hxy hne₁) (lt_of_le_of_ne hyz hne₂)
  let i : Fin k := ⟨0, hk⟩
  let j : Fin (F i).length := ⟨0, by have := (F i).length_ge; omega⟩
  let v₀ := (F i).vertex j
  have neighbor (v : V) : ∃ w, G.Adj v w := by
    by_cases h : v = v₀
    · rw [h]
      exact ⟨_, (F i).edge j⟩
    · obtain ⟨w⟩ := hc v v₀
      exact ⟨w.snd, w.adj_snd (w.not_nil_of_ne h)⟩
  cases a <;> cases b <;> simp only [rank] at hlarge <;> try omega
  · rename_i l
    exact missing (y := .vertex ((F l).vertex ⟨0, by have := (F l).length_ge; omega⟩))
      hab trivial ⟨_, rfl⟩ (by intro h; cases h) (by intro h; cases h)
  · exact missing (y := .face i) hab trivial trivial (by intro h; cases h) (by intro h; cases h)
  · rename_i v
    obtain ⟨w, hw⟩ := neighbor v
    let f : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hw⟩
    exact missing (y := .edge f) hab (Sym2.mem_mk_left v w) trivial
      (by intro h; cases h) (by intro h; cases h)

end PolygonFace

end PolytopeSkeleton
