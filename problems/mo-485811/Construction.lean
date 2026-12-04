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

theorem flags_below_polygon [Finite V] (F : Fin k → Polygon G) (hc : G.Connected)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2)
    (i : Fin k) :
    letI := order F
    ∀ C D : {S : Set (PolygonFace G k) // IsSectionFlag .bottom (.face i) S},
      Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) C D := by
  let := order F
  intro C D
  let B := F i
  let A := {S : Set (PolygonFace G k) // IsSectionFlag .bottom (.face i) S}
  let R (C D : A) := AdjacentFlags C.val D.val
  let edgeAt (j : Fin B.length) : G.edgeSet :=
    ⟨s(B.vertex j, B.vertex (nextIndex j)), G.mem_edgeSet.mpr (B.edge j)⟩
  let flag (v : V) (f : G.edgeSet) (hv : v ∈ f.val) (hf : Below F (.edge f) (.face i)) : A :=
    ⟨{.vertex v, .edge f}, pair_section_flag (rank_strict F)
      (lt_of_le_of_ne (show Below F .bottom (.vertex v) from trivial) (by intro h; cases h))
      (lt_of_le_of_ne (show Below F (.vertex v) (.edge f) from hv) (by intro h; cases h))
      (lt_of_le_of_ne hf (by intro h; cases h)) rfl rfl rfl⟩
  have hedge (j : Fin B.length) : Below F (.edge (edgeAt j)) (.face i) :=
    ⟨_, _, rfl, j, Or.inl ⟨rfl, rfl⟩⟩
  let left (j : Fin B.length) : A := flag (B.vertex j) (edgeAt j) (Sym2.mem_mk_left _ _) (hedge j)
  let right (j : Fin B.length) : A :=
    flag (B.vertex (nextIndex j)) (edgeAt j) (Sym2.mem_mk_right _ _) (hedge j)
  have across (j : Fin B.length) : R (left j) (right j) := by
    apply adjacent_pairs_same_right
    · intro h; cases h
    · intro h; cases h
    · exact fun h => (B.edge j).ne (PolygonFace.vertex.inj h)
  have turn (j : Fin B.length) : Relation.ReflTransGen R (right j) (left (nextIndex j)) := by
    by_cases h : edgeAt j = edgeAt (nextIndex j)
    · have eq : right j = left (nextIndex j) := Subtype.ext (by
        change {PolygonFace.vertex (B.vertex (nextIndex j)), PolygonFace.edge (edgeAt j)} =
          {PolygonFace.vertex (B.vertex (nextIndex j)), PolygonFace.edge (edgeAt (nextIndex j))}
        rw [h])
      exact eq ▸ Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      apply adjacent_pairs_same_left
      · intro he; cases he
      · intro he; cases he
      · exact fun he => h (PolygonFace.edge.inj he)
  have symmR {E F : A} (h : R E F) : R F E := ⟨h.2, h.1⟩
  have reverse {E F : A} (h : Relation.ReflTransGen R E F) :
      Relation.ReflTransGen R F E := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (symmR h)).trans ih
  have between (j l : Fin B.length) : Relation.ReflTransGen R (left j) (left l) := by
    have step {j l : Fin B.length} (h : j.val + 1 = l.val) :
        Relation.ReflTransGen R (left j) (left l) := by
      have hn : nextIndex j = l := by
        apply Fin.ext
        change (j.val + 1) % B.length = l.val
        rw [h, Nat.mod_eq_of_lt l.isLt]
      exact (Relation.ReflTransGen.single (across j)).trans (hn ▸ turn j)
    have path := (SimpleGraph.pathGraph B.length).reachable_eq_reflTransGen ▸
      SimpleGraph.pathGraph_preconnected B.length j l
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      exact ih.trans ((SimpleGraph.pathGraph_adj.mp h).elim step (fun h => reverse (step h)))
  have classify (S : A) : ∃ j, Relation.ReflTransGen R S (left j) := by
    have hcover := cover_rank F (by have := i.isLt; omega) hc htwo
    have hle : (PolygonFace.bottom : PolygonFace G k) ≤ .face i := trivial
    obtain ⟨v, hv, hrv⟩ := graded_flag_has_rank (rank_strict F) hcover hle S.property
      (k := 1) (by change 0 < 1; decide) (by change 1 < 3; decide)
    obtain ⟨f, hf, hrf⟩ := graded_flag_has_rank (rank_strict F) hcover hle S.property
      (k := 2) (by change 0 < 2; decide) (by change 2 < 3; decide)
    cases v <;> simp only [rank] at hrv <;> try omega
    cases f <;> simp only [rank] at hrf <;> try omega
    rename_i v f
    have hmem : v ∈ f.val := by
      rcases S.property.1.2.total hv hf with h | h
      · exact h
      · exact False.elim (by have := (rank_strict F).monotone h; simp [rank] at this)
    have hface : Below F (.edge f) (.face i) := (S.property.1.1 hf).2.le
    obtain ⟨x, y, hxy, j, h | h⟩ := hface
    all_goals
      have he : f = edgeAt j := by
        apply Subtype.ext
        change f.val = s(B.vertex j, B.vertex (nextIndex j))
        rw [hxy]
        exact Sym2.eq_iff.mpr (by aesop)
      have hm : v = B.vertex j ∨ v = B.vertex (nextIndex j) := by
        simpa [he, edgeAt, Sym2.mem_iff] using hmem
      refine ⟨j, ?_⟩
      rcases hm with hm | hm
      · have heq : S = left j := by
          apply Subtype.ext
          apply (left j).property.2 S.val S.property.1
          intro z hz
          simp only [left, flag, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · rwa [← hm]
          · rwa [← he]
        exact heq.symm ▸ Relation.ReflTransGen.refl
      · have heq : S = right j := by
          apply Subtype.ext
          apply (right j).property.2 S.val S.property.1
          intro z hz
          simp only [right, flag, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · rwa [← hm]
          · rwa [← he]
        exact heq.symm ▸ reverse (Relation.ReflTransGen.single (across j))
  obtain ⟨j, hj⟩ := classify C
  obtain ⟨l, hl⟩ := classify D
  exact hj.trans ((between j l).trans (reverse hl))

theorem flags_above_vertex [Finite V] (F : Fin k → Polygon G) (hk : 0 < k) (hc : G.Connected)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2)
    (hlink : ∀ v : V, ∀ x y : {w : V // G.Adj v w},
      Relation.ReflTransGen (fun x y : {w : V // G.Adj v w} =>
        x ≠ y ∧ ∃ i : Fin k, UsesEdge (F i) v x.val ∧ UsesEdge (F i) v y.val) x y)
    (v : V) :
    letI := order F
    ∀ C D : {S : Set (PolygonFace G k) // IsSectionFlag (.vertex v) .top S},
      Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) C D := by
  let := order F
  intro C D
  let A := {S : Set (PolygonFace G k) // IsSectionFlag (.vertex v) .top S}
  let R (C D : A) := AdjacentFlags C.val D.val
  let N := {w : V // G.Adj v w}
  let edgeAt (w : N) : G.edgeSet := ⟨s(v, w.val), G.mem_edgeSet.mpr w.property⟩
  let flag (w : N) (i : Fin k) (h : UsesEdge (F i) v w.val) : A :=
    ⟨{.edge (edgeAt w), .face i}, pair_section_flag (rank_strict F)
      (lt_of_le_of_ne (show Below F (.vertex v) (.edge (edgeAt w)) from
        Sym2.mem_mk_left _ _) (by intro h; cases h))
      (lt_of_le_of_ne (show Below F (.edge (edgeAt w)) (.face i) from
        ⟨v, w.val, rfl, h⟩) (by intro h; cases h))
      (lt_of_le_of_ne (show Below F (.face i) .top from trivial) (by intro h; cases h))
      rfl rfl rfl⟩
  have some_polygon (w : N) : ∃ i : Fin k, UsesEdge (F i) v w.val := by
    obtain ⟨i, _, _, _⟩ := Nat.card_eq_two_iff.mp (htwo v w.val w.property)
    exact ⟨i.val, i.property⟩
  choose pick hpick using some_polygon
  let base (w : N) := flag w (pick w) (hpick w)
  have change_face (w : N) {i j : Fin k} (hi : UsesEdge (F i) v w.val)
      (hj : UsesEdge (F j) v w.val) : Relation.ReflTransGen R (flag w i hi) (flag w j hj) := by
    rcases eq_or_ne i j with rfl | h
    · exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      apply adjacent_pairs_same_left
      · intro he; cases he
      · intro he; cases he
      · exact fun he => h (PolygonFace.face.inj he)
  have change_edge {w x : N} (h : w ≠ x) (i : Fin k)
      (hw : UsesEdge (F i) v w.val) (hx : UsesEdge (F i) v x.val) : R (flag w i hw) (flag x i hx) := by
    apply adjacent_pairs_same_right
    · intro he; cases he
    · intro he; cases he
    · intro he
      have hh : s(v, w.val) = s(v, x.val) :=
        congrArg Subtype.val (PolygonFace.edge.inj he)
      exact h (Subtype.ext (Sym2.congr_right.mp hh))
  have lift {w x : N} (p : Relation.ReflTransGen (fun w x : N =>
      w ≠ x ∧ ∃ i : Fin k, UsesEdge (F i) v w.val ∧ UsesEdge (F i) v x.val) w x) :
      Relation.ReflTransGen R (base w) (base x) := by
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      obtain ⟨hne, i, hw, hx⟩ := h
      exact (ih.trans (change_face _ (hpick _) hw)).tail (change_edge hne i hw hx) |>.trans
        (change_face _ hx (hpick _))
  have classify (S : A) : ∃ (w : N) (i : Fin k) (h : UsesEdge (F i) v w.val),
      S = flag w i h := by
    have hcover := cover_rank F hk hc htwo
    have hle : (PolygonFace.vertex v : PolygonFace G k) ≤ .top := trivial
    obtain ⟨e, he, hre⟩ := graded_flag_has_rank (rank_strict F) hcover hle S.property
      (k := 2) (by change 1 < 2; decide) (by change 2 < 4; decide)
    obtain ⟨b, hb, hrb⟩ := graded_flag_has_rank (rank_strict F) hcover hle S.property
      (k := 3) (by change 1 < 3; decide) (by change 3 < 4; decide)
    cases e <;> simp only [rank] at hre <;> try omega
    cases b <;> simp only [rank] at hrb <;> try omega
    rename_i f i
    have hmem : v ∈ f.val := (S.property.1.1 he).1.le
    have hbelow : Below F (.edge f) (.face i) := by
      rcases S.property.1.2.total he hb with h | h
      · exact h
      · exact False.elim (by have := (rank_strict F).monotone h; simp [rank] at this)
    obtain ⟨x, y, heq, hxy⟩ := hbelow
    have hadj : G.Adj x y := G.mem_edgeSet.mp (heq ▸ f.property)
    rw [heq, Sym2.mem_iff] at hmem
    have witness (w : N) (hf : f = edgeAt w) (hw : UsesEdge (F i) v w.val) :
        ∃ (w : N) (i : Fin k) (h : UsesEdge (F i) v w.val), S = flag w i h := by
      refine ⟨w, i, hw, Subtype.ext ((flag w i hw).property.2 S.val S.property.1 ?_)⟩
      intro z hz
      simp only [flag, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rwa [← hf]
      · exact hb
    rcases hmem with rfl | rfl
    · exact witness ⟨y, hadj⟩ (Subtype.ext heq) hxy
    · apply witness ⟨x, hadj.symm⟩ (Subtype.ext (heq.trans Sym2.eq_swap))
      obtain ⟨j, h | h⟩ := hxy
      · exact ⟨j, Or.inr h⟩
      · exact ⟨j, Or.inl h⟩
  obtain ⟨w, i, hi, rfl⟩ := classify C
  obtain ⟨x, j, hj, rfl⟩ := classify D
  exact (change_face w hi (hpick w)).trans
    ((lift (hlink v w x)).trans (change_face x (hpick x) hj))

theorem full_flags_connected [Finite V] (F : Fin k → Polygon G) (hk : 0 < k)
    (hc : G.Connected)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2)
    (hlink : ∀ v : V, ∀ x y : {w : V // G.Adj v w},
      Relation.ReflTransGen (fun x y : {w : V // G.Adj v w} =>
        x ≠ y ∧ ∃ i : Fin k, UsesEdge (F i) v x.val ∧ UsesEdge (F i) v y.val) x y) :
    letI := order F
    ∀ C D : {S : Set (PolygonFace G k) // IsSectionFlag .bottom .top S},
      Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) C D := by
  let := order F
  intro C D
  let P := PolygonFace G k
  let A := {S : Set P // IsSectionFlag .bottom .top S}
  let R (C D : A) := AdjacentFlags C.val D.val
  have covers := cover_rank F hk hc htwo
  have bot_top : (PolygonFace.bottom : P) ≤ .top := trivial
  have bot_vertex (v : V) : (PolygonFace.bottom : P) < .vertex v :=
    lt_of_le_of_ne (show Below F .bottom (.vertex v) from trivial) (by intro h; cases h)
  have vertex_top (v : V) : (PolygonFace.vertex v : P) < .top :=
    lt_of_le_of_ne (show Below F (.vertex v) .top from trivial) (by intro h; cases h)
  let extend (v : V) (S : {S : Set P // IsSectionFlag (.vertex v) .top S}) : A :=
    ⟨insert (.vertex v) S.val, insert_first_section_flag (rank_strict F) covers
      (bot_vertex v) (vertex_top v) rfl S.property⟩
  have lift (v : V) {X Y : {S : Set P // IsSectionFlag (.vertex v) .top S}}
      (h : Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) X Y) :
      Relation.ReflTransGen R (extend v X) (extend v Y) := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail X Y _ h ih =>
      exact ih.tail (adjacent_flags_insert
        (fun hv => (lt_irrefl _) (X.property.1.1 hv).1)
        (fun hv => (lt_irrefl _) (Y.property.1.1 hv).1) h)
  have same (v : V) (X Y : A) (hx : .vertex v ∈ X.val) (hy : .vertex v ∈ Y.val) :
      Relation.ReflTransGen R X Y := by
    let x' : {S : Set P // IsSectionFlag (.vertex v) .top S} :=
      ⟨_, remove_first_section_flag (rank_strict F) covers X.property hx⟩
    let y' : {S : Set P // IsSectionFlag (.vertex v) .top S} :=
      ⟨_, remove_first_section_flag (rank_strict F) covers Y.property hy⟩
    have hex : extend v x' = X :=
      Subtype.ext (insert_remove_first_section_flag (rank_strict F) X.property hx rfl)
    have hey : extend v y' = Y :=
      Subtype.ext (insert_remove_first_section_flag (rank_strict F) Y.property hy rfl)
    simpa only [hex, hey] using lift v (flags_above_vertex F hk hc htwo hlink v x' y')
  have base_exists (v : V) : ∃ S : A, .vertex v ∈ S.val := by
    obtain ⟨S, hS, hv⟩ := point_in_section_flag ⟨bot_vertex v, vertex_top v⟩
    exact ⟨⟨S, hS⟩, hv⟩
  choose base hbase using base_exists
  have step {v w : V} (h : G.Adj v w) : Relation.ReflTransGen R (base v) (base w) := by
    obtain ⟨i, _, _, _⟩ := Nat.card_eq_two_iff.mp (htwo v w h)
    let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr h⟩
    have hei : Below F (.edge e) (.face i.val) := ⟨v, w, rfl, i.property⟩
    let side (u : V) (hu : u ∈ e.val) : {S : Set P // IsSectionFlag (.vertex u) .top S} :=
      ⟨{.edge e, .face i.val}, pair_section_flag (rank_strict F)
        (lt_of_le_of_ne (show Below F (.vertex u) (.edge e) from hu) (by intro h'; cases h'))
        (lt_of_le_of_ne hei (by intro h'; cases h'))
        (lt_of_le_of_ne (show Below F (.face i.val) .top from trivial) (by intro h'; cases h'))
        rfl rfl rfl⟩
    let X := extend v (side v (Sym2.mem_mk_left v w))
    let Y := extend w (side w (Sym2.mem_mk_right v w))
    have move : R X Y := by
      apply adjacent_of_single_swap (x := PolygonFace.vertex v) (y := PolygonFace.vertex w)
      · intro z
        change z ∈ ({.vertex v, .edge e, .face i.val} : Set P) ∧
          z ∉ ({.vertex w, .edge e, .face i.val} : Set P) ↔ z = .vertex v
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨he | he | he, hn⟩
          · exact he
          · exact False.elim (hn (Or.inr (Or.inl he)))
          · exact False.elim (hn (Or.inr (Or.inr he)))
        · rintro rfl
          exact ⟨Or.inl rfl, fun hn => by
            rcases hn with he | he | he
            · exact h.ne (PolygonFace.vertex.inj he)
            · cases he
            · cases he⟩
      · intro z
        change z ∈ ({.vertex w, .edge e, .face i.val} : Set P) ∧
          z ∉ ({.vertex v, .edge e, .face i.val} : Set P) ↔ z = .vertex w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨he | he | he, hn⟩
          · exact he
          · exact False.elim (hn (Or.inr (Or.inl he)))
          · exact False.elim (hn (Or.inr (Or.inr he)))
        · rintro rfl
          exact ⟨Or.inl rfl, fun hn => by
            rcases hn with he | he | he
            · exact h.ne (PolygonFace.vertex.inj he).symm
            · cases he
            · cases he⟩
    exact ((same v (base v) X (hbase v) (Set.mem_insert _ _)).tail move).trans
      (same w Y (base w) (Set.mem_insert _ _) (hbase w))
  have lift_walk {v w : V} (p : Relation.ReflTransGen G.Adj v w) :
      Relation.ReflTransGen R (base v) (base w) := by
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.trans (step h)
  have get_vertex (S : A) : ∃ v : V, .vertex v ∈ S.val := by
    obtain ⟨p, hp, hr⟩ := graded_flag_has_rank (rank_strict F) covers bot_top S.property
      (k := 1) (by change 0 < 1; decide) (by change 1 < 4; decide)
    cases p <;> simp only [rank] at hr <;> try omega
    exact ⟨_, hp⟩
  obtain ⟨v, hv⟩ := get_vertex C
  obtain ⟨w, hw⟩ := get_vertex D
  exact (same v C (base v) hv (hbase v)).trans
    ((lift_walk ((G.reachable_iff_reflTransGen v w).mp (hc v w))).trans
      (same w (base w) D (hbase w) hw))

end PolygonFace

end PolytopeSkeleton
