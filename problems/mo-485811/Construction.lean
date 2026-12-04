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

end PolygonFace

end PolytopeSkeleton
