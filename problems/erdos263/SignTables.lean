import BranchRelations

/-! Compact finite certificates for the two norm signs at 11 and 19. -/
namespace SignTables263

variable {p : ℕ} [NeZero p]
abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p

def word (u v t : ZMod p) (j : ℕ) := (t+j)^3 + u*(t+j) + v

def prod (u v : ZMod p) (x y : V p) : V p :=
  let (a,b,c) := x
  let (d,e,f) := y
  let g := b*f+c*e
  (a*d-v*g,a*e+b*d-u*g-v*c*f,a*f+b*e+c*d-u*c*f)

def norm (u v : ZMod p) (x : V p) :=
  let (a,b,c) := x
  let (d,e,f) := prod u v x (0,1,0)
  let (g,h,i) := prod u v x (0,0,1)
  a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)

def shift (u j : ZMod p) : V p := (j^3+u*j,3*j^2,3*j)
def first (u v : ZMod p) := -prod u v (shift u (-1)) (shift u 1)
def second (u v : ZMod p) (x : V p) :=
  prod u v (shift u (-1)) (shift u (-1)) + prod u v (4,0,0) (prod u v (shift u (-2)) x)

def bad (u v n : ZMod p) (x : V p) : Bool :=
  (List.range p).all (fun i => word u v 0 i != 0) &&
  prod u v x x == first u v && norm u v x == n &&
  (List.range p).all (fun i => (i:ZMod p)^2 != norm u v (second u v x))

def test (u v n : ZMod p) (ws : List (ℕ × ℕ)) (xs : List (V p)) :=
  ws.any (fun w => CoverWord263.rejects (word u v w.1) w.2) || xs.any (bad u v n)

def Edges (u v : ZMod p) := ∀ (t : ZMod p) (j : ℕ),
    ∃ c : ℕ → ZMod p, ∀ i < j, c i^2*word u v t i + word u v t (i+2) =
      (c i+c (i+1))*word u v t (i+1)

-- In the rootless case this is the cubic field property that equal
-- nonzero norm and equal square distinguish a root from its negative.
def UniqueRoot (u v : ZMod p) := (∀ i : ZMod p, i^3+u*i+v ≠ 0) →
  ∀ x y, prod u v x x = prod u v y y → norm u v x = norm u v y →
    norm u v x ≠ 0 → x = y

theorem sound (u v n : ZMod p) (hn : n ≠ 0) (ws : List (ℕ × ℕ)) (xs : List (V p))
    (ok : test u v n ws xs) (edges : Edges u v) (uniq : UniqueRoot u v)
    (y : V p) (hy : prod u v y y = first u v) (w : ZMod p)
    (hw : w^2 = norm u v (second u v y)) : norm u v y ≠ n := by
  intro eq
  simp only [test,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with ⟨⟨t,j⟩,_,h⟩|⟨x,_,h⟩
  · obtain ⟨c,e⟩ := edges t j
    exact CubicObstruction263.certificate (c := c) h e
  simp only [bad,Bool.and_eq_true,List.all_eq_true,List.mem_range,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨roots,sq⟩,nx⟩,no⟩ := h
  have r (i : ZMod p) : i^3+u*i+v ≠ 0 := by
    simpa [word] using roots i.val (ZMod.val_lt i)
  have ex := uniq r x y (sq.trans hy.symm) (nx.trans eq.symm) (nx ▸ hn)
  have f := no w.val (ZMod.val_lt w)
  rw [ZMod.natCast_zmod_val,ex] at f
  exact f hw

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def words11 : List (ℕ × ℕ) := [(0, 1), (1, 1), (1, 5), (2, 1), (3, 1), (5, 4), (5, 5), (7, 1), (8, 1), (8, 3), (9, 1)]
def roots11 : List (V 11) := [(4, 5, 3), (4, 6, 3)]
theorem table11 : ∀ u v : ZMod 11, (1+u)^2*(1+4*u)+27*v^2 = 9 →
    test u v 2 words11 roots11 = true := by decide +kernel

def words19 : List (ℕ × ℕ) := [(0, 1), (1, 3), (2, 1), (2, 13), (3, 1), (5, 1), (8, 3), (9, 1), (12, 1), (14, 1), (17, 10)]
def roots19 : List (V 19) := [(17, 6, 14), (17, 13, 14), (4, 0, 3)]
theorem table19 : ∀ u v : ZMod 19, (1+u)^2*(1+4*u)+27*v^2 = 2 →
    test u v 2 words19 roots19 = true := by decide +kernel

def Compatible (u v n : ZMod p) :=
  Edges u v ∧ UniqueRoot u v ∧ ∃ y : V p, prod u v y y = first u v ∧
    norm u v y = n ∧ ∃ w : ZMod p, w^2 = norm u v (second u v y)

theorem intersection (s : ℤ) (hs : s = 1 ∨ s = -1)
    (a b : ZMod 11) (c d : ZMod 19)
    (ha : (1+a)^2*(1+4*a)+27*b^2 = 9)
    (hc : (1+c)^2*(1+4*c)+27*d^2 = 2)
    (x : Compatible a b (s*9)) (y : Compatible c d (s*2)) : False := by
  rcases hs with rfl|rfl
  · obtain ⟨e,h,t,k,n,w,f⟩ := y
    apply sound c d 2 (by decide) _ _ (table19 c d hc) e h t k w f
    exact n.trans (by decide)
  · obtain ⟨e,h,t,k,n,w,f⟩ := x
    apply sound a b 2 (by decide) _ _ (table11 a b ha) e h t k w f
    exact n.trans (by decide)

#print axioms sound
#print axioms table11
#print axioms table19
#print axioms intersection
end SignTables263
