import OMAStatements.S_mo_508907

namespace MO508907

open OMA.S_mo_508907

/-- All four-cube vertices in bit-mask order. -/
def vertices : List (Cube 4) :=
  [∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2},
    {3}, {0, 3}, {1, 3}, {0, 1, 3}, {2, 3}, {0, 2, 3}, {1, 2, 3}, Finset.univ]

theorem mem_vertices (x : Cube 4) : x ∈ vertices := by
  revert x
  decide +kernel

abbrev Table := List (Cube 4 × Cube 4)

/-- Extend an assignment on the tail of the vertex list. -/
def extendTables (x : Cube 4) (ts : List Table) : List Table :=
  ts.flatMap fun t =>
    vertices.filterMap fun y =>
      if y.card = x.card && t.all (fun p => !(decide (x ⊆ p.1)) || decide (y ⊆ p.2))
      then some ((x,y) :: t) else none

def tablesFrom : List (Cube 4) → List Table → List Table
  | [], ts => ts
  | x :: xs, ts => extendTables x (tablesFrom xs ts)

def tables (xs : List (Cube 4)) : List Table := tablesFrom xs [[]]

theorem tablesFrom_append (xs ys : List (Cube 4)) (ts : List Table) :
    tablesFrom (xs ++ ys) ts = tablesFrom xs (tablesFrom ys ts) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, tablesFrom, ih]

theorem tablesFrom_flatMap (xs : List (Cube 4)) (ts : List Table) :
    tablesFrom xs ts = ts.flatMap (fun t => tablesFrom xs [t]) := by
  induction xs with
  | nil => simp [tablesFrom]
  | cons x xs ih => simp only [tablesFrom, ih, extendTables, List.flatMap_assoc]

theorem graph_mem_tables (g : Cube 4 → Cube 4)
    (hc : Cotransverse g) (xs : List (Cube 4)) :
    xs.map (fun x => (x,g x)) ∈ tables xs := by
  induction xs with
  | nil => simp [tables, tablesFrom]
  | cons x xs ih =>
    simp only [tables, tablesFrom, extendTables, List.mem_flatMap, List.mem_filterMap, List.map_cons]
    refine ⟨_, ih, g x, mem_vertices _, ?_⟩
    rw [if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq, card_cotransverse_endo hc, true_and, List.all_eq_true]
    rintro _ ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    by_cases h : x ⊆ a
    · simp [h, hc.1.monotone h]
    · simp [h]

def readTable (t : Table) (x : Cube 4) : Cube 4 :=
  ((t.find? (fun p => p.1 == x)).map Prod.snd).getD ∅

theorem readTable_graph (g : Cube 4 → Cube 4) (xs : List (Cube 4)) {x : Cube 4}
    (hx : x ∈ xs) : readTable (xs.map (fun x => (x,g x))) x = g x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp [readTable]
    · simpa [readTable, h] using ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

/-- The order on the two added coordinates must agree with the input order
whenever the two middle vertices have distinct images. -/
def squareOrder (t : Table) (base : Cube 4) (i j : Fin 4) : Bool :=
  if i < j ∧ i ∉ base ∧ j ∉ base then
    let a := readTable t (insert i base)
    let b := readTable t (insert j base)
    let c := readTable t base
    a == b || decide (∀ u ∈ a \ c, ∀ v ∈ b \ c, u < v)
  else true

def squareOrders (t : Table) : Bool :=
  vertices.all fun base => (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    squareOrder t base i j

def witness (x : Cube 4) : Cube 4 :=
  readTable (vertices.zip [∅, {0}, {0}, {0, 1}, {0}, {0, 1}, {0, 2}, {0, 1, 2},
    {0}, {0, 2}, {0, 1}, {0, 1, 2}, {0, 2}, {0, 1, 2}, {0, 1, 2}, Finset.univ]) x

theorem witness_cotransverse : Cotransverse witness := by
  constructor
  · intro x y
    revert x y
    decide +kernel
  · intro x y
    revert x y
    unfold Step
    decide +kernel

theorem witness_not_injective : ¬ Function.Injective witness := by
  intro hi
  have he : witness {0} = witness {1} := by decide +kernel
  have h := hi he
  revert h
  decide +kernel

end MO508907

namespace MO508907

open OMA.S_mo_508907

theorem cube2_same_rank (x y : Cube 2) (h : x.card = y.card) :
    x = y ∨ (x = {0} ∧ y = {1}) ∨ (x = {1} ∧ y = {0}) := by
  revert x y
  decide +kernel

theorem wide_square {g : Cube 4 → Cube 4} (hg : Wide g)
    {base : Cube 4} {i j : Fin 4} (hij : i < j) (hi : i ∉ base) (hj : j ∉ base) :
    g (insert i base) = g (insert j base) ∨
      ∀ a ∈ g (insert i base) \ g base, ∀ b ∈ g (insert j base) \ g base, a < b := by
  by_cases he : g (insert i base) = g (insert j base)
  · exact Or.inl he
  right
  let e : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![i,j] (by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all)
  let δ (x : Cube 2) : Cube 4 := base ∪ x.map e.toEmbedding
  have hd : Disjoint base (Finset.univ.map e.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hb
    fin_cases k
    · exact hi ha
    · exact hj ha
  have hm (x : Cube 2) : Disjoint base (x.map e.toEmbedding) :=
    hd.mono_right (Finset.map_subset_map.mpr (Finset.subset_univ _))
  have h0 : δ ∅ = base := by simp [δ]
  have h1 : δ {0} = insert i base := by
    change base ∪ ({i} : Finset (Fin 4)) = _
    apply Finset.union_singleton
  have h2 : δ {1} = insert j base := by
    change base ∪ ({j} : Finset (Fin 4)) = _
    apply Finset.union_singleton
  have hcard (x : Cube 2) : (g (δ x)).card = base.card + x.card := by
    rw [card_cotransverse_endo hg.1]
    exact (Finset.card_union_of_disjoint (hm x)).trans (by rw [Finset.card_map])
  have hinj : Function.Injective (g ∘ δ) := by
    intro x y h
    change g (δ x) = g (δ y) at h
    have hc : x.card = y.card := by
      have hh := congrArg Finset.card h
      rw [hcard, hcard] at hh
      omega
    rcases cube2_same_rank x y hc with eq | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eq
    · exact (he (by rwa [h1,h2] at h)).elim
    · exact (he (by rw [h2,h1] at h; exact h.symm)).elim
  obtain ⟨e', c, _, hface⟩ := hg.2 2 δ ⟨e,base,hd,fun _ => rfl⟩ hinj
  have hc : g base = c := by simpa [h0] using hface ∅
  have hx : g (insert i base) = c ∪ {e' 0} := by
    simpa [h1] using hface {0}
  have hy : g (insert j base) = c ∪ {e' 1} := by
    simpa [h2] using hface {1}
  intro a ha b hb
  rw [hc,hx] at ha
  rw [hc,hy] at hb
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp ha).1 with hca | hsa
  · exact ((Finset.mem_sdiff.mp ha).2 hca).elim
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hb).1 with hcb | hsb
  · exact ((Finset.mem_sdiff.mp hb).2 hcb).elim
  rw [Finset.mem_singleton.mp hsa, Finset.mem_singleton.mp hsb]
  exact e'.strictMono (by decide)

end MO508907

namespace MO508907

open OMA.S_mo_508907

def permutations4 : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1],
    [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2],
    [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
    [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0],
    [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1],
    [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

theorem ofFn_mem_permutations4 (σ : Equiv.Perm (Fin 4)) :
    List.ofFn σ ∈ permutations4 := by
  suffices h : ∀ f : Fin 4 → Fin 4, Function.Injective f → List.ofFn f ∈ permutations4 from
    h σ σ.injective
  unfold Function.Injective
  decide +kernel

def mapBy (p : List (Fin 4)) (x : Cube 4) : Cube 4 :=
  x.image fun i => p[i.val]?.getD 0

theorem mapBy_ofFn (σ : Equiv.Perm (Fin 4)) (x : Cube 4) :
    mapBy (List.ofFn σ) x = symmetry σ x := by
  unfold mapBy symmetry
  rw [Finset.map_eq_image]
  apply Finset.image_congr
  intro i _
  simp only [List.getElem?_ofFn, Fin.isLt, dif_pos, Option.getD_some]
  rfl

def edges : List (Cube 4) := [{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]

def separates (t : Table) (p : List (Fin 4)) : Bool :=
  edges.all fun x => edges.all fun y =>
    readTable t x != readTable t y || witness (mapBy p x) == witness (mapBy p y)

def passes (t : Table) : Bool :=
  (t.map Prod.snd).Nodup || !squareOrders t || !(permutations4.any (separates t))

theorem graph_squareOrders {g : Cube 4 → Cube 4} (hg : Wide g) :
    squareOrders (vertices.map (fun x => (x,g x))) = true := by
  simp only [squareOrders, List.all_eq_true]
  intro base hb i _ j _
  unfold squareOrder
  split
  next h =>
    simp only [readTable_graph g vertices (mem_vertices _), Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    exact wide_square hg h.1 h.2.1 h.2.2
  next => rfl

theorem graph_separates {g : Cube 4 → Cube 4} (σ : Equiv.Perm (Fin 4))
    (h : ∀ x y, g x = g y → witness (symmetry σ x) = witness (symmetry σ y)) :
    separates (vertices.map (fun x => (x,g x))) (List.ofFn σ) = true := by
  simp only [separates, List.all_eq_true, readTable_graph g vertices (mem_vertices _),
    mapBy_ofFn, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  intro x _ y _
  exact or_iff_not_imp_left.mpr (fun he => h x y (not_ne_iff.mp he))

end MO508907
