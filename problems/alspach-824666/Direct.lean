import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/115de00ca9634f7d5a5fbbc5855cd5086b5acb6c/proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)

/-! Checked decompositions for the nine finite orders in H2. -/

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem lengths_lift (f : G →g H) (hf : Function.Injective f) (C : Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf)) = lengths C := by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk

open Classical in
noncomputable def coverage (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem decomposition_iff_coverage [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, coverage C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem coverage_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage, h, Nat.add_comm]

theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f : G →g H) (hf : Function.Injective f) {C : Multiset (Cycle G)}
    (hC : IsCycleDecomposition G C) (e : Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d ∈ G.edgeSet, d.map f = e then 1 else 0) := by
  classical
  rw [coverage, Multiset.filter_map, Multiset.card_map]
  split_ifs with he
  · obtain ⟨d, hd, rfl⟩ := he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges, liftCycle, Walk.edges_map, Sym2.map.injective hf]
  · suffices h : (C.filter ((fun c => e ∈ c.edges) ∘ liftCycle f hf)) = 0 by rw [h]; rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e ∈ (c.walk.map f).edges at hc
    rw [Walk.edges_map, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact he ⟨d, c.walk.edges_subset_edgeSet hd, rfl⟩

open Classical in
open Classical in
open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r : V ≃ W)
    (hr : ∀ x y, G.Adj x y ↔ H.Adj (r x) (r y))
    {a : Multiset ℕ} {C : Multiset (Cycle G)} (hc : IsCycleDecomposition G C)
    (hl : lengths C = a) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = a := by
  classical
  let f : G →g H := ⟨r, fun {x y} h => (hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective), ?_, (lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc, if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y), (hr _ _).mpr ?_, ?_⟩
    · simpa using (mem_edgeFinset.mp he : H.Adj x y)
    · change s(r (r.symm x), r (r.symm y)) = _
      simp

end BHP
end

/- Certificates -/
section
namespace BHP.Certificate
open SimpleGraph AlspachConjecture
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Covers (C : Multiset (Cycle G)) : Prop :=
  ∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1

instance [Fintype V] (C : Multiset (Cycle G)) : Decidable (Covers G C) :=
  inferInstanceAs (Decidable (∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1))

end BHP.Certificate
end

/- Ancestor -/
section
namespace BHP
open SimpleGraph AlspachConjecture

def edgeBudget (n : ℕ) := if Odd n then n.choose 2 else n.choose 2 - n / 2

open Classical in
def Realizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C ∧ lengths C = a) ∧
  (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C ∧ lengths C = a)

structure IsAncestorList (n : ℕ) (a : Multiset ℕ) : Prop where
  bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n
  total : a.sum = edgeBudget n
  middle : (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4 → ∀ x, n ≤ x + 2 → x < n → a.count x = 0
  five_gap : 1 ≤ a.count 5 → ∀ x, n ≤ x + 4 → x < n → a.count x = 0

end BHP
end

/- SmallishShape -/
section
namespace BHP

def shape (n t f p k : ℕ) : Multiset ℕ :=
  Multiset.replicate t 3 + Multiset.replicate f 4 + Multiset.replicate p 5 +
    (if k = 0 then 0 else {k}) + {n}

theorem one_ham_shape {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1) :
    ∃ k, (k = 0 ∨ 6 ≤ k ∧ k < n ∧ k ∈ a) ∧
      a = shape n (a.count 3) (a.count 4) (a.count 5) k := by
  let s := a.filter (fun x => 6 ≤ x ∧ x < n)
  have hs : s.card ≤ 1 := ha.middle
  have hshape : a = Multiset.replicate (a.count 3) 3 + Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5 + s + {n} := by
    ext x
    simp only [s, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter,
      Multiset.count_singleton]
    have hb := ha.bounds x
    by_cases hm : x ∈ a
    · have h := hb hm
      split_ifs <;> simp_all <;> omega
    · have hz := Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    have hmem : k ∈ s := by simp [hk]
    obtain ⟨hm,hl,hu⟩ := Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k ≠ 0 by omega] using hshape⟩

end BHP
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

theorem matching_coordinates {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) :
    ∃ e : Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q, I.Adj (e p) (e q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  classical
  let mate (u : Fin n) := (Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u) : I.Adj u (mate u) := (Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u) : mate (mate u) = u := hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u) : u ≠ mate u := I.adj_sub (hm u)
  let R := {u : Fin n // u < mate u}
  let label : R × Bool → Fin n := fun (u,b) => if b then mate u else u
  have inject : Function.Injective label := by
    rintro ⟨u, b⟩ ⟨v, c⟩ h
    have hu := u.property
    have hv := v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h, hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h, hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject : Function.Surjective label := by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩, false), rfl⟩
    · exact ⟨(⟨mate u, by rwa [hi]⟩, true), hi u⟩
  let e := Equiv.ofBijective label ⟨inject,surject⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  let r : Fin (n/2) ≃ R := Fintype.equivOfCardEq (by simp only [Fintype.card_fin]; omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e, ?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c)) ↔ i = j ∧ b ≠ c
  have other : mate (label (r i,b)) = label (r i,!b) := by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h' := hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha := @inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha), by
      have := congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl, h⟩
    have hb : c = !b := by cases b <;> cases c <;> simp_all
    rw [hb, ← other]
    exact hm _

end BHP
end

/- SmallishVerifier -/
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture

def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (n % 2 = 1 ∨ x.val / 2 ≠ y.val / 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp id Ne.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (graph n).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (n % 2 = 1 ∨ x.val/2 ≠ y.val/2)))

def code {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => Nat.pair (min a.val b.val) (max a.val b.val),
    fun a b => by dsimp; rw [min_comm a.val, max_comm a.val]⟩

private theorem code_inj {n : ℕ} : Function.Injective (@code n) := by
  intro e d h
  induction e using Sym2.ind with
  | h a b =>
    induction d using Sym2.ind with
    | h c d =>
      change Nat.pair (min a.val b.val) (max a.val b.val) =
        Nat.pair (min c.val d.val) (max c.val d.val) at h
      rw [Nat.pair_eq_pair] at h
      rw [Sym2.eq_iff]
      simp only [Fin.ext_iff]
      omega

private def pathOK {n} (b : Fin n) : Fin n → List (Fin n) → Prop
  | u, [] => (graph n).Adj u b
  | u, v :: vs => (graph n).Adj u v ∧ pathOK b v vs

private instance {n} (b u : Fin n) (vs : List (Fin n)) : Decidable (pathOK b u vs) := by
  induction vs generalizing u with
  | nil => exact inferInstanceAs (Decidable ((graph n).Adj u b))
  | cons v vs ih =>
    letI := ih v
    exact inferInstanceAs (Decidable ((graph n).Adj u v ∧ pathOK b v vs))

private def path {n} (b : Fin n) : (u : Fin n) → (vs : List (Fin n)) →
    pathOK b u vs → (graph n).Walk u b
  | _, [], h => .cons h .nil
  | _, v::vs, h => .cons h.1 (path b v vs h.2)

private def edgeList {n} (b : Fin n) : Fin n → List (Fin n) → List (Sym2 (Fin n))
  | u, [] => [s(u,b)]
  | u, v::vs => s(u,v) :: edgeList b v vs

private theorem path_edges {n} (b u : Fin n) (vs) (h) :
    (path b u vs h).edges = edgeList b u vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => exact congrArg _ (ih _ _)

private theorem path_support {n} (b u : Fin n) (vs) (h) :
    (path b u vs h).support = u :: (vs ++ [b]) := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => exact congrArg _ (ih _ _)

def codes {n} : List (Fin n) → List ℕ
  | [] => []
  | u :: vs => (edgeList u u vs).map code

def valid {n} (row : List (Fin n)) : Bool :=
  match row with
  | [] => false
  | u :: vs => decide (pathOK u u vs ∧ (vs ++ [u]).Nodup ∧ (codes (u::vs)).Nodup)

private theorem row_cycle {n} (row : List (Fin n)) (h : valid row = true) :
    ∃ c : Cycle (graph n), c.length = row.length ∧ c.edges.map code = codes row := by
  cases row with
  | nil => contradiction
  | cons u vs =>
    obtain ⟨ha,hv,he⟩ := of_decide_eq_true h
    let w := path u u vs ha
    have hs : w.support = u :: (vs ++ [u]) := path_support ..
    have hw : w.edges = edgeList u u vs := path_edges ..
    have hl := w.length_support
    simp only [hs,List.length_cons,List.length_append,List.length_nil] at hl
    refine ⟨⟨u,w,Walk.isCycle_def w |>.mpr ⟨⟨?_⟩,?_,?_⟩⟩,?_,?_⟩
    · rw [hw]
      exact List.Nodup.of_map _ he
    · intro hn
      simp [hn] at hl
    · simpa only [hs,List.tail_cons] using hv
    · change w.length = vs.length + 1
      omega
    · exact congrArg _ hw

def expected (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun j =>
    ((List.range j).filter fun i => n % 2 == 1 || i/2 != j/2).map fun i => Nat.pair i j

private theorem expected_count {n} {u v : Fin n} (h : (graph n).Adj u v) :
    (expected n).count (code s(u,v)) = 1 := by
  have aux (x y : ℕ) (hy : y < n) (hxy : x < y) (ha : n%2 = 1 ∨ x/2 ≠ y/2) :
      (expected n).count (Nat.pair x y) = 1 := by
    rw [expected,List.count_flatMap]
    have step (j : ℕ) : List.count (Nat.pair x y)
        (((List.range j).filter fun i => n%2 == 1 || i/2 != j/2).map fun i => Nat.pair i j) =
          if j = y then 1 else 0 := by
      split_ifs with hj
      · subst j
        apply List.count_eq_one_of_mem
        · exact (List.nodup_range.filter _).map (fun _ _ eq => (Nat.pair_eq_pair.mp eq).1)
        · simp [List.mem_map,Nat.pair_eq_pair,hxy,ha]
      · apply List.count_eq_zero_of_not_mem
        simp [List.mem_map,Nat.pair_eq_pair,hj]
    simp only [Function.comp_def,step]
    have flags (xs : List ℕ) :
        (xs.map (fun j => (if j = y then 1 else 0 : ℕ))).sum = xs.count y := by
      induction xs with
      | nil => rfl
      | cons u us ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq]
        omega
    rw [flags]
    exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hy)
  change (expected n).count (Nat.pair (min u.val v.val) (max u.val v.val)) = 1
  rcases lt_trichotomy u.val v.val with hu|hu|hu
  · simpa [min_eq_left hu.le,max_eq_right hu.le] using aux _ _ v.isLt hu h.2
  · exact (h.1 (Fin.ext hu)).elim
  · simpa [min_eq_right hu.le,max_eq_left hu.le] using aux _ _ u.isLt hu (h.2.imp id Ne.symm)

private theorem family_of_rows {n} (rows : List (List (Fin n)))
    (h : ∀ r ∈ rows, valid r = true) :
    ∃ C : Multiset (Cycle (graph n)), lengths C = ↑(rows.map List.length) ∧
      ∀ e, coverage C e = (rows.flatMap codes).count (code e) := by
  classical
  induction rows with
  | nil => exact ⟨0, rfl, by simp [coverage]⟩
  | cons r rs ih =>
    obtain ⟨c,hl,he⟩ := row_cycle r (h _ (by simp))
    obtain ⟨D,hD,hc⟩ := ih (fun s hs => h s (by simp [hs]))
    refine ⟨c ::ₘ D, ?_, fun e => ?_⟩
    · simp only [lengths,Multiset.map_cons,List.map_cons,hl]
      exact congrArg (Multiset.cons r.length) hD
    · rw [coverage_cons,hc,List.flatMap_cons,List.count_append,← he,
        List.count_map_of_injective _ _ code_inj]
      split_ifs with hm
      · rw [List.count_eq_one_of_mem (l := c.edges) c.isCycle.edges_nodup hm]
      · rw [List.count_eq_zero_of_not_mem hm]

private def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| mask xs

private theorem mem_mask (xs : List ℕ) (e : ℕ) :
    (mask xs).testBit e = true ↔ e ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def consume : ℕ → List ℕ → Bool
  | m, [] => m == 0
  | m, x :: xs => m.testBit x && consume (m ^^^ (1 <<< x)) xs

private theorem count_consume {xs : List ℕ} {m : ℕ} (h : consume m xs = true) (e : ℕ) :
    xs.count e = if m.testBit e then 1 else 0 := by
  induction xs generalizing m with
  | nil =>
    have hm : m = 0 := by simpa [consume] using h
    simp [hm]
  | cons x xs ih =>
    simp only [consume, Bool.and_eq_true] at h
    obtain ⟨hx, rest⟩ := h
    have hc := ih rest
    by_cases he : x = e
    · subst x
      simp [Nat.testBit_xor, Nat.one_shiftLeft, hx] at hc ⊢
      exact hc
    · simp [Nat.testBit_xor, Nat.one_shiftLeft, he] at hc ⊢
      exact hc

theorem certified {n} (rows : List (List (Fin n)))
    (hv : rows.all valid = true)
    (hc : consume (mask (expected n)) (rows.flatMap codes) = true) :
    ∃ C : Multiset (Cycle (graph n)), IsCycleDecomposition _ C ∧ lengths C = ↑(rows.map List.length) := by
  obtain ⟨C,hL,hE⟩ := family_of_rows rows (List.all_eq_true.mp hv)
  refine ⟨C,(decomposition_iff_coverage _).mpr ?_,hL⟩
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hm : (mask (expected n)).testBit (code s(u,v)) = true :=
      (mem_mask _ _).2 (List.count_pos_iff.mp (by rw [expected_count (mem_edgeFinset.mp he)]; decide))
    rw [hE, count_consume hc, hm]
    rfl

end BHP.SmallishVerifier
end

/- SmallishPacked -/
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture

private def pairCoordinates {n : ℕ} (h : Even n) : Fin n ≃ Fin (n/2) × Bool where
  toFun x := (⟨x.val / 2, by obtain ⟨k,hk⟩ := h; omega⟩, decide (x.val % 2 = 1))
  invFun := fun (i,b) => ⟨2*i.val + b.toNat, by cases b <;> simp <;> omega⟩
  left_inv := by
    intro x
    apply Fin.ext
    by_cases hx : x.val % 2 = 1 <;> simp [hx] <;> omega
  right_inv := by
    rintro ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff]
    omega

private theorem transfer {n : ℕ} {a : Multiset ℕ} {C : Multiset (Cycle (graph n))}
    (hC : IsCycleDecomposition _ C) (hL : lengths C = a) : Realizes n a := by
  classical
  constructor
  · intro ho
    refine transport_decomposition (Equiv.refl _) ?_ hC hL
    intro u v
    change (u ≠ v ∧ (n%2 = 1 ∨ _)) ↔ u ≠ v
    simp [Nat.odd_iff.mp ho]
  · intro he I hI
    obtain ⟨r,hr⟩ := matching_coordinates I hI
    let q := pairCoordinates he
    let g := q.trans r
    refine transport_decomposition g ?_ hC hL
    intro u v
    change (u ≠ v ∧ (n%2 = 1 ∨ u.val/2 ≠ v.val/2)) ↔
      g u ≠ g v ∧ ¬ I.Adj (r (q u)) (r (q v))
    rw [hr,g.injective.ne_iff]
    have hp : (q u).1 = (q v).1 ↔ u.val/2 = v.val/2 := Fin.ext_iff
    have hn : n%2 ≠ 1 := by obtain ⟨k,hk⟩ := he; omega
    simp only [hn,false_or]
    constructor
    · exact fun h => ⟨h.1,fun hh => h.2 (hp.mp hh.1)⟩
    · rintro ⟨hne,hm⟩
      exact ⟨hne,fun h => hm ⟨hp.mpr h,fun hs => hne (q.injective (Prod.ext (hp.mpr h) hs))⟩⟩

structure Key where
  t : ℕ
  f : ℕ
  p : ℕ
  k : ℕ
  deriving DecidableEq, BEq, Repr

def Key.lengths (v : Key) (n : ℕ) : List ℕ :=
  List.replicate v.t 3 ++ List.replicate v.f 4 ++ List.replicate v.p 5 ++
    (if v.k = 0 then [] else [v.k]) ++ [n]

private theorem shape_eq (v : Key) (n : ℕ) :
    (v.lengths n : Multiset ℕ) = shape n v.t v.f v.p v.k := by
  by_cases h : v.k = 0 <;> simp only [Key.lengths,shape,h,if_true,if_false,← Multiset.coe_add,
    Multiset.coe_replicate,Multiset.coe_singleton]
  rfl

private def unpack (n : ℕ) [NeZero n] : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | l+1, w => Fin.ofNat n (w%32) :: unpack n l (w/32)

def verify (n : ℕ) [NeZero n] (v : Key) (words : List ℕ) : Bool :=
  let rows := (v.lengths n).zipWith (unpack n) words
  rows.all valid && consume (mask (expected n)) (rows.flatMap codes) &&
    rows.map List.length == v.lengths n

theorem verify_sound (n : ℕ) [NeZero n] (v : Key) (words : List ℕ)
    (h : verify n v words = true) : Realizes n (shape n v.t v.f v.p v.k) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨C,hC,hL⟩ := certified _ h.1.1 h.1.2
  exact transfer hC (hL.trans ((congrArg (fun l : List ℕ => (l : Multiset ℕ)) h.2).trans (shape_eq v n)))

end BHP.SmallishVerifier
end

/- Thresholds -/
section
namespace BHP

def Smallish (n fours fives : ℕ) : Prop :=
  (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ)) ∧
    3 ≤ fives ∧ (n = 24 → 2 ≤ fours)

end BHP
end

/- SmallishKeys -/
section
namespace BHP.SmallishVerifier

def keys (n : ℕ) : List Key :=
  (List.range ((n-10)/3 + 1)).flatMap fun t =>
  (List.range ((n-6)/2 + 1)).flatMap fun f =>
  (List.range (n-4)).flatMap fun k =>
  let p := (edgeBudget n - (n+3*t+4*f+k))/5
  if (k = 0 ∨ 6 ≤ k) ∧ (n = 24 → 2 ≤ f) ∧ 3 ≤ p ∧
      3*t + 4*f + 5*p + k + n = edgeBudget n then
    [⟨t,f,p,k⟩]
  else []

theorem smallish_key {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (hs : Smallish n (a.count 4) (a.count 5)) :
    ∃ v ∈ keys n, a = shape n v.t v.f v.p v.k := by
  obtain ⟨k,hk,he⟩ := one_ham_shape (by omega) ha hh
  obtain ⟨_,hp,h24⟩ := hs
  have ht := ha.fives_threes (by omega : 2 ≤ a.count 5)
  have hf := ha.fives_fours hp
  have hkm : k ≤ n-5 := by
    rcases hk with rfl | ⟨_,hku,hkm⟩
    · omega
    · have := ha.five_gap (by omega) k
      have := Multiset.count_pos.mpr hkm
      omega
  have hsum := (congrArg Multiset.sum he).symm.trans ha.total
  simp only [shape,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton] at hsum
  have ht' : 3*a.count 3 + 4*a.count 4 + 5*a.count 5 + k + n = edgeBudget n := by
    split_ifs at hsum <;> simp only [Multiset.sum_zero,Multiset.sum_singleton] at hsum <;> omega
  have heq : (edgeBudget n - (n+3*a.count 3+4*a.count 4+k))/5 = a.count 5 := by omega
  refine ⟨⟨_,_,_,k⟩,?_,he⟩
  simp only [keys,List.mem_flatMap,List.mem_range]
  refine ⟨a.count 3,by omega,a.count 4,by omega,k,by omega,?_⟩
  rw [heq,if_pos ⟨hk.imp id (fun h => h.1),h24,hp,ht'⟩]
  exact List.mem_singleton_self _

end BHP.SmallishVerifier
end

namespace BHP.SmallishVerifier.Order15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 18, 0⟩, verify_sound 15 ⟨0, 0, 18, 0⟩ [6525956, 8719557, 10498249, 10653803, 8461673, 5349516, 2137198, 7603488, 14682504, 14004462, 1485260, 1052069, 11610254, 365645, 10695975, 3182892, 6656424, 2406438, 1595650616166615070090] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 16, 10⟩, verify_sound 15 ⟨0, 0, 16, 10⟩ [13829194, 11865357, 4634821, 8687687, 11995564, 4531207, 14981475, 7444494, 8716686, 10694757, 4232256, 12725249, 5703015, 9838946, 13731049, 4461859, 427718686782506, 1482817292666044585321] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 16, 6⟩, verify_sound 15 ⟨0, 1, 16, 6⟩ [200128, 38244, 14035239, 6558729, 3290306, 4424005, 6621324, 363810, 3586124, 12891496, 9710020, 10585165, 103848, 5483564, 8436103, 14946501, 12000298, 78939335, 11955111890158233919591] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 15, 7⟩, verify_sound 15 ⟨0, 2, 15, 7⟩ [13762, 199716, 4631593, 15050790, 11777221, 5583943, 10753038, 6533418, 275846, 11937892, 3422432, 11634720, 2302092, 1287342, 9868328, 11808777, 4426914, 2453026954, 7491980400597723942345] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 14, 8⟩, verify_sound 15 ⟨0, 3, 14, 8⟩ [370058, 341280, 273603, 14848256, 6456775, 4199657, 14983403, 8424685, 12622146, 8719750, 1390665, 13837419, 242125, 4567202, 199073, 13805796, 14780452, 380378386816, 16754625914074482980232] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 13, 9⟩, verify_sound 15 ⟨0, 4, 13, 9⟩ [373804, 398541, 363974, 99620, 8527170, 12915744, 2567395, 2242565, 13643047, 8817831, 5539883, 6623239, 9776269, 2100524, 6594881, 3422598, 14852106, 8191650050177, 3992651896011719054762] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 16, 7⟩, verify_sound 15 ⟨1, 0, 16, 7⟩ [8397, 2528516, 2373831, 3608928, 10760421, 5613569, 12690594, 9809934, 2138406, 1385862, 9874657, 2563081, 1186126, 3477509, 12751082, 4294029, 11603374, 6819951843, 3845322418420504146987] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 15, 8⟩, verify_sound 15 ⟨1, 1, 15, 8⟩ [7206, 339244, 5615886, 9765960, 4399116, 4536674, 14689380, 9899181, 8752453, 11734273, 10923240, 3578882, 5289161, 1193420, 2268297, 209060, 13641954, 208716005422, 12992499953207866701060] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 14, 9⟩, verify_sound 15 ⟨1, 2, 14, 9⟩ [4291, 65865, 302414, 7803277, 12658727, 15115424, 11767076, 2269185, 11607232, 10662091, 9802848, 8586658, 15081798, 11643016, 5452935, 8695843, 14724520, 5944640997505, 6432593139535732546564] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 15, 0⟩, verify_sound 15 ⟨1, 3, 15, 0⟩ [2379, 36267, 467169, 471366, 8694947, 178500, 341250, 11540551, 8430981, 14790912, 13632716, 3442858, 4502606, 233673, 5385673, 6664259, 4232419, 7770378, 7549996, 6133942112309125357005] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 13, 10⟩, verify_sound 15 ⟨1, 3, 13, 10⟩ [2412, 400673, 237930, 367747, 10695747, 2240712, 1384749, 2135374, 9615494, 13771790, 5385671, 6759488, 11710720, 4522209, 3577025, 8421477, 396557, 506229619469507, 12259130539652206232941] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 13, 6⟩, verify_sound 15 ⟨1, 4, 13, 6⟩ [12648, 174115, 39949, 197634, 69859, 13930762, 3549636, 10495047, 8694114, 6529129, 6692264, 11706823, 4405541, 2428933, 11731053, 13809766, 2142669, 1225003, 12715467, 6171633865631933500742] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 15 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 15) : Realizes 15 (shape 15 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order15

namespace BHP.SmallishVerifier.Order16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 18, 6⟩, verify_sound 16 ⟨0, 0, 18, 6⟩ [10915208, 2308461, 1449094, 1123496, 14919684, 15860903, 9480288, 12039431, 15010149, 11736132, 9868614, 11582659, 8501259, 7770403, 15806793, 9668620, 4470819, 12779791, 14102703, 309796025276708625425858] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 17, 11⟩, verify_sound 16 ⟨0, 0, 17, 11⟩ [9765027, 7768554, 3420621, 9509931, 5703047, 14822409, 12762147, 15021250, 15042822, 4272335, 4470796, 3384448, 10682629, 13995496, 5539019, 4534631, 1489922, 1486796660840548, 491400628957839294342340] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 17, 7⟩, verify_sound 16 ⟨0, 1, 17, 7⟩ [343109, 4206635, 8561677, 6633506, 9678276, 12813508, 7808421, 2433129, 16091404, 11541836, 4522477, 12682658, 16029799, 3474688, 16005281, 3309771, 9845163, 13836419, 16280652004, 574216419718857974940099] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 16, 8⟩, verify_sound 16 ⟨0, 2, 16, 8⟩ [144737, 328898, 9681152, 14851456, 3153327, 6395214, 8892516, 333999, 16029953, 14102885, 4595819, 1123747, 1474629, 12030144, 1444103, 4537422, 5541192, 4503911, 220460035372, 493635065429040404339048] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 15, 9⟩, verify_sound 16 ⟨0, 3, 15, 9⟩ [428399, 110759, 2349, 3572928, 5280136, 14004430, 1124457, 7474338, 1507503, 15868231, 13837802, 16121986, 14855364, 13872232, 8433963, 500169, 6465986, 4496778, 8181050813448, 90254313083185965153480] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 16, 0⟩, verify_sound 16 ⟨0, 4, 16, 0⟩ [197999, 362821, 297359, 470252, 13973611, 13673608, 277582, 9867456, 1153359, 6361101, 14911745, 13795715, 4564207, 7505284, 5515279, 14814537, 7768067, 8792103, 6556846, 5647561, 344121065728174868993228] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 14, 10⟩, verify_sound 16 ⟨0, 4, 14, 10⟩ [205920, 436385, 494789, 407919, 10625449, 6792206, 15776162, 9608322, 7844961, 340194, 8468714, 4694179, 6334539, 11937224, 10595470, 6557060, 5604480, 399783, 255123613188457, 52241731121191998305417] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 14, 6⟩, verify_sound 16 ⟨0, 5, 14, 6⟩ [105805, 199041, 109578, 37090, 468072, 6657103, 14754284, 5283117, 3322209, 3355660, 1347951, 9634245, 12787879, 12915721, 13777135, 3641550, 2402573, 7702656, 4456938, 483762218, 274344697718193836636205] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 13, 11⟩, verify_sound 16 ⟨0, 5, 13, 11⟩ [310438, 67017, 363808, 471085, 403877, 1256522, 2301989, 8469895, 10719334, 4469967, 13762955, 2111597, 274725, 7512393, 2229486, 16070923, 4590635, 3473895, 17356176524196003, 536433890348350458439851] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 17, 8⟩, verify_sound 16 ⟨1, 0, 17, 8⟩ [6603, 1348685, 15739269, 6626351, 10927363, 9510054, 12787842, 5571853, 2556303, 14812547, 15109418, 14913896, 3519791, 1125550, 13873408, 9442407, 4697312, 2369670, 379232293164, 356986478237039625308171] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 16, 9⟩, verify_sound 16 ⟨1, 1, 16, 9⟩ [15528, 69931, 7682179, 2305160, 10990633, 4403439, 5474350, 7348545, 1318243, 5582950, 1446927, 11936973, 3312008, 15803851, 466345, 10498189, 3577184, 6792302, 15839917114568, 494018185520097409533288] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 17, 0⟩, verify_sound 16 ⟨1, 2, 17, 0⟩ [2215, 363758, 265258, 9932878, 15742092, 15803592, 14128577, 4233643, 10787974, 1278345, 14947652, 14683469, 9871747, 3638662, 11776322, 2107624, 376005, 11710918, 8758400, 5278115, 307081020189268208857441] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item12 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 15, 10⟩, verify_sound 16 ⟨1, 2, 15, 10⟩ [7625, 504009, 103783, 8823969, 16160196, 7477666, 3539150, 3418528, 12717102, 2136232, 4271306, 10880137, 9811168, 11639054, 75823, 15894923, 1409351, 8890528, 255238567595308, 48485509457393798817901] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item13 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 15, 6⟩, verify_sound 16 ⟨1, 3, 15, 6⟩ [8355, 365632, 42469, 337027, 3508647, 9550245, 343406, 5574880, 198956, 15874093, 12814383, 2369743, 8788263, 13051299, 6656257, 99661, 11571400, 11778317, 6467662, 406863082, 242171538276903157768675] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item14 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 14, 11⟩, verify_sound 16 ⟨1, 3, 14, 11⟩ [11469, 436354, 74990, 65638, 13055205, 399812, 3576074, 9904480, 12655624, 11576483, 14723147, 3423561, 12917807, 8824295, 15935650, 11711524, 3282958, 16101413, 6799552211562633, 354289400883059126407403] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item15 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 14, 7⟩, verify_sound 16 ⟨1, 4, 14, 7⟩ [13382, 174566, 440612, 374242, 99468, 1124494, 2337833, 1224134, 363823, 6296682, 3350766, 13676745, 10920032, 15834501, 8459563, 10715393, 11673932, 15860012, 14957797, 15437274528, 266199419916588805077321] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item16 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 13, 8⟩, verify_sound 16 ⟨1, 5, 13, 8⟩ [15499, 172431, 492960, 435307, 197006, 309351, 2271369, 5246441, 3475597, 6393899, 2529326, 5712257, 5473579, 6569381, 7673932, 8622467, 2594952, 466344, 9841674, 285650984302, 47632068498027724353699] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item17 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 18, 0⟩, verify_sound 16 ⟨2, 0, 18, 0⟩ [7490, 6509, 400490, 1416205, 15905889, 10919172, 6555076, 14790984, 12648622, 13927502, 12748015, 2598214, 4494604, 10944879, 11705646, 2395333, 12779627, 15732808, 4689165, 4564161, 281219931504192821466212] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item18 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 16, 10⟩, verify_sound 16 ⟨2, 0, 16, 10⟩ [5578, 1381, 2500004, 433451, 10489287, 3647688, 14688301, 15872167, 9579914, 10593476, 2567277, 7471298, 3357985, 8619468, 16001068, 2274785, 9601506, 4467918, 250008075414592, 380462115366726739821773] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item19 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 16, 6⟩, verify_sound 16 ⟨2, 1, 16, 6⟩ [15686, 1381, 301410, 4594082, 1250734, 1187203, 174180, 4627496, 15075813, 8618285, 14880105, 10759182, 2563552, 2336774, 7453989, 1122796, 1544521, 15052968, 4568169, 271594828, 348698120158306438946828] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item20 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 15, 11⟩, verify_sound 16 ⟨2, 1, 15, 11⟩ [9568, 232, 132204, 4664554, 11582732, 15010277, 7387247, 6366529, 2271246, 12881314, 5637544, 8764622, 4490502, 3292582, 10919206, 15742412, 142499, 4260007, 3738416179226027, 88766176625403506078881] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item21 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 15, 7⟩, verify_sound 16 ⟨2, 2, 15, 7⟩ [1161, 5324, 200713, 164267, 10951011, 14921984, 14761253, 15108425, 15774920, 3279215, 16158148, 11672588, 6366304, 328939, 13084834, 3422246, 8729761, 8461797, 3385729, 4738788652, 40157636508732431118795] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item22 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 14, 8⟩, verify_sound 16 ⟨2, 3, 14, 8⟩ [10697, 13799, 164941, 267723, 341442, 9666818, 6690272, 12889159, 14782881, 5246155, 2309452, 14945702, 3184810, 7447690, 5544071, 15765899, 13076494, 9450753, 11673921, 137815666799, 51957786244713314062791] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item23 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 13, 9⟩, verify_sound 16 ⟨2, 4, 13, 9⟩ [4397, 7171, 470209, 492843, 114088, 403906, 6437282, 10556771, 10787271, 6787114, 11575309, 7421228, 7612425, 9547790, 5277958, 6723020, 3186149, 5640256, 5516423, 3436355796301, 199606719901260058140810] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item24 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 14, 0⟩, verify_sound 16 ⟨2, 5, 14, 0⟩ [11270, 14540, 233729, 332195, 113740, 212195, 460160, 9928933, 6337892, 6465549, 5505325, 4236738, 12006663, 2273641, 8792111, 66723, 2369959, 7809324, 4697198, 4495619, 5744715, 538756878815250468966405] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item25 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 12, 10⟩, verify_sound 16 ⟨2, 5, 12, 10⟩ [9440, 13573, 170474, 297227, 427367, 164265, 362885, 7682404, 7840972, 15773707, 3650631, 6558090, 13047016, 3554446, 3577897, 14716992, 4535753, 10557795, 8431619, 141027481650278, 265712779305139889995982] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11, item12, item13, item14, item15, item16, item17, item18, item19, item20, item21, item22, item23, item24, item25]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 16 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 16) : Realizes 16 (shape 16 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order16

namespace BHP.SmallishVerifier.Order17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 22, 9⟩, verify_sound 17 ⟨0, 0, 22, 9⟩ [4367884, 12755267, 2332784, 14988450, 12035073, 3423271, 9480203, 14027078, 4536354, 10786992, 14893319, 201059, 11928770, 472332, 8463595, 14844336, 8534113, 16131342, 6692367, 14002660, 13734122, 4209825, 16564794949869, 7686105890499825312892936] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 23, 0⟩, verify_sound 17 ⟨0, 1, 23, 0⟩ [376909, 7383490, 3388932, 8859943, 16032130, 12689482, 34979, 10650091, 3183885, 11928772, 5618160, 2293897, 240844, 15867398, 4236290, 3445990, 16169160, 10599824, 8533290, 15204707, 9962763, 343214, 4654501, 10727846, 15726074227025217006514314] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 21, 10⟩, verify_sound 17 ⟨0, 1, 21, 10⟩ [367045, 1214699, 7536943, 9576871, 1193480, 16890894, 9611629, 2603112, 395723, 6632548, 16098625, 14097583, 12812393, 16778698, 2622570, 8390799, 6594800, 14811468, 12784747, 8564874, 13799948, 1480777, 247605283531843, 2469915820476324375958541] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 21, 6⟩, verify_sound 17 ⟨0, 2, 21, 6⟩ [377094, 305153, 14877771, 15859914, 10913287, 15901793, 12948996, 13862054, 17110432, 15801358, 14986468, 2261484, 10880355, 13050221, 2229709, 3548646, 17280322, 17211726, 14753955, 269795, 4365704, 4623625, 7548937, 203735140, 11126344432498397895762413] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 20, 11⟩, verify_sound 17 ⟨0, 2, 20, 11⟩ [397357, 468352, 8882352, 110759, 15213602, 437488, 3508560, 1155466, 11730988, 2302083, 7805066, 13803849, 5540068, 10598799, 8393929, 8750541, 7378406, 2634880, 3388741, 15874409, 371151, 16105677, 13725726868505858, 13452144325182279636984261] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 20, 7⟩, verify_sound 17 ⟨0, 3, 20, 7⟩ [245800, 112875, 376008, 9669072, 172135, 8788073, 11835850, 5575041, 1188162, 1152358, 4365707, 5715276, 12888557, 5673478, 4437090, 9516078, 16024008, 9603556, 6422570, 15827216, 7846241, 6357517, 3680268, 11895454733, 2735764526153579456729548] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 19, 12⟩, verify_sound 17 ⟨0, 3, 19, 12⟩ [334952, 11778, 141424, 1511808, 12027269, 8889670, 14779461, 13736300, 3226793, 2466957, 15175948, 7542092, 6816194, 435240, 12779760, 13970661, 8631344, 15934986, 13996070, 2439463, 15041704, 503908, 3920043566152197, 18754221471321782855149607] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 19, 8⟩, verify_sound 17 ⟨0, 4, 19, 8⟩ [427330, 537760, 310696, 466345, 8555873, 4571369, 14729603, 4686152, 13836388, 2228619, 6628399, 13638926, 5475401, 14860358, 1451523, 17271182, 12720303, 5610561, 4370759, 6692928, 6521867, 16102723, 11876840, 485683831904, 13638508142632741002089550] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 18, 9⟩, verify_sound 17 ⟨0, 5, 18, 9⟩ [131272, 361648, 330896, 498048, 401577, 15836204, 336961, 15042563, 1291398, 6830381, 6627822, 14130306, 8825072, 9805188, 6465922, 8432098, 13648270, 8753187, 1512591, 14165221, 11543747, 2439431, 11932781, 12627307076613, 10029313169335509327352256] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 22, 6⟩, verify_sound 17 ⟨1, 0, 22, 6⟩ [10600, 1114382, 6398370, 2594983, 5258472, 10492418, 9571722, 10990949, 15042700, 1052101, 13681123, 4436462, 14910726, 3188939, 15217897, 9875968, 16956707, 11837583, 1254923, 7440842, 4403552, 2270600, 13807652, 541406215, 16939212790539963456658637] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 21, 11⟩, verify_sound 17 ⟨1, 0, 21, 11⟩ [5352, 4399439, 10853891, 5319119, 9472199, 278956, 140645, 39395, 9781702, 15078530, 6394923, 11966788, 1577063, 1489167, 12779810, 15735888, 429358, 17173579, 2371887, 14717195, 10531309, 10663047, 15877404429921671, 13873614067925322092027939] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 21, 7⟩, verify_sound 17 ⟨1, 1, 21, 7⟩ [169, 474189, 3320014, 9683204, 1159405, 17178637, 3376271, 12724651, 6462957, 11714592, 9832904, 70787, 5713165, 6406216, 14990656, 5750977, 9867270, 8624195, 13049190, 15774027, 11643108, 17106985, 10782862, 13396651520, 18365889736166668445780192] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item12 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 20, 12⟩, verify_sound 17 ⟨1, 1, 20, 12⟩ [1319, 497094, 9900203, 16064812, 300235, 6722787, 3228001, 14025924, 7553518, 503175, 15869005, 41028, 6294666, 17176867, 14166375, 10946947, 13669902, 2113665, 13901129, 14942371, 12860490, 4602216, 254854711604263984, 2620929586642591551897862] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item13 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 20, 8⟩, verify_sound 17 ⟨1, 2, 20, 8⟩ [16744, 362921, 302240, 39395, 16848362, 9767365, 15736140, 13905930, 13739406, 4240742, 4490475, 13122695, 11932782, 208939, 2304136, 13842479, 4261198, 147912, 8494597, 3358722, 14911977, 15964456, 14028133, 451150087280, 15733130385958665450592519] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item14 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 19, 9⟩, verify_sound 17 ⟨1, 3, 19, 9⟩ [1322, 134544, 499918, 498794, 2195716, 5356974, 1186984, 2366796, 14002369, 11011528, 3576265, 38096, 16036262, 9963979, 11932674, 17015951, 136715, 2531430, 10556704, 10944749, 11713571, 1446247, 7548172, 15956893050060, 18587460815574880842123307] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item15 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 20, 0⟩, verify_sound 17 ⟨1, 4, 20, 0⟩ [13600, 200995, 468131, 496672, 273607, 17180931, 14163975, 1551881, 3507712, 10919972, 4687975, 12594499, 144554, 15208719, 13670668, 14924897, 9650666, 4592910, 5703975, 13993990, 2306273, 13053231, 15014989, 16855397, 6459466, 9752883753169724864005513] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item16 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 18, 10⟩, verify_sound 17 ⟨1, 4, 18, 10⟩ [9642, 81289, 266572, 277793, 471183, 16059632, 13866384, 11810825, 438474, 6335503, 13799489, 9548132, 3350544, 3150277, 9706981, 13702347, 4636016, 12585057, 8927651, 6593986, 10666183, 2328011, 8553794, 499185931004259, 6046366702117727787626731] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item17 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 18, 6⟩, verify_sound 17 ⟨1, 5, 18, 6⟩ [15502, 466178, 46351, 527530, 468451, 374945, 8529230, 8927622, 4537409, 8401321, 45296, 4727970, 16125189, 2494819, 428549, 10728808, 7354565, 2337984, 5645421, 15740429, 138442, 17280321, 1153097, 7442625, 447098150, 10884245794220078484953575] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item18 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 17, 11⟩, verify_sound 17 ⟨1, 5, 17, 11⟩ [8302, 494816, 107562, 538859, 199040, 115104, 8826982, 9634976, 1451522, 13869060, 17116192, 5713168, 14717261, 12946602, 6790533, 13085840, 4653123, 10696174, 9773231, 6688935, 8459556, 1542509, 10564903, 7967279534883300, 10141616520640171156537679] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item19 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 21, 8⟩, verify_sound 17 ⟨2, 0, 21, 8⟩ [12417, 4256, 11962689, 3420516, 14161996, 2268360, 5541322, 7487595, 6700099, 6767085, 80035, 10630443, 16097799, 9837896, 15930755, 6332868, 13811758, 11544037, 526694, 13908999, 15764906, 9972110, 10787872, 76705698081, 13844948147318645390213520] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item20 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 20, 9⟩, verify_sound 17 ⟨2, 1, 20, 9⟩ [4526, 13352, 137674, 8856907, 11705548, 12689930, 5314979, 7746850, 16979075, 7670159, 12883460, 1582348, 7341421, 4207695, 82286, 8600581, 5742602, 11633167, 2561059, 9943424, 9804097, 6328547, 1553927, 4715273592907, 11107420159335502060104163] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item21 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 21, 0⟩, verify_sound 17 ⟨2, 2, 21, 0⟩ [4551, 14506, 468045, 74127, 3322288, 17141167, 9675233, 7672160, 16857572, 11780136, 10882273, 10551814, 7515596, 12716235, 12596486, 10588333, 9765040, 17049066, 211055, 1250795, 9636939, 1051918, 12617897, 8398244, 6423975, 548239809029523675057444] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item22 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 19, 10⟩, verify_sound 17 ⟨2, 2, 19, 10⟩ [2403, 16520, 232578, 112808, 7842976, 9634049, 1258786, 6526474, 6698434, 1486288, 2531727, 12943843, 14893537, 10662916, 8728578, 5347599, 10793195, 11735529, 14951596, 3487753, 1163559, 14824775, 7472144, 353357869203887, 4126475586335468841077056] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item23 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 19, 6⟩, verify_sound 17 ⟨2, 3, 19, 6⟩ [13804, 5377, 176423, 15719, 462117, 15111233, 2636906, 17245261, 2101734, 11968000, 15019080, 3541126, 13110411, 15172743, 3507397, 14821632, 1290445, 17082539, 14893323, 12586410, 10690945, 9584672, 3381544, 9863503, 142838245, 12699631388074654468317671] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item24 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 18, 11⟩, verify_sound 17 ⟨2, 3, 18, 11⟩ [9354, 8495, 197635, 426212, 374854, 13928933, 6725679, 14723469, 3211597, 4570337, 12629347, 9977155, 9644108, 14982512, 12589192, 4598946, 5488750, 180558, 4700357, 2135368, 8925411, 17210820, 526696, 16900903648107724, 4208891358010259336766468] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item25 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 18, 7⟩, verify_sound 17 ⟨2, 4, 18, 7⟩ [16811, 16526, 45506, 427144, 334114, 105806, 8565152, 107655, 11649408, 6405634, 10788207, 7807055, 7737680, 5389322, 6300935, 1218827, 11707778, 6721900, 15895885, 5678112, 14878185, 1581450, 13733959, 1522947, 481509538, 7405271725102090998058383] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item26 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 17, 12⟩, verify_sound 17 ⟨2, 4, 17, 12⟩ [12749, 16773, 493699, 5352, 208034, 373935, 15871021, 7549263, 10490151, 10782977, 8756265, 14779872, 13729863, 7749120, 1186306, 434507, 3314114, 17152228, 11936259, 9873605, 9443436, 5292366, 6601998, 327924992260060686, 2916630882850969817956651] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item27 : {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 17, 8⟩, verify_sound 17 ⟨2, 5, 17, 8⟩ [13319, 16877, 465184, 505932, 538721, 213120, 44551, 13992426, 13012288, 10850416, 7804264, 11638959, 3545152, 13806025, 1313964, 11608199, 15926596, 8912937, 16040103, 2234634, 5549448, 9516068, 13835662, 1516002, 320382077031, 13832300272724433877146950] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 17 (shape 17 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11, item12, item13, item14, item15, item16, item17, item18, item19, item20, item21, item22, item23, item24, item25, item26, item27]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 17 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 17) : Realizes 17 (shape 17 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order17

namespace BHP.SmallishVerifier.Order18

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 24, 6⟩, verify_sound 18 ⟨0, 0, 24, 6⟩ [15802539, 16860173, 15020400, 10990694, 2562432, 13083182, 14094577, 16254097, 5282339, 8783303, 8721414, 14001349, 3523631, 10718352, 6825195, 5645649, 361892, 13107459, 9576802, 308463, 6424751, 2533473, 10558852, 8852769, 110559472, 173236917908020288097881547] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 23, 11⟩, verify_sound 18 ⟨0, 0, 23, 11⟩ [10792488, 5714210, 15773137, 13975910, 18036777, 3355150, 570858, 16953824, 14000336, 2464812, 17966562, 15905928, 3485825, 10728486, 7867808, 18157671, 5353478, 14947623, 14827017, 16851172, 263246, 3148200, 171403, 5983692038376993, 429743694931434691704926757] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 23, 7⟩, verify_sound 18 ⟨0, 1, 23, 7⟩ [111809, 5686538, 17177034, 17273187, 4203984, 10927462, 15237443, 5743017, 15928457, 12731493, 7870605, 7356706, 6553705, 15053124, 408621, 2102785, 2229520, 10798567, 11798921, 5810246, 7607345, 7703011, 18227650, 14691367, 7920366949, 671573720556608102384090118] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 22, 12⟩, verify_sound 18 ⟨0, 1, 22, 12⟩ [533647, 9874626, 12029188, 7376272, 1621259, 12757006, 7415848, 17114662, 5260674, 13910177, 3283278, 12845479, 107724, 2475137, 10913932, 11999248, 9841671, 4661805, 10984616, 2588974, 1545638, 7456068, 5606926, 271430301466666030, 366759646027245282816796907] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 22, 8⟩, verify_sound 18 ⟨0, 2, 22, 8⟩ [264196, 99520, 13878626, 10786242, 3641776, 10716518, 12787758, 16844320, 12632425, 10948133, 2498726, 7810153, 5740833, 7487659, 11047120, 2327025, 1191949, 12760560, 18230541, 464997, 9578766, 18137320, 7451951, 8890755, 485414502733, 88261636621259673471267045] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 21, 13⟩, verify_sound 18 ⟨0, 2, 21, 13⟩ [472132, 429062, 11539537, 6556033, 12763240, 525575, 11995622, 1383781, 7900656, 7386383, 13994287, 15746468, 11938064, 13976976, 3473868, 14946822, 14847111, 11571529, 15776069, 5538065, 4594982, 9472209, 11642255, 3982448784408101190, 238473762899559081695228940] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 21, 9⟩, verify_sound 18 ⟨0, 3, 21, 9⟩ [470050, 343047, 407687, 11641026, 9549840, 7807106, 8566049, 8786240, 8886443, 3490279, 7640392, 3681664, 15908941, 1457450, 368141, 5812419, 7769217, 12895269, 17253452, 10560653, 17973283, 14009550, 208369, 10695953, 4408185273382, 134355207756964413177903436] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 22, 0⟩, verify_sound 18 ⟨0, 4, 22, 0⟩ [537736, 173539, 471213, 557222, 5713025, 4204590, 11798953, 6793603, 16843105, 18333699, 16001543, 14202987, 16162146, 263271, 3289392, 14945575, 6664206, 12622146, 12793159, 12099760, 18120898, 4531247, 13666536, 18234538, 7506065, 16978222, 403867637974407886346355107] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 20, 10⟩, verify_sound 18 ⟨0, 4, 20, 10⟩ [276781, 557541, 342435, 263632, 2338313, 14825003, 3650576, 10620357, 2596971, 200743, 6632492, 3391017, 6553937, 9945223, 17925476, 8471946, 6664197, 16825733, 2556044, 6719824, 13869413, 17868103, 16849196, 5517767, 151011118451919, 562457539818151089622460454] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 20, 6⟩, verify_sound 18 ⟨0, 5, 20, 6⟩ [210436, 40226, 106703, 241029, 15533, 4237320, 3192144, 15091043, 6362115, 17276032, 12829953, 6469643, 14192974, 17864006, 562284, 9897478, 4698411, 13869545, 18160649, 10784290, 8461838, 8798565, 2630703, 16064939, 6688846, 371625102, 274818191475270359687020078] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 19, 11⟩, verify_sound 18 ⟨0, 5, 19, 11⟩ [266350, 442505, 45570, 459306, 206148, 12593410, 3457389, 12099747, 243787, 12715561, 15801901, 10726572, 6821288, 1359370, 5572800, 13869094, 300520, 3183856, 10591279, 14101988, 6407342, 70191, 11583948, 16130406, 15911344586993873, 201074876436901920976908834] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 19, 7⟩, verify_sound 18 ⟨0, 6, 19, 7⟩ [108033, 498183, 166216, 362732, 427400, 312335, 307304, 6725160, 344452, 1551557, 12926082, 11576781, 17940898, 2298382, 17999274, 230604, 11839680, 3383662, 82093, 7682603, 16157905, 5574927, 11710916, 5708931, 17860900, 3235947023, 619167517915769949499992171] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item12 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 18, 12⟩, verify_sound 18 ⟨0, 6, 18, 12⟩ [170402, 41166, 528611, 276709, 373065, 65969, 13736263, 7422156, 5636651, 15737351, 4759627, 15827248, 4538720, 1391906, 4621603, 2600046, 12852590, 8897572, 1262917, 206277, 13993359, 3482021, 12652849, 10928142, 151404438405481998, 514001705336680039973920302] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item13 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 23, 8⟩, verify_sound 18 ⟨1, 0, 23, 8⟩ [17510, 16258502, 10623056, 242732, 3654889, 2567567, 5284870, 11600360, 11839651, 9836877, 16911622, 4756748, 7735599, 1393924, 12062118, 14724653, 10716704, 11965444, 2242789, 16171243, 1550594, 17185024, 16813288, 3613868, 593927092546, 163296187730481684946103471] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item14 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 22, 13⟩, verify_sound 18 ⟨1, 0, 22, 13⟩ [3595, 15941640, 1513003, 509326, 7412257, 5585261, 16041283, 4720906, 3452935, 13869521, 11538636, 12753252, 8594956, 13702246, 10521602, 12659969, 14170351, 1580367, 13079079, 9507077, 5253419, 6632558, 13673700, 15007234763144597806, 667828810825526446592725442] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item15 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 22, 9⟩, verify_sound 18 ⟨1, 1, 22, 9⟩ [3425, 328232, 1610766, 1263079, 13676645, 311723, 2505744, 1121744, 17170575, 5775564, 1359274, 2666821, 6826221, 13933009, 3579978, 11767845, 12098952, 12724715, 10783886, 8503520, 18123203, 15936968, 9671940, 4394466, 14442968585518, 244850583086523711631753634] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item16 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 23, 0⟩, verify_sound 18 ⟨1, 2, 23, 0⟩ [12352, 528646, 10510, 12945648, 3648040, 2396656, 9635885, 6465969, 4402656, 12911854, 16786890, 5545391, 11774053, 17967393, 12624241, 4594113, 7348739, 3291213, 432625, 4268519, 12059744, 3343534, 2273585, 14006821, 9941099, 5780743, 557478959348462366370598192] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item17 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 21, 10⟩, verify_sound 18 ⟨1, 2, 21, 10⟩ [8749, 165219, 273964, 7480641, 15937572, 5506571, 6472096, 147722, 14814508, 69891, 14859681, 18137314, 7737669, 13838883, 4568134, 16122090, 7648715, 12695842, 12925008, 8602055, 6586545, 7455217, 264683, 15238624, 393661851700713, 589243350410126859686746568] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item18 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 21, 6⟩, verify_sound 18 ⟨1, 3, 21, 6⟩ [2052, 207968, 298501, 268815, 1619203, 6700365, 16089346, 14817322, 3717415, 14791168, 14130245, 3586570, 2471206, 12754983, 16033958, 6848746, 12947694, 2665712, 18227524, 4622729, 12063205, 8750158, 10001680, 1543342, 397353, 436552865, 165073868215580874230839491] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item19 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 20, 11⟩, verify_sound 18 ⟨1, 3, 20, 11⟩ [6285, 376206, 2605, 396810, 5355814, 18093412, 9994508, 2599467, 5487756, 11772993, 1190309, 6373614, 11648038, 6827267, 5539040, 3196295, 7487650, 13896080, 6796753, 16791592, 10601960, 3161380, 10490309, 14001474, 1548329511502125, 164655158314688097590225346] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item20 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 20, 7⟩, verify_sound 18 ⟨1, 4, 20, 7⟩ [6217, 361713, 426255, 307395, 497932, 16789839, 6432101, 13829636, 107050, 14162469, 2462241, 13964401, 9452618, 8567172, 3480751, 166279, 6668736, 7800111, 9969701, 1158605, 7474626, 2532592, 3579244, 4268353, 18293103, 13455472976, 207990888115328373084134512] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item21 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 19, 12⟩, verify_sound 18 ⟨1, 4, 19, 12⟩ [5425, 503968, 309344, 71012, 393482, 5349807, 3540201, 17206760, 8568902, 9651554, 18156007, 13873289, 10533231, 17863074, 14094848, 66918, 7870885, 10500359, 8522987, 3518762, 13153320, 18301280, 15870406, 17111201, 86134848958796014, 637145864136248738396321129] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item22 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 19, 8⟩, verify_sound 18 ⟨1, 5, 19, 8⟩ [14604, 211119, 164323, 369057, 566306, 372871, 13779330, 437390, 10523881, 13926915, 15866024, 3485702, 18024961, 17213702, 8427844, 17936676, 14980451, 9506819, 7411244, 2377163, 18327050, 12098832, 3385793, 15794401, 7879087, 428758899109, 21051648370186534218928232] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item23 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 18, 13⟩, verify_sound 18 ⟨1, 5, 18, 13⟩ [13827, 498091, 70000, 43401, 238026, 534607, 2655374, 3514769, 8602917, 4531304, 3194151, 14726464, 8465793, 6440106, 6364176, 3342826, 3554862, 5452013, 17085575, 11998273, 7811233, 79332, 309772, 5620992, 6033807867982165264, 116564756175152361474695653] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item24 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 18, 9⟩, verify_sound 18 ⟨1, 6, 18, 9⟩ [11436, 179208, 73258, 144480, 17806, 310372, 7337, 15106209, 6561155, 9502925, 18123819, 1444327, 5313027, 12892496, 3385550, 2471398, 6824389, 10666408, 11813968, 14823435, 6864385, 7783888, 11666767, 10914052, 4687143, 13547613570088, 504214424204554585524867621] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item25 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 24, 0⟩, verify_sound 18 ⟨2, 0, 24, 0⟩ [6571, 12609, 17173741, 12098849, 2267440, 1315940, 8454321, 1161615, 14953639, 7685536, 16875848, 17969327, 13964322, 15204554, 8406220, 9441506, 5719341, 9902351, 12063207, 17873315, 3637643, 6368548, 6817199, 17018954, 9543818, 15055940, 542019546896589466048442914] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item26 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 22, 10⟩, verify_sound 18 ⟨2, 0, 22, 10⟩ [16719, 2287, 9932013, 1192111, 7912718, 8523205, 17249604, 2144401, 11633936, 13081041, 9974886, 17180768, 400653, 6628592, 5617187, 9509284, 16821541, 2464928, 2524460, 2262344, 17837441, 6425036, 7348778, 12029958, 367633268739360, 430643466198102583494053256] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item27 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 22, 6⟩, verify_sound 18 ⟨2, 1, 22, 6⟩ [9297, 365, 171054, 6623664, 7712899, 17040579, 5742027, 8725549, 13865327, 12878288, 1118725, 10494023, 13745286, 18067910, 10985937, 10949157, 6594059, 13148323, 16789826, 3189166, 8498246, 6785184, 17870115, 501169, 8783876, 319260037, 365186694913227590349439012] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item28 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 21, 11⟩, verify_sound 18 ⟨2, 1, 21, 11⟩ [5552, 3392, 214505, 16880896, 6757921, 2302510, 4760935, 6301004, 14955756, 6621323, 1160549, 13672964, 14193954, 14820737, 4530287, 9666625, 3454411, 1294794, 17170602, 15961536, 15802732, 15904848, 8623300, 2473297, 12954975371112577, 283386966758912953610975394] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item29 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 21, 7⟩, verify_sound 18 ⟨2, 2, 21, 7⟩ [8672, 3114, 4323, 50373, 17107117, 6303812, 2475438, 10886191, 12617987, 2636077, 7412168, 5814379, 5486064, 17017379, 3351087, 1416484, 12065260, 9769408, 6728844, 17043945, 10663976, 3576361, 9616742, 525602, 18055340, 11173994894, 244223176968867684384154017] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item30 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 20, 12⟩, verify_sound 18 ⟨2, 2, 20, 12⟩ [8354, 3332, 104971, 312354, 6594094, 528742, 16948545, 5603662, 1160516, 15806634, 10596866, 17999370, 7385539, 2309216, 8434766, 9909775, 12592175, 15991339, 13153764, 13832491, 8920458, 14925348, 237765, 13863272, 127439081109400969, 363904569096790268569727178] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item31 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 20, 8⟩, verify_sound 18 ⟨2, 3, 20, 8⟩ [17633, 8623, 458897, 465004, 265258, 3315854, 6688864, 175561, 1357136, 10650754, 17933515, 16070818, 2311472, 1125638, 17181229, 2342061, 7480640, 11774096, 3638699, 12627441, 8632401, 14958605, 12893192, 2403712, 7454892, 453671788711, 312374150530260445160522177] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item32 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 19, 13⟩, verify_sound 18 ⟨2, 3, 19, 13⟩ [2443, 16489, 237613, 493841, 265408, 12888208, 15892940, 9473391, 17966283, 17273185, 14099524, 14887297, 10920386, 18057225, 7671216, 17241387, 2268173, 10662081, 14191782, 3376608, 4670476, 529675, 11045072, 10752239, 9659595970694910159, 521165099462157126284652777] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item33 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 19, 9⟩, verify_sound 18 ⟨2, 4, 19, 9⟩ [2571, 11656, 114849, 140326, 332303, 145517, 8722513, 8852960, 1520844, 9447597, 10883619, 14892128, 11847137, 10729985, 8527247, 7603277, 16106729, 11701542, 176685, 13996104, 5814658, 16779593, 7513538, 6828136, 199915, 16941006199812, 201324381085043649042265608] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item34 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 20, 0⟩, verify_sound 18 ⟨2, 5, 20, 0⟩ [489, 2309, 278699, 372806, 49295, 113905, 337000, 3386372, 230725, 3487936, 14717283, 16975267, 10883495, 15803597, 17083884, 2113764, 1612261, 5677454, 9831502, 8534449, 7736489, 10569168, 11058701, 12001293, 7417381, 10695200, 8589601, 514440824069679258537078274] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item35 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 18, 10⟩, verify_sound 18 ⟨2, 5, 18, 10⟩ [5328, 10657, 377964, 39403, 329897, 340420, 459880, 7452685, 6308075, 18031663, 13807915, 4429353, 8627210, 1608164, 13941288, 12790274, 15217803, 11698576, 10946991, 5517546, 6554862, 2231304, 16886857, 15733292, 3311119, 150056561325158, 557543888507732594320844261] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item36 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 18, 6⟩, verify_sound 18 ⟨2, 6, 18, 6⟩ [11334, 7691, 328193, 565765, 571748, 572518, 432451, 472389, 9650286, 9443587, 9878564, 461355, 8390701, 10760334, 1513608, 9802977, 7416297, 2364816, 443719, 13995152, 4269216, 13878309, 12038241, 12915168, 6788172, 17276297, 118896903, 288340965538915403642145188] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item37 : {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 17, 11⟩, verify_sound 18 ⟨2, 6, 17, 11⟩ [8395, 12424, 279587, 394503, 166253, 200017, 77828, 310823, 13111409, 11583663, 16131427, 10632206, 9976165, 18202637, 373201, 6299120, 14745767, 4400589, 7455042, 15771042, 5453320, 299050, 1255682, 8817838, 4434097, 17253745074570477, 546858896082292131534741990] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 18 (shape 18 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11, item12, item13, item14, item15, item16, item17, item18, item19, item20, item21, item22, item23, item24, item25, item26, item27, item28, item29, item30, item31, item32, item33, item34, item35, item36, item37]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 18 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 18) : Realizes 18 (shape 18 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order18

namespace BHP.SmallishVerifier.Order19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 29, 7⟩, verify_sound 19 ⟨0, 0, 29, 7⟩ [19383820, 8727942, 4492677, 7781701, 2592321, 11061475, 243782, 17142213, 5843337, 1389649, 3717446, 2278635, 8454513, 437704, 3511790, 2203696, 10727456, 1192357, 528457, 17844493, 1260035, 16130401, 6858095, 6436297, 15959344, 7877928, 12597826, 8884816, 170212, 7056199789, 5267403696889966971868723601] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 28, 12⟩, verify_sound 19 ⟨0, 0, 28, 12⟩ [1609090, 7706160, 16322861, 12063982, 10008739, 2262411, 12912645, 2246224, 11537668, 19304942, 12033297, 4725059, 12720384, 5672393, 18943464, 17217615, 13828394, 9808364, 12846215, 19048486, 13679819, 7933137, 13898880, 7414054, 16778698, 18160943, 230706, 14958982, 518374137478032496, 586558407815319406618355854] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 28, 8⟩, verify_sound 19 ⟨0, 1, 28, 8⟩ [248106, 17054897, 14884200, 1615279, 9484448, 12692687, 12914242, 4408781, 1154219, 11967790, 9836100, 13899073, 13796736, 13126084, 503368, 19447078, 9810115, 14192908, 16817220, 1190240, 2365775, 2148368, 15970755, 68881, 5381123, 16262222, 11015362, 13714770, 14684272, 562145012134, 4236357421887863073173653905] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 27, 13⟩, verify_sound 19 ⟨0, 1, 27, 13⟩ [409838, 12030153, 11535586, 8555598, 19436556, 3197231, 10733729, 9607500, 13741218, 2114788, 16126280, 16056577, 17214693, 5678639, 3162662, 9441328, 18156100, 8994919, 1126955, 4729006, 4637963, 15283403, 6557218, 19083370, 1449454, 1354182, 13910496, 14099535, 13330874159665024464, 21099773554195188663934295054] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 27, 9⟩, verify_sound 19 ⟨0, 2, 27, 9⟩ [312550, 476551, 12058703, 134731, 2359686, 3459298, 1195472, 5458381, 10915185, 494913, 15943237, 14830083, 17173765, 13771081, 14685729, 6760612, 17077288, 13839522, 7455812, 14196975, 10495436, 18354511, 11868167, 12659279, 13173989, 7879721, 8793225, 14762411, 19149858, 1314638935043, 20202871768100798418190275686] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 26, 14⟩, verify_sound 19 ⟨0, 2, 26, 14⟩ [8394, 279905, 9875942, 4461968, 15040547, 15079600, 14861544, 18909487, 2700655, 19075367, 17090895, 14818409, 136686, 17839425, 1540489, 538054, 5320210, 10600684, 2242033, 16817361, 13830593, 19146276, 3287597, 2340099, 12952035, 2100394, 14921002, 13184161, 83447591242647641424, 13755707396180905901195215114] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 28, 0⟩, verify_sound 19 ⟨0, 3, 28, 0⟩ [178722, 212203, 76001, 16056739, 6623335, 18098768, 19038671, 18057408, 14895393, 8800720, 11538890, 13053058, 14914051, 6558249, 14199088, 2627616, 18949297, 6463043, 11613458, 13775150, 9869696, 11930696, 8437127, 8691200, 16814255, 4697193, 8897571, 17151301, 16159840, 19312961, 1224236, 3027353916026263065458683183] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 26, 10⟩, verify_sound 19 ⟨0, 3, 26, 10⟩ [501865, 240137, 368847, 7848098, 2523691, 13183441, 19038529, 19142016, 10551333, 15902084, 3230144, 138667, 14105866, 3383332, 527791, 19378699, 14822785, 6439497, 8493484, 8959140, 6623522, 1483203, 9715921, 3545317, 11731246, 17352942, 17904069, 7701584, 1616233, 605872326838755, 13755329716506924015738239173] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 26, 6⟩, verify_sound 19 ⟨0, 4, 26, 6⟩ [100746, 39505, 503314, 48210, 4797735, 14945517, 15176745, 6297003, 12957760, 12788046, 4497934, 1280525, 5457384, 18169356, 7816552, 13961489, 6438306, 4538402, 3282369, 7942448, 16920800, 19180714, 12690637, 15270214, 3687437, 7705125, 8421868, 11571456, 6401351, 5835785, 170436067, 14906398154302350775203371525] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 25, 11⟩, verify_sound 19 ⟨0, 4, 25, 11⟩ [491683, 372818, 437574, 82952, 14194821, 11739681, 15958314, 17016257, 9476205, 13112359, 16789039, 5736594, 19413347, 16332161, 1388803, 9848144, 2463278, 12725541, 6589682, 14914831, 8988196, 10652071, 15079940, 11093220, 8828938, 7618658, 6768672, 4303265, 15927300, 14650011320584495, 15449134785899037094215978002] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 25, 7⟩, verify_sound 19 ⟨0, 5, 25, 7⟩ [13766, 49579, 263596, 568560, 596494, 10766721, 15834670, 11551850, 5647666, 7834162, 5376272, 17367434, 9438410, 16030860, 468104, 7552334, 5357961, 4665419, 7736330, 17146052, 18134245, 6471234, 526436, 8849839, 14204262, 14722307, 1123442, 11089157, 17863754, 15735844, 14138055204, 2482467268292247513922422023] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 24, 12⟩, verify_sound 19 ⟨0, 5, 24, 12⟩ [209344, 312495, 45543, 533962, 307713, 9611851, 12948626, 15936930, 5775757, 4195591, 18092399, 7933130, 341041, 8829970, 6423655, 8458767, 11777602, 19076559, 9509389, 14821859, 12651527, 19045441, 2624945, 3451428, 18300939, 440389, 11870414, 9450034, 10533123, 405501212791968131, 9327066131335682868156678734] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item12 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 24, 8⟩, verify_sound 19 ⟨0, 6, 24, 8⟩ [262575, 466979, 302464, 172586, 296483, 303242, 17010052, 19147269, 15118821, 8752135, 5319108, 5356748, 6667501, 12621166, 12929545, 14190634, 2471049, 16321737, 7815569, 6833511, 14895457, 1556580, 11552201, 15794353, 11865168, 8467021, 4209223, 14164165, 4278310, 10027053, 155896227855, 15286358492098348206100919400] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item13 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 23, 13⟩, verify_sound 19 ⟨0, 6, 23, 13⟩ [241990, 78097, 434284, 116011, 133413, 433666, 6701321, 17339492, 3638736, 3744994, 2371104, 431154, 19438027, 12632420, 15878662, 1325483, 11731242, 9864195, 7485824, 15908875, 11618693, 19375240, 14756367, 11044045, 4399329, 14789088, 5515506, 178762, 18267374, 6036490670689072266, 6444084982669945325345579490] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item14 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 28, 9⟩, verify_sound 19 ⟨1, 0, 28, 9⟩ [12449, 3740032, 10589664, 13150578, 19301703, 4426176, 18137167, 15109330, 8406255, 14955527, 4737101, 13093033, 6565289, 4235599, 15215713, 17176801, 1345739, 2443269, 9770126, 9542824, 17966082, 15939075, 1055247, 13059656, 11836945, 10882116, 8918563, 5454315, 10924398, 8876872729796, 15136400974360706813294594082] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item15 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 27, 14⟩, verify_sound 19 ⟨1, 0, 27, 14⟩ [3460, 16913455, 13179377, 14096385, 9701603, 3147979, 13026406, 171464, 4469223, 238153, 11809873, 5343821, 1585518, 12663077, 7873074, 9478353, 9783467, 3486160, 15180101, 15909188, 2599145, 10918961, 18363744, 7716262, 14695538, 9570672, 4204609, 4795430, 370754349241100027046, 14897901101984656384972896807] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item16 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 29, 0⟩, verify_sound 19 ⟨1, 1, 29, 0⟩ [5667, 99851, 8486992, 19120271, 17271954, 14173484, 8569036, 5835168, 11844658, 17073230, 13971464, 18066849, 9611271, 4567142, 305355, 1262734, 9568461, 1188299, 5702221, 7809516, 5446927, 2468396, 9652622, 14140867, 8687178, 8469970, 11022500, 2667749, 15962182, 10525794, 568577, 11227676008703357520747635250] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item17 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 27, 10⟩, verify_sound 19 ⟨1, 1, 27, 10⟩ [2535, 241874, 18004362, 1483217, 11829382, 3541413, 8978634, 6328770, 18957549, 7510537, 3183626, 8894694, 11963969, 4270439, 10798096, 4294959, 19271941, 15909137, 8795595, 10044941, 15736065, 12881392, 104737, 10989070, 12597541, 16848228, 6722127, 12105042, 11929027, 356829372679687, 5309690759661532687512077637] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item18 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 27, 6⟩, verify_sound 19 ⟨1, 2, 27, 6⟩ [3602, 238948, 107911, 12091914, 10651782, 3219503, 17215823, 7682605, 4525456, 15997095, 591400, 19170404, 6717614, 2303121, 19372039, 10520585, 1459502, 18056335, 13713962, 12727648, 14960719, 13079976, 15124683, 5847435, 19436587, 5354985, 49316, 2563276, 8493579, 7611467, 551649608, 10075205899449059192043030917] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item19 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 26, 11⟩, verify_sound 19 ⟨1, 2, 26, 11⟩ [14565, 109074, 378242, 7782564, 2144774, 15274499, 15184072, 16036261, 8992111, 4206954, 6343209, 8735216, 9684482, 8789201, 16164945, 17174720, 3703243, 2532711, 15007906, 2360690, 17090567, 5609809, 9536910, 10723471, 4297777, 13632804, 6886787, 3579919, 1489103, 9120494226770059, 14237687664011001738256943200] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item20 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 26, 7⟩, verify_sound 19 ⟨1, 3, 26, 7⟩ [13315, 172267, 567718, 115137, 15011371, 10795215, 8952978, 4492751, 18008420, 13877833, 2663663, 6456880, 8459552, 3282946, 7943552, 4638188, 12654706, 14859624, 18919778, 12763498, 2229486, 9645104, 13674510, 13158889, 604560, 15770896, 3414407, 374017, 10649736, 17111266, 2599523466, 2837476714991937743473690817] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item21 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 25, 12⟩, verify_sound 19 ⟨1, 3, 25, 12⟩ [16974, 202033, 442375, 492814, 7443784, 2407560, 6431840, 4562467, 3555663, 13713774, 14231619, 5848488, 10885184, 2601255, 502961, 14000721, 5255309, 15905328, 13172878, 2135556, 1647949, 12127273, 6717898, 14878065, 10624195, 7808207, 19082626, 12848577, 1614343, 342313749191928840, 19229709063387195984674144456] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item22 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 25, 8⟩, verify_sound 19 ⟨1, 4, 25, 8⟩ [16554, 243759, 176320, 510060, 430571, 13675683, 7604586, 1189063, 13634696, 17827142, 19151216, 15242662, 19349639, 16262592, 5541060, 3490895, 2498918, 1649672, 2410053, 1459715, 9815144, 1220102, 17181920, 14852303, 4196786, 12592466, 13944912, 14813517, 10986732, 3212839, 426787770702, 4258117181567488110980542603] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item23 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 24, 13⟩, verify_sound 19 ⟨1, 4, 24, 13⟩ [1188, 112072, 404965, 235600, 107922, 14783905, 10034669, 13108484, 13151399, 11668003, 17836110, 7708877, 3286351, 4211247, 66855, 17058349, 9709958, 15743297, 15180204, 10623565, 5832742, 8784177, 1154123, 17122510, 408779, 13715979, 100521, 5589136, 14828583, 7044177865077924000, 5243317129241264632590573581] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item24 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 24, 9⟩, verify_sound 19 ⟨1, 5, 24, 9⟩ [3406, 371080, 264749, 603463, 10753, 241132, 506249, 8695200, 3442727, 8559009, 11668880, 12790962, 19252736, 16295140, 14141954, 571467, 8955939, 10985702, 5741636, 11582670, 12715217, 18950305, 19147046, 14846148, 8856996, 17272238, 2495712, 19173379, 6407344, 7915664, 3484695332144, 15284542741938849102394888737] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item25 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 23, 14⟩, verify_sound 19 ⟨1, 5, 23, 14⟩ [16801, 375047, 435715, 530578, 272677, 440655, 5255373, 3419655, 14722159, 13879596, 334930, 18355297, 2605065, 19218833, 8783904, 12698927, 14818693, 14224587, 4208738, 6335985, 1548804, 2299467, 15740229, 3287232, 18069899, 7521601, 11837988, 19085384, 13897890, 643659419987738669378, 11383289609043971878374740455] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item26 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 25, 0⟩, verify_sound 19 ⟨1, 6, 25, 0⟩ [3497, 598129, 248134, 365714, 472072, 81967, 397377, 16266798, 18065670, 1653920, 14782668, 14687762, 11967784, 17114656, 6664355, 6820909, 7746883, 2267175, 18364770, 3225792, 8623535, 15927584, 1517572, 9576972, 9480741, 5586226, 14827881, 8797553, 7486571, 19308620, 4752746, 18984962, 6740348652724974161984228392] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item27 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 23, 10⟩, verify_sound 19 ⟨1, 6, 23, 10⟩ [12322, 567437, 109697, 145703, 9805, 344294, 563559, 16286952, 19250243, 17829358, 10913061, 17957193, 19279023, 3447274, 12825674, 12103848, 11870605, 8501600, 83218, 7936037, 202318, 5768770, 6373868, 7415264, 14753926, 5672174, 17237254, 13931016, 5386755, 14101072, 581749529653547, 20165425861401058305009861792] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item28 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 28, 6⟩, verify_sound 19 ⟨2, 0, 28, 6⟩ [14529, 7249, 19146113, 15860300, 14745764, 5587020, 3188202, 6783300, 10552494, 19047757, 11058534, 6696355, 15992333, 206184, 7718310, 5522439, 2474290, 18423244, 10011012, 4266253, 3708386, 1409551, 17019976, 12855875, 4795504, 7635338, 13798625, 14978061, 16947790, 15174795, 243745828, 15369155822976719823611382247] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item29 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 27, 11⟩, verify_sound 19 ⟨2, 0, 27, 11⟩ [15588, 8389, 6888497, 5604878, 13807626, 15737282, 4797644, 18261263, 18293996, 6799776, 17144145, 6339918, 4627777, 3163368, 19186955, 11763789, 5358946, 5261569, 2640361, 8721986, 3277161, 3750274, 3346704, 7812496, 11680227, 7521410, 1453507, 17078346, 1649033, 18166446236480544, 19082160364175778242915175755] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item30 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 27, 7⟩, verify_sound 19 ⟨2, 1, 27, 7⟩ [7693, 5163, 400832, 15208525, 1653232, 3441062, 19252227, 9831973, 3193163, 209444, 11745549, 19410154, 19080645, 16027754, 13182466, 1322285, 10763684, 18023498, 5386752, 3222536, 6437410, 1351855, 4429199, 18949677, 15044876, 6458794, 1280010, 3711559, 6824175, 7358961, 16219717794, 22960049114434046455054827556] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item31 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 26, 12⟩, verify_sound 19 ⟨2, 1, 26, 12⟩ [18951, 2608, 343597, 15967280, 19302629, 18230322, 367762, 3553359, 5605408, 5719309, 3283344, 16155817, 8405449, 7614477, 1281230, 13184481, 8569953, 14029070, 6666341, 10033571, 8759887, 10786818, 6620305, 9506124, 14689418, 504049, 18137227, 16982341, 6361551, 657631350516781218, 9995605428060802459331044784] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item32 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 26, 8⟩, verify_sound 19 ⟨2, 2, 26, 8⟩ [10705, 9262, 111844, 362822, 2688140, 16027917, 18001478, 7943560, 17842381, 2306063, 3312172, 17864107, 10921512, 15968780, 1478663, 17082723, 16914610, 11766224, 5546340, 12621842, 1153520, 9445490, 1545226, 14856527, 3448322, 7803473, 105867, 11831726, 16326724, 1063112, 568521592133, 16095689685267315683940865296] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item33 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 25, 13⟩, verify_sound 19 ⟨2, 2, 25, 13⟩ [6695, 453, 397744, 42000, 7679555, 9765219, 5282381, 13732328, 12947457, 16074023, 1642690, 3317200, 3648804, 15737134, 7604577, 1329455, 1620301, 10897968, 6309349, 14890476, 12006693, 6559276, 8504458, 3547278, 15937042, 12812706, 4241488, 2430345, 19120290, 13169950487235004551, 9183004116217174024119397922] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item34 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 25, 9⟩, verify_sound 19 ⟨2, 3, 25, 9⟩ [2193, 18693, 589965, 70987, 472424, 394728, 8789425, 19371559, 19018249, 19279402, 6341934, 168231, 15175792, 2507975, 10749289, 508270, 13648041, 10486892, 14822887, 7448624, 4431974, 1524837, 13077577, 17106994, 6469712, 3623115, 5603533, 4528200, 7683489, 6594988, 19255531733295, 12885305466720596723710006670] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item35 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 24, 14⟩, verify_sound 19 ⟨2, 3, 24, 14⟩ [16486, 6567, 462252, 99594, 605696, 15799846, 14094640, 1128817, 8762702, 2527271, 3721356, 17057873, 7832586, 3325266, 170252, 12765417, 16848940, 2202762, 2501864, 4685931, 18237956, 5539847, 7911472, 474411, 19309899, 14131217, 10041505, 6595114, 8563908, 332511297527938880643, 10413095612164488775504020963] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item36 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 26, 0⟩, verify_sound 19 ⟨2, 4, 26, 0⟩ [8706, 7602, 361869, 339144, 239712, 492809, 8896933, 2593185, 1624068, 10953129, 15926802, 13116882, 5746050, 2697735, 7905281, 9648225, 15083680, 9835618, 300166, 4764683, 6721009, 5294182, 2431211, 7456143, 4433262, 3419652, 17344069, 2236654, 19238278, 13714606, 10629137, 10502607, 19934150515243445719332782150] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item37 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 24, 10⟩, verify_sound 19 ⟨2, 4, 24, 10⟩ [7245, 13676, 262311, 333861, 84078, 78368, 9804037, 12719655, 15837744, 10981742, 17022382, 9676814, 18127247, 2405572, 13125806, 18426147, 17084514, 4497778, 10912875, 17877003, 10568833, 5687782, 1450447, 6751491, 7817505, 2473999, 7479846, 6294960, 13181413, 1576064, 79525762309477, 21558175700642238927913494670] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item38 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 24, 6⟩, verify_sound 19 ⟨2, 5, 24, 6⟩ [6248, 16513, 51435, 164270, 141870, 234977, 398432, 13116833, 6827118, 15182988, 7669873, 4503584, 17992082, 2104589, 542091, 12861005, 601257, 14125296, 1360968, 6588559, 6436202, 3678794, 3554541, 337393, 6466050, 14686786, 6856865, 4467171, 1154193, 19344649, 7646412, 487134634, 13696312902985585917086112177] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item39 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 23, 11⟩, verify_sound 19 ⟨2, 5, 23, 11⟩ [17641, 10242, 443652, 333355, 81480, 395560, 536689, 15112234, 7447712, 5356107, 8919041, 2205933, 16823687, 4408800, 12619269, 1282386, 6362536, 4598245, 13999696, 276675, 8761827, 5701938, 11551023, 1183074, 17839692, 15779149, 4669522, 18422126, 9584076, 7545893, 2752368800476676, 700470319058851717789783244] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item40 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 23, 7⟩, verify_sound 19 ⟨2, 6, 23, 7⟩ [9346, 11303, 394659, 269836, 525859, 397521, 499242, 467121, 6391969, 3326441, 4557870, 14859618, 8467587, 268515, 14090608, 4204040, 19006737, 15085103, 6474127, 15742529, 8883533, 11083048, 12756426, 5612967, 11016576, 2102599, 17967469, 12667373, 2430992, 19249353, 19340432, 9697826897, 4420255933852330044060354062] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item41 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 22, 12⟩, verify_sound 19 ⟨2, 6, 22, 12⟩ [6512, 2086, 49326, 600300, 65936, 115233, 499269, 7205, 12784881, 16099505, 3377445, 8493199, 14164037, 1456715, 5644740, 15020337, 505060, 11797649, 13994090, 6849097, 13712676, 14683682, 17075791, 8832320, 4531211, 13015275, 17113326, 15173033, 3295439, 4474956, 596773345176959392, 5041801645206786637515760880] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item42 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 0, 27, 8⟩, verify_sound 19 ⟨3, 0, 27, 8⟩ [10246, 17674, 12709, 575535, 8755328, 535719, 5546414, 2540944, 4630691, 6337550, 3621196, 4269488, 6896808, 3752194, 35049, 8856914, 1293419, 12136489, 5280304, 6817327, 8796740, 1392035, 3164230, 7816554, 17906951, 12895335, 4360203, 5846246, 11768271, 4506092, 419064789067, 5341487822538105440430180655] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item43 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 0, 26, 13⟩, verify_sound 19 ⟨3, 0, 26, 13⟩ [8326, 6666, 11393, 9447975, 19204645, 6326510, 11776168, 15937801, 17174088, 1054883, 18365443, 7784000, 15243362, 19244417, 8470755, 373288, 1482981, 4208689, 16921027, 15111659, 15862058, 4533682, 5720587, 3587113, 7846182, 4505613, 2503986, 4425027, 10652136, 2721306137533597901, 7505486356269211619652320363] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item44 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 26, 9⟩, verify_sound 19 ⟨3, 1, 26, 9⟩ [8624, 18634, 9775, 235628, 8953187, 9569797, 2345130, 16890112, 1524049, 15942216, 12747122, 19445129, 11603369, 2305064, 5687334, 17908102, 8783012, 4404555, 13641039, 4693458, 12094701, 15053344, 9972903, 16260226, 506146, 2560114, 2275745, 9709665, 16125955, 10723520, 15741631300620, 11391160366364491561267732643] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item45 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 25, 14⟩, verify_sound 19 ⟨3, 1, 25, 14⟩ [10272, 14339, 1389, 604235, 12719202, 18264430, 1521221, 8618383, 70152, 9583843, 8431106, 11091121, 590927, 19015980, 11736521, 18024617, 3425862, 10761383, 6588653, 10887375, 6630894, 310372, 559536, 18186660, 18226768, 6524976, 19176803, 14947664, 6701153, 568754391345168395440, 21177103704074299555328826415] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item46 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 27, 0⟩, verify_sound 19 ⟨3, 2, 27, 0⟩ [13761, 7750, 5345, 557252, 535788, 7670280, 2695657, 12697024, 6627713, 16287237, 16161314, 332075, 11093230, 9967680, 8562243, 10663055, 5309710, 2574827, 13863307, 113000, 11677891, 13700146, 9470087, 4733970, 6467113, 3309808, 12924434, 15222020, 18224259, 11863526, 18294029, 10793379, 15444151787900732965086372046] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item47 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 25, 10⟩, verify_sound 19 ⟨3, 2, 25, 10⟩ [16390, 10243, 17632, 474282, 37160, 3583044, 16060993, 19413260, 18203042, 1159657, 15794609, 10556871, 4697100, 11087041, 15124640, 15048097, 9771175, 12924065, 6401169, 19139878, 14752817, 18125960, 16333190, 14987494, 18418928, 6721768, 3674127, 2359881, 11812361, 2146476, 194719334703435, 5497184643631413273187043398] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item48 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 25, 6⟩, verify_sound 19 ⟨3, 3, 25, 6⟩ [10241, 12704, 7496, 558592, 74919, 404489, 8983074, 18353202, 13146274, 19400903, 15974825, 18156011, 4507822, 19336610, 19304710, 13117729, 9898352, 10665006, 7487936, 7748611, 17989902, 14191911, 5385488, 8695247, 4232623, 11778241, 2207137, 11735442, 210244, 10995820, 6398511, 214176874, 14025959871943554170565867909] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item49 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 24, 11⟩, verify_sound 19 ⟨3, 3, 24, 11⟩ [1449, 4481, 2322, 247203, 369153, 343570, 17827878, 8505836, 14979400, 12141957, 11614535, 8632717, 16290049, 7376172, 16911718, 16102601, 12658246, 2603431, 2670918, 14686354, 11057677, 5254287, 17025186, 5487878, 3650634, 10666080, 3616293, 8389801, 4371463, 17181984, 20271083962050081, 1785905850228969011814908266] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item50 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 24, 7⟩, verify_sound 19 ⟨3, 4, 24, 7⟩ [9767, 14474, 5511, 428300, 170371, 540210, 461952, 18219172, 15866176, 11700678, 17181986, 7456082, 13739496, 19079213, 19046539, 13966411, 16783662, 15903020, 9575442, 6537538, 10537416, 430466, 12093472, 16198762, 1460496, 8406537, 9878049, 7701678, 17210403, 13831247, 4242546, 16484177414, 3724905326742109131761073384] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item51 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 23, 12⟩, verify_sound 19 ⟨3, 4, 23, 12⟩ [18670, 3111, 2600, 210955, 235051, 138757, 411853, 5670255, 3672104, 17188173, 19243521, 7408777, 15183981, 18031015, 16065928, 7341263, 16918802, 14823440, 3746319, 173603, 9646401, 339234, 6438432, 14236740, 6467939, 3475822, 8553961, 5842370, 17862669, 15080650, 402447663453487652, 17384436530935037524691915345] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item52 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 23, 8⟩, verify_sound 19 ⟨3, 5, 23, 8⟩ [6148, 12645, 11310, 463911, 603593, 429284, 202049, 143914, 18192495, 9570663, 2572419, 13116419, 8821280, 602575, 11016424, 9776264, 8601106, 3737648, 3194033, 5255378, 17151047, 19433761, 15023250, 15250752, 8953263, 3485765, 1315985, 5769229, 8791472, 6758761, 16122887, 626329625707, 11343819702330729273903907345] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item53 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 22, 13⟩, verify_sound 19 ⟨3, 5, 22, 13⟩ [2607, 1579, 5698, 240005, 537602, 338960, 51396, 441681, 12815505, 8988717, 12722720, 17054187, 18368937, 4495714, 13187490, 5676590, 1120590, 8502309, 14000515, 6818821, 15998308, 17090661, 6761649, 9831439, 6701197, 6801415, 1587491, 9767169, 7408964, 4660512, 9443329595033004201, 4393394019267722992918307918] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item54 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 22, 9⟩, verify_sound 19 ⟨3, 6, 22, 9⟩ [9412, 10542, 483, 598085, 364718, 72209, 112656, 134400, 175505, 8424809, 2397603, 15113360, 7684584, 2428207, 13938960, 7897505, 12781098, 3326321, 18427981, 7836206, 3357868, 10690066, 19245063, 18947471, 19014182, 208133, 10028384, 6466029, 1067471, 2465057, 4654477, 13334204557360, 14858314056192897732810449102] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item55 : {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 21, 14⟩, verify_sound 19 ⟨3, 6, 21, 14⟩ [9297, 3466, 17872, 343297, 431624, 173190, 174312, 46578, 42094, 13173285, 12589643, 17186240, 1575403, 6861027, 6668616, 7420208, 14230854, 8957250, 15894961, 246893, 4686120, 1053132, 1190915, 13013096, 14097994, 3644546, 7522849, 4798821, 6792551, 6368368, 166499633419770208266, 10457855748908151690607500715] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 19 (shape 19 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11, item12, item13, item14, item15, item16, item17, item18, item19, item20, item21, item22, item23, item24, item25, item26, item27, item28, item29, item30, item31, item32, item33, item34, item35, item36, item37, item38, item39, item40, item41, item42, item43, item44, item45, item46, item47, item48, item49, item50, item51, item52, item53, item54, item55]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 19 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 19) : Realizes 19 (shape 19 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order19

namespace BHP.SmallishVerifier.Order20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 32, 0⟩, verify_sound 20 ⟨0, 0, 32, 0⟩ [17828363, 4730989, 19051121, 9609422, 1229895, 10794003, 13901158, 13674667, 7750944, 264774, 16001539, 4301331, 10733664, 11539521, 16136365, 9515600, 3379595, 19014191, 6859170, 19998821, 12166194, 11836942, 7976453, 6915523, 10634670, 8428019, 16093639, 599236, 16026660, 2574671, 508108, 8864812, 596068680382745088188541708485] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 30, 10⟩, verify_sound 20 ⟨0, 0, 30, 10⟩ [16954478, 17120833, 16361704, 6620299, 15078722, 17375555, 5721327, 12847663, 1129895, 631883, 1264165, 3749318, 9817297, 17073638, 4267409, 4304905, 84423, 8552973, 17139304, 17278284, 14188996, 5452818, 9669996, 19242500, 7911762, 6565026, 2733100, 3152165, 4689450, 13223172, 469973843725417, 674803589904281612659983712747] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 29, 15⟩, verify_sound 20 ⟨0, 0, 29, 15⟩ [12686409, 6598225, 15017480, 7356481, 2433228, 8750503, 12162509, 14893156, 20482625, 18238692, 6717610, 5743147, 19938857, 5288273, 107660, 18271360, 17402117, 1379918, 6300708, 19215527, 6795715, 1585391, 9619982, 19370408, 10990660, 7653520, 478699, 6332523, 2591979, 14462326814955250687435, 481814066008599139716784433170] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 30, 6⟩, verify_sound 20 ⟨0, 1, 30, 6⟩ [115850, 18090035, 2574634, 8926668, 7442949, 7785484, 20203724, 5610510, 11667843, 1580370, 18289127, 5324298, 12749834, 559728, 10752013, 16357381, 298191, 13940932, 15998241, 3590703, 2534889, 15014259, 1324198, 16133162, 19402343, 18951724, 18987045, 4240937, 11802928, 1292812, 4795699, 8570050, 320686107955914863719556383086] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 29, 11⟩, verify_sound 20 ⟨0, 1, 29, 11⟩ [492976, 14994915, 10951244, 5647443, 5709288, 19182672, 4468238, 8469644, 17120549, 1422599, 9482786, 16790849, 399719, 16882279, 13735462, 7742661, 15283371, 6636900, 19941517, 8959203, 6301039, 9014416, 4818473, 15075521, 11083780, 17828015, 7670818, 174371, 18419059, 14764072, 21744441383009680, 376575937406108072246353727015] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 29, 7⟩, verify_sound 20 ⟨0, 2, 29, 7⟩ [231981, 347138, 8521090, 18925037, 8752549, 17246319, 3543559, 4693283, 6931010, 13061611, 6571309, 11843698, 10989857, 2275556, 19025255, 13913131, 5457033, 399821, 6823947, 6395465, 5252175, 11090048, 11616273, 248910, 1491247, 8487105, 8993994, 5810315, 3680481, 19272945, 13159850, 15314032129, 380184743174174712365583500458] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 28, 12⟩, verify_sound 20 ⟨0, 2, 28, 12⟩ [497042, 498729, 17072705, 3283411, 15945256, 14726628, 2299437, 1684931, 8537328, 9830850, 10919535, 3386912, 11947016, 7808420, 5574658, 8627756, 8471754, 7351338, 10786034, 9580619, 16942470, 17372526, 11643279, 17270931, 444784, 13745190, 11116657, 3750149, 11968548, 2693232, 93625830572765706, 324789145774874394647510565010] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 28, 8⟩, verify_sound 20 ⟨0, 3, 28, 8⟩ [337280, 7502, 526770, 14981381, 7392451, 16040359, 20455433, 7744585, 3187024, 19370508, 7605259, 18157157, 2668679, 11700723, 16004298, 14758503, 1378886, 15839398, 14098987, 4588899, 1189454, 7507537, 6308299, 4469216, 18892392, 11667664, 9816205, 19038826, 1226338, 3610769, 18267649, 448058082698, 483465279986638843118070600302] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 27, 13⟩, verify_sound 20 ⟨0, 3, 27, 13⟩ [428387, 134151, 394739, 5575186, 4392009, 14861513, 16285859, 14750090, 4621640, 5449954, 17075461, 19083489, 18136074, 9685249, 13906219, 19351139, 7815539, 17864171, 2374803, 5483980, 3344906, 11945381, 9780626, 14732488, 16174599, 17891698, 19016960, 13647975, 11089203, 6829504, 18754233580575621249, 136348973169557539745278892385] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 27, 9⟩, verify_sound 20 ⟨0, 4, 27, 9⟩ [79313, 211023, 330001, 206240, 17112649, 11701517, 13815107, 11569457, 7359532, 6817034, 5836169, 4759051, 19320036, 12654020, 10491090, 16043378, 14156266, 8854948, 17828451, 20054600, 9770240, 15207435, 5642863, 2625639, 7713249, 12030146, 1651313, 3187951, 12856622, 1510605, 16007569, 20346910576974, 130141565069853430422409814219] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 26, 14⟩, verify_sound 20 ⟨0, 4, 26, 14⟩ [632907, 295170, 503013, 83302, 6637827, 19406242, 9863538, 5882312, 18330048, 11678913, 12864580, 18228682, 15975634, 9975398, 13737585, 1186896, 14821425, 8924260, 12957904, 12700682, 5246545, 9483715, 4200617, 5613040, 5356690, 2575407, 9780497, 5637358, 8630849, 7681600, 166037805516698192275, 365905621578876015660832765427] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 28, 0⟩, verify_sound 20 ⟨0, 5, 28, 0⟩ [625888, 307203, 200179, 73862, 434798, 7935080, 20055467, 7783017, 18319501, 15208001, 20096321, 19085488, 4196395, 12860740, 6307884, 13961577, 296171, 11110636, 14751084, 18456033, 11012512, 17011144, 4764144, 16333353, 13175088, 6601064, 13845679, 11061603, 7510385, 5506157, 469266, 19021002, 5260396, 379335991097654288600164186212] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item12 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 26, 10⟩, verify_sound 20 ⟨0, 5, 26, 10⟩ [571395, 79050, 51340, 592227, 341617, 1414574, 19181839, 17868299, 19345480, 18102886, 17892487, 566475, 10490383, 14010545, 10625198, 7421960, 10599826, 5868674, 5488678, 10754535, 10068003, 5736652, 6761952, 14221615, 15871201, 14161000, 1678637, 13144528, 19936368, 2730144, 14985607, 425771388773747, 15291110078296947039638491559] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item13 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 25, 15⟩, verify_sound 20 ⟨0, 5, 25, 15⟩ [36101, 149831, 373968, 411202, 82350, 18992648, 469608, 4503744, 6434031, 13702688, 13747347, 2409523, 13174085, 7450953, 11601039, 13047303, 16037106, 15060135, 2662831, 1585451, 18889838, 7606368, 10989608, 19939654, 19414566, 74123, 20494476, 5609778, 3442090, 3315979, 5221855621315127449674, 521544435670355689563159348594] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item14 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 26, 6⟩, verify_sound 20 ⟨0, 6, 26, 6⟩ [345198, 434350, 429316, 413153, 408581, 478281, 20229392, 19045379, 9994756, 1650183, 10618928, 18068038, 11088934, 7423428, 16010797, 10888719, 5459087, 5353066, 4784385, 13144166, 12005380, 2640166, 13844595, 7638058, 14718304, 11610413, 8621442, 20167173, 5815533, 15807497, 8716370, 6794632, 589764961, 557277386359184385228652391976] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item15 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 25, 11⟩, verify_sound 20 ⟨0, 6, 25, 11⟩ [81228, 538726, 108684, 111689, 404774, 459268, 19170726, 17177730, 5609615, 3394993, 1683944, 4828256, 20101489, 10537358, 4459107, 8585509, 9903684, 5481969, 6336819, 1132817, 13936648, 17112107, 20196416, 19435941, 8503466, 567727, 18304519, 13861234, 6367823, 1591301, 1556910, 19571559810369990, 528756483319351826873160242560] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item16 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 25, 7⟩, verify_sound 20 ⟨0, 7, 25, 7⟩ [536931, 571625, 333920, 469541, 433296, 601324, 208320, 14195968, 19442855, 19969603, 15836679, 9516160, 19183874, 20102353, 13938278, 230767, 14821473, 5293449, 19399041, 1261647, 174507, 2498694, 8597840, 8423762, 17286419, 2575652, 5781714, 9780353, 10753459, 13087854, 17932644, 19385408, 3628702789, 59849724582682067876882549994] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item17 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 24, 12⟩, verify_sound 20 ⟨0, 7, 24, 12⟩ [376943, 106930, 562273, 18479, 19913, 441733, 312330, 6820904, 2699470, 14785930, 3550349, 9620610, 7382129, 20032783, 1428902, 17221098, 7510634, 19960329, 9638125, 13109262, 17241095, 5521999, 4702252, 11547985, 20486466, 2499720, 19082670, 6300194, 14925099, 19445898, 2335307, 144546857594455363, 499508926828174421306048301201] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item18 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 30, 7⟩, verify_sound 20 ⟨1, 0, 30, 7⟩ [2336, 16128424, 3184077, 5355840, 9603308, 4762222, 4527627, 8859698, 16024909, 16356769, 3639882, 17057385, 8632833, 7392657, 12847536, 3358025, 11616480, 18981061, 543155, 20451911, 11735346, 11637159, 273580, 2659562, 12918914, 199121, 15967794, 15879281, 14693675, 1426638, 4233804, 17281035878, 159169938743965786757882294375] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item19 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 29, 12⟩, verify_sound 20 ⟨1, 0, 29, 12⟩ [19949, 19017957, 6300171, 6457736, 12685522, 3356745, 19412078, 302692, 1673424, 9841925, 1556818, 4527144, 15106283, 18953568, 3749137, 15748451, 18431277, 4698670, 1617037, 10763810, 7473519, 20387337, 7458125, 14723304, 12599393, 3480037, 10799345, 1121737, 6919721, 13121546, 6017781833773265, 482068888633782149902854339918] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item20 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 29, 8⟩, verify_sound 20 ⟨1, 1, 29, 8⟩ [9420, 345512, 1493478, 11581619, 9996815, 4396299, 12594247, 4278320, 9781362, 5473548, 16161324, 17007022, 15053932, 14264423, 6399147, 15794439, 18202639, 9585902, 9014448, 18879822, 6885486, 3521664, 558694, 478602, 8587441, 8474162, 9480269, 9816450, 10064272, 20415623, 17374541, 348370601135, 404210403313944035562084250802] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item21 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 28, 13⟩, verify_sound 20 ⟨1, 1, 28, 13⟩ [15763, 628907, 3548368, 10001422, 16271908, 2143527, 17414247, 15208682, 10926671, 5483720, 10683538, 5351018, 3748164, 18258024, 630831, 15798885, 1427530, 16848332, 13140296, 16813483, 6786673, 7930159, 9484546, 1212785, 77293, 17222888, 6430732, 14923019, 9580594, 2659917, 10574456810671279658, 237813249178821046709147712786] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item22 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 28, 9⟩, verify_sound 20 ⟨1, 2, 28, 9⟩ [13327, 629006, 133128, 1290574, 9947270, 5617773, 11582705, 15862987, 5456354, 19123206, 9012778, 13116529, 10785186, 5294089, 8628417, 4589939, 17973359, 243012, 17837454, 12763497, 18128333, 8920434, 17222946, 8816015, 4557838, 5754179, 14863890, 6868046, 2306152, 19275953, 1395113, 1210193192976, 254213565993352153659109491023] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item23 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 27, 14⟩, verify_sound 20 ⟨1, 2, 27, 14⟩ [9379, 308270, 230579, 3745000, 20449760, 8766753, 12591250, 7423437, 17976813, 9649491, 4691014, 9835972, 2531488, 13746514, 13148614, 3785966, 12126349, 2572499, 12072256, 5613041, 11749390, 11577580, 20392008, 8983884, 3653639, 10754083, 1190097, 12730415, 19434855, 9440656, 596277069365929028743, 207326568604591127735461612749] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item24 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 29, 0⟩, verify_sound 20 ⟨1, 3, 29, 0⟩ [7232, 592303, 81512, 36274, 2502224, 13937171, 4603395, 2465350, 6335084, 15205681, 503395, 9683365, 5751848, 10555410, 12925001, 18187648, 18102629, 1223219, 6300171, 6407251, 10686947, 19435944, 14001633, 13107363, 14913093, 7750861, 8753386, 4522433, 16948484, 5873126, 12848430, 4831433, 15106354, 278620399482430845826254743985] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item25 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 27, 10⟩, verify_sound 20 ⟨1, 3, 27, 10⟩ [14533, 395696, 492037, 51658, 18425958, 7916908, 11799601, 10897536, 281890, 2474118, 9580736, 19117186, 16069650, 5521890, 17907758, 4470243, 19055878, 20096589, 14957612, 2345998, 566764, 15303885, 5618826, 12000417, 6626803, 3680812, 11672617, 2723880, 9645059, 7458120, 17085550, 601617853860205, 9095438871678483367882458533] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item26 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 26, 15⟩, verify_sound 20 ⟨1, 3, 26, 15⟩ [16801, 248994, 426114, 268293, 19349892, 7602629, 18219301, 15736257, 7780655, 3422602, 20033889, 4825641, 11110959, 18426278, 7452882, 18294925, 16779303, 19377699, 1610089, 1384965, 15803811, 6368844, 11797893, 12173632, 4673063, 4471971, 3679435, 19189229, 16855526, 10569894, 10110189925790844758252, 22920177028689203230448981329] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item27 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 27, 6⟩, verify_sound 20 ⟨1, 4, 27, 6⟩ [14704, 132401, 69747, 266733, 74128, 5449809, 1385584, 8920171, 282157, 5290322, 7687586, 10033677, 10064332, 4796970, 12658131, 12758063, 6752623, 17078277, 9685440, 12926180, 5752867, 5506253, 1612135, 14948967, 17277034, 2114789, 11537612, 1132563, 10501413, 3575820, 15245549, 19311760, 119918065, 696044369103918042199470838059] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item28 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 26, 11⟩, verify_sound 20 ⟨1, 4, 26, 11⟩ [15601, 198955, 109060, 442547, 37221, 19147174, 16986451, 2148753, 17090734, 11964672, 17370465, 10652960, 1395180, 11927665, 14142930, 15813648, 5519494, 13803105, 3553830, 19108177, 3606896, 1328551, 205026, 13896928, 3648973, 9896484, 5555820, 1550630, 5326991, 10560102, 16855335, 10661022960852417, 372702631329955567559895450739] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item29 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 26, 7⟩, verify_sound 20 ⟨1, 5, 26, 7⟩ [14514, 472551, 147681, 147008, 249356, 557421, 11616556, 18909516, 180813, 2557188, 4595715, 5672555, 10765422, 11044272, 16136802, 19170819, 10997027, 20260288, 8755696, 2298409, 11570450, 5636329, 6686179, 5348490, 12653619, 13845960, 9642061, 15058532, 20119885, 6883562, 5746182, 19112113, 9809675744, 574407252612700846902387222566] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item30 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 25, 12⟩, verify_sound 20 ⟨1, 5, 25, 12⟩ [6147, 241057, 408819, 445796, 233937, 378949, 16849386, 1159691, 1524298, 3420462, 15905985, 4734562, 19307686, 16098737, 6587659, 4205644, 13898031, 13707502, 3492871, 6768740, 17898880, 7612432, 5880202, 182306, 17958283, 13735370, 18424321, 3460239, 19186944, 8568947, 10797265, 326807857846767141, 98114384852447159004141489518] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item31 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 25, 8⟩, verify_sound 20 ⟨1, 6, 25, 8⟩ [3503, 504360, 461165, 147790, 132582, 501250, 239779, 566861, 20094986, 6891648, 18256171, 12618054, 18290850, 84003, 7736594, 14929163, 11935827, 16264339, 5807536, 1286352, 1262920, 15316044, 7354405, 7883300, 3511312, 3768818, 10895817, 4691346, 11734304, 13908074, 9481797, 10077671, 73437066534, 90834547131314558007999020391] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item32 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 24, 13⟩, verify_sound 20 ⟨1, 6, 24, 13⟩ [8195, 509074, 117773, 560421, 18768, 444874, 279631, 6783266, 6424051, 7669900, 6598190, 20325604, 3188740, 14947436, 12796939, 17413603, 1655209, 19040305, 1425893, 2346156, 11110756, 3359122, 19969227, 13894853, 7768651, 408814, 10755589, 5703687, 1295662, 17247492, 8595760, 3870337490709193098, 636633980021705588398164886913] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item33 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 24, 9⟩, verify_sound 20 ⟨1, 7, 24, 9⟩ [357, 558373, 461843, 527915, 65840, 639553, 524613, 363918, 19090821, 14823745, 8586641, 12127533, 4303296, 9766951, 8470092, 15774726, 3579334, 19108328, 20236295, 6692106, 2269227, 4834505, 7419407, 572776, 14758381, 20189517, 5720205, 5451375, 2298409, 9805324, 11113583, 14203400, 1210462013584, 475960678293835387744375964811] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item34 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 23, 14⟩, verify_sound 20 ⟨1, 7, 23, 14⟩ [3443, 471345, 112880, 206274, 311683, 622950, 604587, 344323, 12817960, 4204777, 15990954, 17866882, 1479024, 14947809, 5454349, 19007082, 6721008, 1646188, 10920561, 15056307, 6437970, 9941170, 16942370, 8991079, 18888239, 1114502, 11807106, 9443883, 2724967, 15962438, 16911904, 79897395151129117130, 215571466974382252153569060907] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item35 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 29, 9⟩, verify_sound 20 ⟨2, 0, 29, 9⟩ [19977, 7183, 13059338, 14262498, 11674802, 16096870, 8534627, 9897510, 9480267, 11015279, 13962696, 1196403, 11927813, 11047497, 18133195, 12698864, 12761106, 199281, 6816068, 5278855, 13153314, 14135424, 13782505, 2572773, 8749135, 3351117, 15053994, 19116650, 15777874, 7782657, 5246534, 3610509351367, 319562055373941550931364654124] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item36 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 28, 14⟩, verify_sound 20 ⟨2, 0, 28, 14⟩ [1549, 15981, 13697385, 19117322, 8978980, 12129491, 10062214, 19445921, 12823664, 3718675, 3413484, 7652771, 12944933, 17111109, 6668527, 15304082, 1132964, 10985856, 9900133, 5572875, 9536018, 10633297, 7346728, 1513898, 7916878, 8601888, 15743051, 4799527, 6434243, 20069676, 15502064161005873540, 260101679639981498358009643265] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item37 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 30, 0⟩, verify_sound 20 ⟨2, 1, 30, 0⟩ [3379, 2314, 44179, 6826097, 1253487, 13649969, 6790579, 4433954, 19439619, 8535664, 6362603, 16157866, 6433198, 11547143, 1575369, 9441810, 2732139, 5475373, 11091238, 10503401, 8569133, 2669842, 13149255, 12059240, 12859397, 504391, 15242279, 5623250, 4795692, 13833680, 4622721, 12782734, 15027755, 678746083154191405254374239626] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item38 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 28, 10⟩, verify_sound 20 ⟨2, 1, 28, 10⟩ [6291, 15913, 298348, 20366796, 18188741, 10559055, 6702400, 12621159, 3351879, 12072079, 18878913, 530601, 4604488, 7384337, 17936544, 2655336, 14887187, 12851682, 20005187, 4437362, 9906800, 15769843, 4719825, 17249455, 12591538, 13846818, 13734976, 7343621, 15273447, 2692420, 1671529, 505338471462376, 725915241067237062727535171185] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item39 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 27, 15⟩, verify_sound 20 ⟨2, 1, 27, 15⟩ [2578, 8736, 339973, 19433729, 12098034, 11050569, 19993102, 5609928, 116130, 2327052, 20364428, 1679694, 14093350, 11576558, 8899917, 14850569, 11018819, 18237577, 17963023, 3546379, 12035283, 11978914, 13770864, 10505444, 1592431, 13081921, 3454119, 9620608, 11831500, 13059109, 537481164388942856429, 713487520240042973466354655434] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item40 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 28, 6⟩, verify_sound 20 ⟨2, 2, 28, 6⟩ [17774, 4592, 638310, 602123, 18320800, 11811059, 4401197, 13831758, 475535, 9016835, 13910309, 5721522, 12065923, 1223138, 1313299, 10726547, 12849602, 7652453, 277936, 7450753, 1646924, 11028544, 14877289, 2303559, 2672973, 2737481, 7619788, 4199825, 7898413, 6784357, 15894665, 18877478, 417664299, 93369166405548526794945579146] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item41 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 27, 11⟩, verify_sound 20 ⟨2, 2, 27, 11⟩ [9388, 4398, 181287, 628064, 20000811, 12820686, 18885125, 14156265, 17141064, 17833481, 2640999, 18921635, 2605521, 298125, 5740928, 16062568, 17965676, 19011629, 1199555, 3557440, 1351274, 8460913, 1557864, 13844875, 2476301, 16329011, 14196302, 6465664, 10894466, 11673007, 15021224, 16021312712589346, 568457553641825200764744773888] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item42 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 27, 7⟩, verify_sound 20 ⟨2, 3, 27, 7⟩ [5738, 10321, 571655, 492968, 272674, 3188974, 6661360, 17380810, 12066833, 11572288, 241226, 17272226, 13863942, 4593735, 5492013, 6918665, 9842144, 5781088, 11714093, 17968385, 2509007, 15314022, 16132242, 4311086, 19349895, 9896323, 13765184, 3427877, 17415491, 4239528, 15866409, 5703718, 13523798289, 695926762249344329200647375459] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item43 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 26, 12⟩, verify_sound 20 ⟨2, 3, 26, 12⟩ [11852, 17612, 572805, 475491, 431602, 19940651, 19049667, 20462729, 1484167, 5524518, 6423824, 2308329, 5326439, 2461930, 2575791, 1362252, 7454850, 20425763, 20319370, 472332, 16065728, 7353672, 18948241, 8766798, 2145536, 19115430, 2504883, 17371585, 4623680, 9553328, 165200, 108735418068410575, 518092587330809232989520668135] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item44 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 26, 8⟩, verify_sound 20 ⟨2, 4, 26, 8⟩ [7786, 13829, 131331, 380109, 144974, 39052, 10504493, 5753355, 13184489, 2236737, 1280305, 9620523, 7780553, 13116529, 19219906, 16291040, 6405452, 2654380, 19998894, 396706, 15969683, 8914379, 18984065, 17114115, 16174369, 3617029, 8985743, 214285, 20070848, 14912552, 16992418, 11741329, 671332108784, 243929253052059450662845947279] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item45 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 25, 13⟩, verify_sound 20 ⟨2, 4, 25, 13⟩ [13521, 13554, 208362, 445678, 464944, 602415, 2102314, 14795370, 15272193, 379150, 19445891, 17871176, 17207488, 9016640, 3715304, 9576834, 18160751, 4574704, 12002504, 8566096, 11975884, 7522512, 143523, 10624306, 5319919, 10077409, 9865251, 13749632, 4754017, 2589294, 9815216, 4690684849248381999, 684971574037760292180018596064] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item46 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 25, 9⟩, verify_sound 20 ⟨2, 5, 25, 9⟩ [9804, 9325, 18608, 469575, 379020, 557160, 35331, 8824932, 9645135, 18455011, 8569999, 18992454, 3606732, 5747905, 16136491, 17401266, 7715409, 12594346, 1318193, 9601442, 17105163, 5873859, 7389619, 2669152, 4209067, 10631688, 16979172, 8980652, 6859822, 4267393, 20421641, 9782753, 2856597143052, 536515653502929844789181489605] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item47 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 24, 14⟩, verify_sound 20 ⟨2, 5, 24, 14⟩ [16779, 2475, 596076, 626153, 17699, 11848, 240944, 11811329, 16010790, 1452549, 6591597, 1323314, 9447458, 11054564, 19939917, 1540177, 13962368, 20067498, 14859844, 16367690, 10794536, 7352498, 592078, 7607906, 7799921, 16921135, 7449793, 18297060, 2267272, 10958086, 14761203, 264420177596555611181, 568956765036501404836475355395] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item48 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 26, 0⟩, verify_sound 20 ⟨2, 6, 26, 0⟩ [16588, 16868, 262349, 84083, 497159, 591168, 206259, 500179, 9545935, 9514577, 1330339, 18459950, 9440787, 470193, 12602697, 5685714, 11799009, 4474339, 7804291, 2667856, 19301770, 8796298, 9487506, 2228589, 5484070, 1584519, 70991, 4399341, 13735982, 2149511, 8985605, 9980292, 6667650, 3710286, 557480901726866536255956893254] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item49 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 24, 10⟩, verify_sound 20 ⟨2, 6, 24, 10⟩ [11656, 2191, 544229, 102440, 402981, 476742, 150770, 536681, 13904016, 14850380, 15959115, 10657074, 14133286, 399631, 20335043, 572451, 13877444, 5259841, 11543725, 18458018, 18038059, 1610030, 5522659, 20187470, 14764144, 601602, 2725223, 4603464, 4208903, 20363622, 10782129, 3474027, 246740706264586, 172135714484407699465427267822] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item50 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 23, 15⟩, verify_sound 20 ⟨2, 6, 23, 15⟩ [1166, 1264, 577039, 464171, 440395, 265360, 462057, 598474, 16095362, 8892769, 3737829, 5866572, 13894032, 12064164, 9511087, 465289, 4490447, 7942762, 6457779, 17990214, 17253699, 6565456, 18917869, 16351378, 8792199, 378147, 1474885, 15833095, 19179953, 13144675, 20389410, 22845573209511116867912, 577086913587119277586905604236] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item51 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 24, 6⟩, verify_sound 20 ⟨2, 7, 24, 6⟩ [16645, 15594, 569379, 375090, 430099, 366885, 398347, 576744, 596360, 19447053, 13673062, 1428965, 4298283, 4502993, 14163106, 2621678, 15270209, 20465700, 7645265, 8536512, 19052682, 11011565, 503217, 6857807, 3653838, 4597090, 20258892, 5866698, 3778060, 13092928, 15011052, 1289321, 429318, 607324388, 11726813515159380491174686211] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item52 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 23, 11⟩, verify_sound 20 ⟨2, 7, 23, 11⟩ [17773, 13767, 70220, 178723, 265794, 436776, 52643, 566276, 344293, 9678349, 18921839, 17051753, 1220804, 15020072, 10556833, 11801093, 7848019, 17864711, 6760048, 10027627, 5553491, 3670342, 7750721, 15827110, 12945875, 18432448, 11536806, 12882543, 7474792, 19073517, 509132, 10628680, 10184929087921258, 558738327324611197218386419026] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item53 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 0, 29, 6⟩, verify_sound 20 ⟨3, 0, 29, 6⟩ [9647, 8368, 11814, 5705971, 9669025, 9850352, 10076166, 1155626, 5482609, 7943424, 2240880, 7782510, 5459212, 3582439, 10626504, 15802947, 297330, 11549901, 20492801, 8756614, 13058179, 477386, 18318738, 5327339, 1120392, 18911593, 13804878, 19005541, 17107495, 3782694, 4691283, 2573324, 637977643, 45806932620096422628129389831] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item54 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 0, 28, 11⟩, verify_sound 20 ⟨3, 0, 28, 11⟩ [1250, 17898, 13451, 16169510, 15310370, 20038796, 20217924, 9485676, 12596419, 6559026, 11549250, 4661866, 12914022, 9638475, 11772403, 7774319, 19054919, 8460626, 1624067, 4309071, 20120704, 15045872, 17220875, 10951817, 20459597, 9901165, 13189317, 8913388, 16319909, 1582643, 5286144, 2603893831807525, 639088189852640919477322090799] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item55 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 28, 7⟩, verify_sound 20 ⟨3, 1, 28, 7⟩ [6706, 19690, 10255, 109574, 6654189, 14256613, 17928619, 15827110, 14721033, 18226761, 10695107, 18920524, 18070885, 14094383, 8914214, 10074701, 11813907, 7875977, 8458732, 12596741, 9766436, 11834593, 6327586, 8721523, 10920432, 18295946, 4792768, 14763621, 3540592, 595024, 20136527, 14917776, 3827642503, 42098861020637038370553761029] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item56 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 27, 12⟩, verify_sound 20 ⟨3, 1, 27, 12⟩ [10803, 145, 14952, 174540, 9981063, 13113673, 6897705, 19152386, 5283170, 19937633, 2438735, 18063500, 16909389, 16169030, 4312354, 19016913, 9447950, 1322374, 12589231, 20357639, 14009511, 494885, 13938148, 13815171, 4505134, 7933474, 3196170, 18919658, 20134475, 7351811, 14852099, 115300813391331909, 397929403062031760746309853380] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item57 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 27, 8⟩, verify_sound 20 ⟨3, 2, 27, 8⟩ [8370, 450, 3590, 471627, 526539, 15929651, 13706635, 9977059, 1652332, 13680657, 17408210, 4474189, 4688096, 2141809, 3707336, 5867887, 18121063, 3289294, 16155016, 12700881, 5539085, 1386055, 10595463, 3193440, 5440642, 17175876, 3327023, 14988528, 10491123, 16318730, 8632898, 18329938, 387833083397, 644175448922803224275118698570] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item58 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 26, 13⟩, verify_sound 20 ⟨3, 2, 26, 13⟩ [8754, 4705, 5235, 17544, 40329, 19088463, 18454794, 8763693, 8918434, 17145122, 15771779, 14746093, 7473357, 3737129, 213575, 17105071, 4663730, 3380588, 116211, 2135243, 4406560, 11548929, 18071941, 4637292, 19250313, 8783363, 2275532, 10893893, 10792546, 20389354, 429520, 22201992328913128649, 172202039988328322574060885296] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item59 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 26, 9⟩, verify_sound 20 ⟨3, 3, 26, 9⟩ [17733, 7497, 6707, 77094, 84335, 278637, 19371014, 1258956, 7750760, 14846385, 12896783, 19017317, 12687504, 7978274, 11575686, 529842, 5359944, 17907912, 6456746, 14690785, 14944867, 15862215, 9870926, 7479653, 282031, 11538755, 16812426, 11997489, 1655827, 314508, 1294794, 15828113, 18258288712809, 420211102446668040854867938306] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item60 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 25, 14⟩, verify_sound 20 ⟨3, 3, 25, 14⟩ [1257, 2289, 9604, 35277, 71270, 10755, 10985028, 12039494, 16975303, 8766627, 19237265, 10033165, 20187152, 1327282, 14856393, 16255112, 20256228, 17082820, 20433314, 7620032, 11090275, 8991200, 8819238, 12823072, 19961100, 7455787, 3288462, 15306214, 18254895, 10073611, 9456997, 264023574764186799309, 606033573849489829795803373890] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item61 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 27, 0⟩, verify_sound 20 ⟨3, 4, 27, 0⟩ [8266, 17542, 9637, 436626, 335346, 535083, 247365, 20120687, 2330737, 20221184, 13206670, 14784773, 19103814, 460944, 17178978, 4527725, 17369703, 404970, 18920992, 103823, 19184035, 15219883, 18095571, 8993313, 4500896, 20290602, 9837986, 8532080, 16822473, 5815330, 11685382, 10595369, 8853935, 5252582, 289112285344660453571577684579] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item62 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 25, 10⟩, verify_sound 20 ⟨3, 4, 25, 10⟩ [12833, 7440, 16467, 314530, 464073, 393445, 142857, 7446606, 3486953, 8734066, 16295090, 8570478, 2304391, 6305035, 15123474, 16033867, 11013735, 15241836, 8423812, 18103430, 7488081, 16060525, 19090850, 11994700, 11573696, 4275425, 8788064, 6816941, 3197957, 13079907, 17212431, 3746415, 578500330554688, 79398676773917673393692686449] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item63 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 24, 15⟩, verify_sound 20 ⟨3, 4, 24, 15⟩ [18793, 142, 6315, 307409, 380335, 531592, 66054, 10682530, 12847603, 18951437, 3777697, 10753473, 11642080, 9914512, 1311275, 7945347, 15205611, 16075299, 4233708, 5743217, 3414157, 3615250, 5639181, 16026001, 13676912, 7832170, 13179303, 12916336, 14098658, 2149841, 18157857, 16771712635409249144322, 440807276252521616262110454317] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item64 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 25, 6⟩, verify_sound 20 ⟨3, 5, 25, 6⟩ [14658, 18816, 12450, 269615, 495884, 508938, 140390, 427154, 11708546, 12689569, 6929921, 1515042, 4671665, 7975279, 6883821, 19973216, 20356462, 12791204, 278725, 14885489, 20028937, 8964202, 9771021, 12892272, 16334979, 14194768, 17139173, 11125196, 138409, 8463410, 18194474, 19104105, 13741669, 67581255, 484077073497441692229615196465] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item65 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 24, 11⟩, verify_sound 20 ⟨3, 5, 24, 11⟩ [4109, 17895, 3430, 505168, 17730, 206995, 328997, 77217, 6827278, 7775602, 5249324, 14158085, 17939813, 4555056, 12822830, 4654307, 17238240, 9672260, 1654155, 3488168, 20220289, 1544744, 8632883, 4440652, 15313152, 1247845, 3196307, 3539533, 4399682, 6734927, 5458030, 8932367, 11698979057806898, 377818639858512441845795237330] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item66 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 24, 7⟩, verify_sound 20 ⟨3, 6, 24, 7⟩ [1641, 14918, 195, 116142, 65994, 73740, 41446, 444458, 306412, 9939152, 5556743, 5775712, 8822054, 9537058, 13779984, 138707, 7833779, 14728745, 3550789, 7907843, 15878253, 5655918, 2306603, 8491532, 11124069, 13079826, 10723780, 6456708, 1278253, 12060801, 13716619, 19382722, 20498755, 9167287306, 137433371895170493527708841163] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item67 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 23, 12⟩, verify_sound 20 ⟨3, 6, 23, 12⟩ [12464, 4302, 2666, 640068, 142531, 567424, 378127, 603179, 432741, 3316877, 3408266, 16166276, 302541, 9642049, 6890608, 12882946, 17015242, 19048488, 7775584, 17213675, 6375471, 493870, 20357257, 12172835, 5524486, 7453026, 19274048, 13093415, 17875013, 10009168, 7385555, 15828432, 302343747648687728, 767639491093599228286311253185] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item68 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 23, 8⟩, verify_sound 20 ⟨3, 7, 23, 8⟩ [4130, 6578, 11500, 11347, 558474, 78888, 305633, 607434, 380238, 492104, 19058178, 14168613, 18323751, 11675757, 3670571, 17026190, 6301872, 15308972, 4311341, 8758764, 4590600, 8555974, 5283307, 9608627, 19011937, 7455818, 1674512, 13187074, 9976977, 2294895, 10755664, 9830574, 16369101, 446820326856, 338472687511391886813529479571] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item69 : {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 22, 13⟩, verify_sound 20 ⟨3, 7, 22, 13⟩ [4512, 8547, 13360, 276544, 295493, 435653, 45159, 526372, 145522, 202093, 17960257, 1684550, 7713354, 19147362, 172235, 11844944, 206417, 18462757, 6888878, 18234955, 17408419, 13113668, 11604591, 7903635, 10888288, 1542536, 244947, 18158665, 18334285, 15017095, 7864808, 15240364, 16538681401009052848, 126438648967452170299388213825] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 20 (shape 20 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11, item12, item13, item14, item15, item16, item17, item18, item19, item20, item21, item22, item23, item24, item25, item26, item27, item28, item29, item30, item31, item32, item33, item34, item35, item36, item37, item38, item39, item40, item41, item42, item43, item44, item45, item46, item47, item48, item49, item50, item51, item52, item53, item54, item55, item56, item57, item58, item59, item60, item61, item62, item63, item64, item65, item66, item67, item68, item69]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 20 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 20) : Realizes 20 (shape 20 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order20

namespace BHP.SmallishVerifier.Order22

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 38, 8⟩, verify_sound 22 ⟨0, 0, 38, 8⟩ [13913603, 1343618, 1264875, 19315874, 19936459, 267691, 18492946, 14918868, 10945651, 10633413, 5619233, 13943029, 5886030, 21413959, 22202511, 12662308, 19344693, 5245481, 13209647, 3162568, 13683015, 4563540, 21517512, 6378831, 398453, 2433707, 18100419, 10926214, 21142634, 7930316, 9511412, 22072785, 567700, 12623346, 17043756, 3284523, 9766415, 20221397, 7049987695, 383089423886137030991763947041138] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 37, 13⟩, verify_sound 22 ⟨0, 0, 37, 13⟩ [16949643, 2437280, 7683475, 20460625, 15376998, 447016, 6568514, 6997485, 3579029, 7381413, 6890580, 16253512, 7416940, 12127751, 12172484, 13062513, 14275137, 1671299, 9612497, 18077060, 9786444, 20383781, 6396940, 11544769, 1549425, 22625641, 5898534, 21209610, 17372833, 1385097, 14830001, 14336292, 13111634, 15841332, 14924970, 3160371, 2724496, 9634823655159514435, 473599234909217525133047181089294] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 37, 9⟩, verify_sound 22 ⟨0, 1, 37, 9⟩ [509187, 21154337, 22096128, 11981380, 11187654, 9973843, 16254377, 468340, 12093871, 4265344, 5490320, 3180755, 10888293, 3611664, 6835345, 10131458, 7687349, 9054690, 22067720, 5538150, 436530, 19116648, 3165649, 3284390, 11052676, 11575715, 569551, 12068978, 17221668, 9670308, 14826764, 15342859, 22428846, 6436008, 11783820, 19367541, 16857426, 1280588, 21497909544107, 7028539047938252788889307784234] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 36, 14⟩, verify_sound 22 ⟨0, 1, 36, 14⟩ [567564, 13252907, 4804673, 3353871, 19151367, 21305793, 10070432, 14931117, 2589188, 16393638, 5901616, 22479468, 3288616, 18268751, 1561605, 12011107, 20357346, 22647432, 199171, 1288579, 1581675, 17106310, 22583947, 20459759, 17903081, 3617261, 5886187, 4883712, 19048757, 4522217, 13716020, 379170, 19307692, 5330447, 13682884, 5803686, 4458830, 232174336591799695969, 614217922357162889861650153060010] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 38, 0⟩, verify_sound 22 ⟨0, 2, 38, 0⟩ [267649, 83348, 8538656, 17967305, 239726, 22325799, 7984485, 20980806, 6572044, 10080481, 16848204, 22134990, 218669, 7840265, 17225044, 14853268, 8498250, 18924645, 2135566, 12066060, 73162, 17120384, 6854052, 19238959, 4442498, 14123361, 5459316, 9945699, 20420654, 13915534, 3165266, 20269569, 21278248, 21405039, 22056146, 8857003, 4603061, 4830798, 16419235, 18484627, 540084236262600255331735441029478] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 36, 10⟩, verify_sound 22 ⟨0, 2, 36, 10⟩ [578067, 344489, 18202037, 4213969, 11607378, 5291586, 15909076, 3803814, 6661156, 22134311, 12952001, 22401039, 15806611, 1428867, 17996266, 9611680, 16860174, 18886960, 21448936, 5250677, 8792080, 5654734, 1709162, 4530595, 20030542, 17143201, 4695245, 2363699, 2147917, 10691156, 14795244, 3711666, 2295040, 5493352, 10129767, 10105518, 15113617, 4785392, 401986021334158, 8101893948537879578756114784363] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 35, 15⟩, verify_sound 22 ⟨0, 2, 35, 15⟩ [114081, 180435, 13771348, 15959488, 13866570, 87597, 11542737, 22024547, 14222480, 21499283, 12846727, 17050850, 16263283, 15914194, 307270, 9969108, 9929797, 14978470, 12171664, 15255780, 7653393, 9480676, 7623219, 8897613, 11193634, 15052810, 6665828, 5606019, 14845461, 6608131, 16132742, 19007939, 17996104, 21146148, 14326789, 13254005, 19269218, 13330236663704867850913, 591185713473649679468030282745133] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 36, 6⟩, verify_sound 22 ⟨0, 3, 36, 6⟩ [604593, 40593, 145703, 2696820, 20370446, 16814185, 12038146, 6894892, 2669892, 3544334, 12066476, 493190, 10796229, 14142868, 1256866, 4394664, 15973040, 18156004, 2634803, 3383636, 20037284, 18286759, 5742704, 20622343, 20976932, 5908011, 22351425, 1230025, 10915175, 19580520, 536915, 1328131, 11682126, 2304044, 17451016, 12204243, 15081029, 19275984, 19243428, 304780704, 58969471482824582755047221450027] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 35, 11⟩, verify_sound 22 ⟨0, 3, 35, 11⟩ [15413, 428437, 373993, 8471137, 15997034, 218737, 230537, 14863463, 8009296, 7971285, 21237089, 2772367, 14171780, 6669968, 17181280, 1616546, 9882830, 9093418, 8828996, 6605068, 5491056, 18002276, 2110961, 18951178, 20418187, 7669956, 8554731, 10617422, 15892939, 6965391, 10522064, 7742577, 18258089, 22530089, 18239496, 4671139, 22616389, 18984997, 1586788874793104, 344920292143408436876444454430183] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 34, 16⟩, verify_sound 22 ⟨0, 3, 34, 16⟩ [148815, 467189, 115335, 19990063, 22545773, 6998540, 708133, 13076772, 7983429, 9475441, 14786578, 5457288, 4522342, 12203119, 8932754, 9088385, 7484588, 5914281, 10893552, 5932690, 14228802, 16944258, 22118850, 17897806, 4654515, 2326834, 6725778, 4859264, 19938570, 7379243, 14095977, 3194289, 17842644, 8752770, 16033842, 20300262, 21171816, 75798151158169136894636, 654171393835180496509594149466217] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 35, 7⟩, verify_sound 22 ⟨0, 4, 35, 7⟩ [591915, 631942, 557581, 340270, 4270504, 11676199, 5521447, 349619, 15832467, 19023238, 1624357, 16026065, 20188834, 1156309, 4213217, 2276012, 10683696, 21400044, 5755181, 20986256, 9997504, 13742318, 504872, 9096718, 19106356, 3157171, 4626928, 5906816, 2759208, 16424363, 19339628, 16959154, 17026197, 11600104, 12227792, 3395922, 10787983, 3526798, 21595459, 9195433578, 17199096860887759817344082816309] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 34, 12⟩, verify_sound 22 ⟨0, 4, 34, 12⟩ [413921, 331047, 632485, 626056, 14733677, 16004263, 6892997, 17060045, 15861155, 10651124, 17181711, 6669363, 9805903, 19990193, 2105548, 14894218, 13718035, 15353064, 16876837, 20978339, 7944339, 9638546, 14782690, 11606501, 12829001, 9999428, 22104616, 8493098, 8042030, 17845738, 20393994, 480644, 17085931, 22360683, 10567730, 22544562, 3510802, 18896013, 294573472929594770, 218712184208233923422217907313667] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item12 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 33, 17⟩, verify_sound 22 ⟨0, 4, 33, 17⟩ [524679, 466412, 327877, 85536, 20364308, 19208560, 2229426, 15347080, 11718760, 22497319, 4818127, 13679718, 18195623, 16390690, 17241354, 2785422, 2754089, 4570797, 10602889, 13900234, 2264199, 7972338, 3154416, 22648970, 9675442, 4770000, 9896372, 13209008, 12624901, 7439434, 19237268, 22417702, 5680241, 20432520, 20448933, 11051540, 15124139, 730052308149882943774866, 259292241322569764665045892221346] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item13 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 34, 8⟩, verify_sound 22 ⟨0, 5, 34, 8⟩ [7637, 52293, 669159, 53525, 340113, 10110560, 17375244, 8567850, 22164752, 16427468, 5774445, 11645185, 2310798, 5718442, 5887271, 22591746, 17993344, 6468146, 12078374, 3639594, 14228609, 8886372, 18921674, 16863375, 5917131, 443430, 22229362, 9024881, 22383171, 16357515, 343344, 7608972, 7912450, 9900613, 11120932, 9870955, 1128108, 19172800, 2247793, 552989239521, 132280901345943466105483985896737] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item14 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 33, 13⟩, verify_sound 22 ⟨0, 5, 33, 13⟩ [106662, 272975, 99663, 365167, 440904, 13717713, 12014898, 18929124, 5555245, 16786052, 1683714, 6931856, 5938735, 11640085, 6728299, 17207851, 6902242, 19994152, 5481665, 20218349, 7486096, 11604084, 16885778, 5250100, 19309927, 7752244, 12703136, 7424170, 116034, 1360142, 22100266, 21374080, 17400161, 22428864, 13997511, 22559108, 8526209, 21597642, 2899512410926160204, 780200735741842024301302742336526] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item15 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 33, 9⟩, verify_sound 22 ⟨0, 6, 33, 9⟩ [538981, 593264, 148070, 280044, 282787, 308453, 21381378, 20271150, 18160709, 9962611, 16856519, 18915652, 7438920, 5746250, 15995949, 22588691, 12193088, 20594881, 19081289, 17206959, 7738581, 13817298, 13972081, 1355157, 21273124, 3691657, 21168367, 17936980, 14844324, 15256233, 4271308, 17897952, 8857888, 12172871, 4818987, 462306, 7909380, 2562485, 12626409, 730279955892, 701313395498688418782049141363169] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item16 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 32, 14⟩, verify_sound 22 ⟨0, 6, 32, 14⟩ [570543, 407910, 476836, 666050, 426340, 299500, 17215113, 7687439, 16876139, 22266990, 8605191, 16989874, 21571172, 18101476, 5263751, 14953025, 11063458, 12601523, 2721424, 14096051, 21210221, 21171438, 1411078, 16366146, 10684969, 5526570, 8423659, 11024672, 1553740, 3408363, 5652969, 17847653, 8914476, 5461089, 22417481, 4311457, 3478095, 13179179, 777544842052278423568, 740402156687202226499495795510827] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item17 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 34, 0⟩, verify_sound 22 ⟨0, 7, 34, 0⟩ [535626, 265748, 116943, 205233, 694445, 54443, 703908, 66894, 10501475, 20993489, 8934698, 7832756, 3293408, 12690468, 22658220, 21339314, 20043345, 10068359, 12094502, 4831744, 4504916, 8569028, 19302628, 11543763, 19144137, 12947529, 12240173, 14879272, 10685893, 3394996, 10918291, 21380686, 5262985, 16385282, 22298114, 10728972, 16824402, 5327921, 7386129, 18237764, 15073867, 777205300425804649625700752698672] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item18 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 32, 10⟩, verify_sound 22 ⟨0, 7, 32, 10⟩ [673795, 431502, 349633, 462193, 397734, 7279, 150544, 478632, 16090700, 18070037, 9458758, 5916147, 18252883, 2411885, 22185516, 1331593, 12913155, 17054898, 6885025, 2491621, 4492546, 20038922, 17119361, 14168693, 2103623, 4898115, 17989956, 19005801, 21023984, 19115208, 10795220, 18426272, 22286822, 2596107, 21274283, 3319334, 14143570, 21114446, 17408453, 183085108436363, 692706072868160158497914090823850] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item19 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 31, 15⟩, verify_sound 22 ⟨0, 7, 31, 15⟩ [697713, 437472, 337332, 275122, 45235, 436271, 328145, 20122121, 5743238, 14325861, 4674086, 7783042, 5788718, 2399918, 15844437, 20291820, 16384682, 3187219, 17107979, 1193588, 12947465, 2606474, 3525127, 17969810, 11705670, 9914692, 15324291, 640293, 3412457, 16815748, 12003490, 8570274, 2103873, 9477266, 6703119, 3590636, 20422184, 14942726, 25221584518737377526984, 390581439325275729962028640838054] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item20 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 8, 32, 6⟩, verify_sound 22 ⟨0, 8, 32, 6⟩ [563876, 133610, 79201, 316998, 173667, 576673, 658639, 106688, 1756164, 17152641, 20264976, 5521696, 10008746, 13829428, 3651086, 11610531, 691436, 15370503, 15081606, 9849293, 575663, 16011441, 13210191, 275700, 1151432, 12102020, 598699, 11076998, 10600673, 21608740, 11768915, 21044560, 22465802, 9515559, 13286772, 11720204, 19317865, 2637414, 13770209, 5785958, 67357329, 493631477825630886179843842968131] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item21 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 8, 31, 11⟩, verify_sound 22 ⟨0, 8, 31, 11⟩ [662051, 527776, 375913, 39399, 433487, 374094, 533710, 468514, 17971307, 2305712, 12798193, 11538081, 11058568, 5898499, 11078128, 9063553, 4534581, 7964944, 21115405, 21319042, 5516885, 14921361, 10603137, 500172, 10068160, 6462608, 4199913, 4261286, 20468173, 19960917, 22353260, 22497423, 8824401, 19052588, 10099714, 12815973, 3362273, 18448961, 13804789, 14718081616195090, 347955702503566687350756402113607] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item22 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨0, 8, 30, 16⟩, verify_sound 22 ⟨0, 8, 30, 16⟩ [657956, 426546, 703533, 335203, 77998, 170613, 665094, 503175, 8470151, 16036035, 11112072, 3615911, 16322993, 13905962, 18036328, 8535203, 20009993, 15089702, 22282566, 14175785, 2151719, 21447346, 6296850, 1223207, 14292583, 15121412, 22128074, 21608705, 16351882, 11546753, 82162, 16917707, 19350915, 7481749, 4564546, 16958836, 19040592, 12158061, 86240453851132625138251, 857700122956514745557465019433227] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item23 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 39, 0⟩, verify_sound 22 ⟨1, 0, 39, 0⟩ [20871, 10946924, 14700205, 1179765, 20229770, 5454129, 366249, 4298150, 4833454, 15206727, 10035210, 21177474, 15837700, 3425613, 15768096, 19345520, 12072196, 20174152, 7932303, 14129170, 1627339, 19438753, 10093808, 8882593, 8791476, 2146581, 17190063, 17975951, 2312517, 9948805, 11766323, 445484, 6928744, 22165036, 232738, 11653141, 3359374, 19577387, 10995809, 7483560, 411532260191746667665620207847814] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item24 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 37, 10⟩, verify_sound 22 ⟨1, 0, 37, 10⟩ [1267, 599715, 3388948, 20272209, 2759342, 10551718, 19413291, 15240769, 20627490, 21124267, 10726504, 8530960, 9478306, 3447242, 5840910, 3641861, 2229583, 7490831, 14320008, 19367277, 6654353, 18956529, 9620484, 12105196, 15277133, 4312369, 6312339, 12785185, 14295594, 12826901, 15734417, 6831762, 6432929, 8006153, 17411532, 10794092, 8601259, 21608545, 533714533260297, 327295886024344255952876615282855] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item25 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 36, 15⟩, verify_sound 22 ⟨1, 0, 36, 15⟩ [8774, 1525907, 11718926, 17913059, 17864294, 15798281, 8785041, 18337836, 18916448, 4568533, 9851114, 19937679, 15910485, 17276292, 17025365, 6593612, 15323146, 21083330, 11117704, 3851570, 8437920, 12078182, 22187379, 14779728, 1749316, 504871, 10561197, 19376336, 15345831, 218384, 5678530, 405058, 14262450, 15873283, 6794804, 14298129, 13872208, 16727289131434782511238, 619075260360317544284865511593153] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item26 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 37, 6⟩, verify_sound 22 ⟨1, 1, 37, 6⟩ [20487, 278048, 9682962, 13796488, 19562914, 16388641, 5722483, 20238511, 20460106, 10015311, 15874389, 11617870, 17084626, 9094246, 22386697, 13730127, 1409097, 5461120, 15743239, 22495491, 8960076, 6794346, 22102156, 18069899, 2152038, 14110097, 3681417, 7379378, 7743749, 4407981, 4294154, 2329999, 4435218, 3788846, 21414058, 10527335, 9882693, 10571977, 5656690, 437896363, 861262785460861124844602589199461] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item27 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 36, 11⟩, verify_sound 22 ⟨1, 1, 36, 11⟩ [236, 702048, 2143680, 2377903, 22588035, 12956680, 2693269, 569808, 13959312, 10602963, 13928079, 4445363, 4476556, 22322246, 8961557, 1655409, 10569348, 17173542, 18034318, 19303631, 21499237, 20128245, 3286031, 21561549, 9831758, 5774922, 2410638, 2509925, 2528523, 8722740, 15977508, 16090796, 22483979, 8923427, 13190378, 9973285, 3386513, 13908007, 15979253266483847, 532512335926837804864142781697329] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item28 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 35, 16⟩, verify_sound 22 ⟨1, 1, 35, 16⟩ [22054, 75269, 9444931, 5942857, 6784555, 8438176, 15847629, 6820147, 13685994, 7449668, 16103081, 20067566, 5677697, 18940365, 630275, 21109195, 5854696, 10695209, 2526388, 10112385, 11538700, 20990509, 3779857, 22432275, 10522981, 13109871, 10498165, 8469678, 21569871, 9091203, 11018481, 1528371, 572998, 18286980, 21510476, 10558643, 7709889, 356987174677629056127463, 410028204080284097613399825101044] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item29 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 36, 7⟩, verify_sound 22 ⟨1, 2, 36, 7⟩ [2438, 671236, 472274, 5524841, 18488448, 4598210, 2766889, 2134509, 4890634, 6862064, 7455368, 20403689, 17924769, 10726613, 15074787, 3290433, 22384241, 14910824, 2669957, 5255814, 7514319, 11714862, 17404973, 21318848, 5917746, 4796968, 365097, 3810901, 11607053, 5718275, 14325235, 22267984, 10551784, 8791154, 10590673, 17120843, 20323620, 21416491, 6332841, 22968599138, 137360676093638566980993833747629] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item30 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 35, 12⟩, verify_sound 22 ⟨1, 2, 35, 12⟩ [2447, 626926, 610441, 9850022, 5780619, 104775, 2151892, 18272755, 3460338, 8980496, 15769232, 12029096, 18193486, 17975683, 5947535, 9056495, 22520902, 17150498, 22651433, 5589012, 6563885, 475524, 19039686, 18173569, 213233, 2526730, 10103905, 14142119, 13998645, 12170402, 5710057, 10887598, 19336449, 12794901, 9962638, 3768580, 12233120, 10619555, 438593376928537185, 747015711261650954435544069966448] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item31 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 34, 17⟩, verify_sound 22 ⟨1, 2, 34, 17⟩ [7520, 262545, 701607, 6766962, 22038090, 18494579, 1460458, 14210506, 6444200, 20350252, 13895726, 22386287, 2707861, 2228433, 16956001, 16392306, 19925512, 16985571, 15928656, 595434, 2542100, 2567785, 6369748, 18070563, 1616517, 4492682, 11849868, 4695472, 22292691, 21335713, 6586861, 4833283, 15242631, 19993895, 4568289, 10035600, 14949522, 16930998426418776210947620, 701569383840779766972397224606795] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item32 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 35, 8⟩, verify_sound 22 ⟨1, 3, 35, 8⟩ [19944, 181928, 468018, 673930, 8432036, 6924547, 5912999, 18994471, 14959235, 2366957, 5325870, 87174, 4199753, 15831668, 2760720, 15079475, 18234571, 17203526, 17271154, 21006957, 19219110, 2446788, 7867795, 17935380, 12762439, 9536992, 1736932, 1453349, 13289896, 17838381, 11966069, 11719905, 9636081, 12196979, 20452561, 16040401, 465315, 4704564, 8991243, 81750600242, 455644009661278347839688876799663] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item33 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 34, 13⟩, verify_sound 22 ⟨1, 3, 34, 13⟩ [8565, 54725, 403698, 626064, 19343540, 3350549, 12833928, 15963212, 15125830, 20399394, 198155, 6441487, 21415594, 6736148, 16155880, 16430452, 13903874, 17928647, 18928067, 14724480, 15094274, 5745160, 5263597, 11736585, 4574466, 4687473, 19092561, 19175973, 12733749, 569645, 16328779, 4636775, 13212737, 3331695, 11707427, 10796577, 16780932, 9545856, 8417317884128600619, 611260346251775234921983334072544] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item34 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 34, 9⟩, verify_sound 22 ⟨1, 4, 34, 9⟩ [4209, 344231, 284019, 577664, 410867, 20458977, 17912109, 266837, 15340850, 99535, 19040943, 13644355, 2374246, 8829138, 1328740, 5362737, 14909745, 4630790, 22230089, 345587, 3649995, 14302357, 3347850, 6297265, 10950049, 7702866, 12856354, 4568674, 372878, 18927819, 9965195, 531538, 21514663, 5512495, 10081796, 21374291, 12690896, 9054704, 1223335, 16578787719271, 175184667316965646125900235232647] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item35 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 33, 14⟩, verify_sound 22 ⟨1, 4, 33, 14⟩ [19857, 217258, 429730, 216309, 430127, 6400236, 15313580, 5640851, 20620464, 5849201, 5511317, 9059885, 1293458, 2690321, 3284999, 17288302, 13685070, 2103588, 14961044, 14256181, 12092004, 12857008, 6856045, 22035630, 6902305, 9896370, 8917314, 4664839, 379434, 3452289, 16780450, 14766385, 13927781, 20228353, 16109800, 17117193, 15936588, 7650894, 21526208413451913413, 739240157752253426981890519501290] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item36 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 35, 0⟩, verify_sound 22 ⟨1, 5, 35, 0⟩ [20531, 178773, 282124, 301742, 201025, 239925, 9544147, 5583494, 12039857, 19185185, 2359655, 16949923, 21321093, 21240240, 9585669, 16391558, 12655115, 14811715, 3820042, 12734825, 13059155, 4432307, 11713869, 17924550, 16798799, 11639987, 3571923, 15107216, 1162928, 19935271, 4704451, 1329525, 4556264, 5277837, 15736371, 2704718, 19321388, 11806722, 13702697, 7819568, 7637330, 876350575725790934610236902839876] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item37 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 33, 10⟩, verify_sound 22 ⟨1, 5, 33, 10⟩ [10446, 302549, 331796, 250028, 295151, 578631, 8507878, 8401237, 2631206, 7868677, 1297736, 5328166, 20285062, 8898882, 20066868, 19565606, 7615117, 3675723, 22454855, 4278785, 1516162, 13677166, 17146933, 10536303, 11937412, 17845295, 17281600, 14271941, 11024675, 19311689, 9616810, 7453252, 14162272, 10653105, 8964211, 11997733, 15094786, 4393999, 5249715, 119318878063012, 791344787438833080332532634961007] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item38 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 32, 15⟩, verify_sound 22 ⟨1, 5, 32, 15⟩ [11796, 447050, 460080, 198191, 477318, 238193, 1594450, 2589352, 6930444, 19377229, 19977519, 19401929, 11944978, 1451013, 5323047, 657732, 3512580, 21234764, 16927815, 1709347, 16398346, 12919951, 10687971, 22519819, 20584864, 9804941, 3624325, 21103985, 8723501, 18003171, 14332143, 15258792, 5780938, 18140264, 11812932, 15060213, 13179555, 21317187, 23218123387645882206765, 264267184034585076626643929879697] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item39 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 33, 6⟩, verify_sound 22 ⟨1, 6, 33, 6⟩ [18004, 344456, 393649, 565737, 298514, 437429, 379092, 7951569, 7505251, 12001351, 250154, 595592, 7747669, 1625204, 7473454, 11543600, 1119501, 5776041, 5873870, 6411657, 9867603, 10728625, 20430925, 660070, 19974228, 16331876, 16921069, 13207557, 14716931, 7381359, 11684230, 12171285, 18320779, 2304113, 15804582, 11156524, 1391171, 502448, 7873672, 13832878, 593085070, 449248955948646173282053808737513] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item40 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 32, 11⟩, verify_sound 22 ⟨1, 6, 32, 11⟩ [4340, 408138, 98953, 343465, 379137, 102951, 508355, 11981422, 15370666, 17085101, 8853611, 11943092, 18980868, 17144289, 512041, 12030624, 16001714, 17380364, 18417957, 11706914, 14847364, 7740011, 11115680, 16876933, 22322451, 20060803, 7930306, 4506824, 10668436, 1267057, 7785514, 11014577, 9931155, 22529473, 19175841, 19925029, 7866560, 21550600, 6623301, 21994260644760208, 451332496684255436923733082198473] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item41 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 31, 16⟩, verify_sound 22 ⟨1, 6, 31, 16⟩ [7571, 377091, 116365, 103782, 426276, 230885, 50451, 7412288, 22645226, 274730, 18457646, 15863431, 16133139, 6313325, 4210993, 3671253, 6469295, 4280818, 4427219, 17411335, 22100108, 18033261, 7767221, 17247820, 21146116, 7672494, 5720488, 21006505, 17891442, 13705801, 12624526, 19405095, 6702414, 19204405, 22546785, 5656945, 665711, 11674089, 210186104819397853138576, 133674640910465676390296807932083] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item42 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 32, 7⟩, verify_sound 22 ⟨1, 7, 32, 7⟩ [7209, 502924, 690666, 78409, 71950, 667305, 362162, 272929, 6334894, 21539853, 21437458, 16384466, 13869218, 5750855, 6723076, 10730626, 19058115, 10945620, 18135168, 13933027, 505418, 11931241, 6636139, 2380971, 8934627, 15048204, 18273282, 4830568, 21087624, 16357553, 22595788, 1678988, 20617322, 8949807, 18920583, 9835844, 20486656, 3679237, 21105957, 3848705, 21089558540, 185180062475187992348193378870773] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item43 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 31, 12⟩, verify_sound 22 ⟨1, 7, 31, 12⟩ [6415, 15529, 596523, 469204, 632299, 148640, 458864, 216289, 3641681, 2494880, 19445411, 8554862, 20192748, 3514374, 22162853, 6751541, 1315397, 22072642, 17011329, 7930389, 4506190, 10003018, 16952620, 7774528, 20590257, 13676654, 2563405, 17106278, 19273173, 5867651, 3590634, 5452020, 21079245, 18957716, 20022773, 9879623, 9054613, 21480032, 18293844, 89619552505536033, 130779274688789679186510471108680] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item44 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 30, 17⟩, verify_sound 22 ⟨1, 7, 30, 17⟩ [555, 330313, 167247, 627075, 40387, 105748, 639628, 437895, 17111445, 18982049, 6362473, 12918377, 14702068, 18878896, 21121587, 15106261, 3842063, 16951432, 17924322, 16090660, 1191426, 2741800, 8886853, 2234804, 12631659, 11612626, 16262386, 13154912, 14198401, 22255146, 10749216, 16889319, 8606029, 8848908, 9000291, 20125130, 14818662, 13706917, 1456407540121216620181589, 755732975342968163469580710464554] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item45 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 8, 31, 8⟩, verify_sound 22 ⟨1, 8, 31, 8⟩ [9383, 11797, 447791, 693316, 164084, 594157, 345767, 378929, 140490, 10795139, 17273379, 328820, 1415719, 14721346, 11080973, 3516050, 22236392, 16832066, 16306371, 15774728, 12815018, 5742161, 3460140, 1712713, 15324646, 20426384, 17021029, 6703108, 4834608, 12951648, 2740559, 5876230, 13059087, 11673794, 12236819, 15053972, 5675598, 3589523, 9516556, 12847141, 292060287406, 455231873574622103053119393380677] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item46 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨1, 8, 30, 13⟩, verify_sound 22 ⟨1, 8, 30, 13⟩ [7343, 207407, 674091, 148736, 441378, 545161, 590437, 343573, 568513, 15024232, 1329609, 14238083, 20161166, 10526377, 13047111, 3386857, 1494283, 21071302, 9588369, 7951918, 21218498, 7353808, 12851205, 20451905, 5678082, 10062406, 6695557, 10625715, 18994191, 12174348, 8818789, 20317702, 5624905, 10556032, 4404897, 17141282, 112779, 22523982, 2340495, 12010626734007788003, 247963267257630678144381987670421] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item47 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 37, 7⟩, verify_sound 22 ⟨2, 0, 37, 7⟩ [4744, 7776, 12884065, 16827400, 20069667, 22319183, 13245992, 6623269, 12924480, 19236265, 14879304, 19221697, 17466848, 22201702, 17417812, 19075440, 2530592, 3321134, 14686611, 4603207, 5254580, 17970453, 22460938, 17172653, 2789835, 17089858, 20238709, 14262758, 15249524, 15845011, 18255375, 7608962, 15078919, 120388, 3391114, 10656808, 5702728, 5877234, 11651463, 1409988681, 424117846849521472632388986518697] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item48 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 36, 12⟩, verify_sound 22 ⟨2, 0, 36, 12⟩ [18640, 8526, 5457524, 17114660, 1573282, 20192640, 1282069, 4794420, 166414, 8539365, 15075634, 14263400, 17479723, 16175424, 18913429, 13669488, 21082434, 4278381, 6704203, 22518061, 18108901, 7916174, 12232082, 20037162, 11850259, 3396865, 2565608, 7421261, 5887181, 2313681, 9615712, 3480192, 11779116, 250216, 4604137, 11650084, 5620754, 5943792, 489173089459052945, 584841987294671650800791220918372] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item49 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 35, 17⟩, verify_sound 22 ⟨2, 0, 35, 17⟩ [15913, 8394, 20428245, 16108964, 10619316, 7966741, 3316144, 22085970, 3745224, 2495105, 2766953, 5841329, 15057521, 6591759, 18523275, 361874, 2479376, 10556917, 306343, 10100752, 15765962, 17268908, 635107, 13093105, 3808614, 17368740, 19092907, 21185189, 14912038, 1381990, 3579137, 8949875, 414286, 15076834, 11015207, 20985171, 18166049, 13432347448427633944299724, 712522444915263311948632684728512] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item50 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 36, 8⟩, verify_sound 22 ⟨2, 1, 36, 8⟩ [21031, 19842, 209922, 13683887, 19118373, 13275689, 610787, 10700464, 16430355, 20468070, 17052292, 7750210, 20481707, 9553314, 8043045, 12599747, 15306378, 1187331, 2635109, 8500811, 21282977, 378345, 8946342, 12767442, 657542, 11573744, 479493, 2461994, 11997799, 1513586, 6605125, 3482197, 16322570, 3376619, 13869733, 7655082, 1129480, 14946796, 9873793, 586747062412, 259048433936942531603125504616496] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item51 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 35, 13⟩, verify_sound 22 ⟨2, 1, 35, 13⟩ [13889, 16404, 668338, 19235206, 17831970, 1583720, 18286249, 8640002, 19405480, 22514053, 20360239, 430386, 9877763, 12856521, 15833265, 5262723, 15211635, 10604783, 12194053, 9766114, 11935024, 13843810, 2690602, 5875181, 15893812, 3592816, 18069004, 8880468, 18088621, 22644369, 16136196, 21449030, 10666126, 4443681, 10883655, 22122690, 19052913, 2559332, 5308864425772654933, 631766722239449853639886392079632] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item52 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 35, 9⟩, verify_sound 22 ⟨2, 2, 35, 9⟩ [6216, 9715, 300103, 273924, 20317392, 18436437, 3573333, 1715665, 10573319, 17379393, 5264426, 21037380, 10887219, 13640132, 19237351, 1180041, 14257616, 21407056, 16944456, 14978560, 18239723, 12716559, 16323189, 17829354, 13843595, 6890516, 18003522, 8984177, 14880020, 9025973, 12682414, 20123938, 13275686, 5609780, 7351982, 3518705, 21077039, 22326887, 16299237, 16950577076392, 387449254106654461699781793846672] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item53 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 34, 14⟩, verify_sound 22 ⟨2, 2, 34, 14⟩ [14565, 8640, 205330, 502050, 17963118, 10001900, 8499890, 104082, 11847717, 7493026, 16974466, 14257704, 18033164, 3506305, 16165547, 22062565, 12131940, 3853703, 13781446, 3753005, 2792709, 238732, 17017217, 15992963, 5589408, 18323635, 11981102, 15374387, 2477073, 348784, 22294704, 5559853, 16400833, 12655243, 6660713, 11063748, 16256288, 10768418, 414385372068770729281, 423922057909951520422343892573827] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item54 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 36, 0⟩, verify_sound 22 ⟨2, 3, 36, 0⟩ [6691, 516, 243218, 688335, 544148, 15256585, 19172964, 14847298, 10703980, 1345740, 13938178, 18910630, 14006386, 6344171, 8771111, 15027885, 19045777, 9078829, 11143785, 4602129, 15353170, 11179204, 12597474, 16003428, 12165332, 7438889, 16030213, 4669923, 81554, 16830764, 2364818, 4858375, 10506401, 8721953, 499341, 7388595, 3511304, 5880489, 2475428, 19376661, 1201387, 147808108426386589745130443641136] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item55 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 34, 10⟩, verify_sound 22 ⟨2, 3, 34, 10⟩ [16980, 21618, 563821, 458925, 296454, 16092464, 22596066, 2445361, 1648103, 5810863, 14753929, 19072488, 5845282, 13049089, 12111236, 600304, 7514498, 3298696, 11012740, 17241123, 14325771, 11706932, 16056621, 4820615, 6722126, 18128291, 20619279, 9011590, 10112053, 12823759, 8866996, 22564064, 19310891, 21173359, 4238406, 20252066, 15249931, 2118084, 148707, 410602439098540, 826634865054849460763786419356685] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item56 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 33, 15⟩, verify_sound 22 ⟨2, 3, 33, 15⟩ [5522, 21649, 344069, 102670, 343281, 12224020, 21472677, 8950828, 10729010, 13047859, 560456, 21176545, 11938082, 4490566, 15937092, 3853319, 15312549, 14686273, 19311651, 11645008, 7647379, 16921813, 8044148, 6859788, 2337930, 16319117, 3148037, 15338154, 3678255, 9603683, 4436532, 21381577, 8500563, 15107618, 19090953, 15750722, 5751367, 22454638, 10011019568838281935444, 590067418356364151851995958023687] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item57 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 34, 6⟩, verify_sound 22 ⟨2, 4, 34, 6⟩ [2196, 450, 532933, 373236, 244371, 76294, 2634863, 13876358, 7507317, 21089744, 314760, 9649314, 8634667, 4459977, 10765417, 8437299, 9079842, 3289415, 19207471, 16165008, 22563181, 1364229, 6473128, 20625764, 184362, 2505259, 1414820, 10703249, 11537747, 2701523, 19050513, 13287024, 19580099, 22093158, 13193641, 1615431, 14254226, 689613, 6340626, 13770113, 7917903, 226971682496296896277164348032077] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item58 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 33, 11⟩, verify_sound 22 ⟨2, 4, 33, 11⟩ [8263, 12425, 172419, 302506, 479345, 244754, 17053748, 17212498, 22119730, 17989964, 19343013, 21548493, 705776, 6703377, 5705030, 12756467, 13085972, 11949511, 16299380, 3511634, 2474022, 1314097, 21594674, 11749792, 16322984, 1214997, 1480202, 117996, 14876938, 15805037, 6587012, 2149749, 21286406, 15868582, 1196135, 4819403, 4669826, 1426767, 4429301, 11965355402563591, 309528654956524871493044337676629] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item59 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 32, 16⟩, verify_sound 22 ⟨2, 4, 32, 16⟩ [7745, 20003, 412070, 152176, 249903, 140369, 12165188, 137666, 2472207, 18010214, 9768453, 11018291, 21583018, 18959856, 7777824, 15906836, 4817313, 6896139, 13061411, 22385864, 1394798, 526571, 12654896, 18219593, 12926052, 16813493, 8041104, 11174161, 17865319, 10951949, 9816225, 13771406, 16426436, 14293666, 9835604, 3323360, 11935048, 16307243, 212104424413356445870215, 408238713990262898835020325658784] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item60 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 33, 7⟩, verify_sound 22 ⟨2, 5, 33, 7⟩ [8659, 11662, 445446, 368000, 664962, 498849, 672909, 1609356, 20263505, 10032339, 12796147, 16060881, 6423179, 20288995, 9454948, 4470259, 7455186, 5351507, 14892309, 17046095, 1585835, 10783789, 3524616, 9906353, 10716784, 19148258, 22516362, 19566657, 2676224, 8716743, 10700033, 2626855, 12700164, 1742100, 4293031, 9929378, 21574734, 12767473, 1357478, 22132073, 14433720976, 634604235403090520588495979120908] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item61 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 32, 12⟩, verify_sound 22 ⟨2, 5, 32, 12⟩ [18736, 9664, 343110, 467271, 478861, 509289, 381202, 11045044, 2539178, 4862209, 22269330, 6783333, 15781164, 10915955, 5801376, 15256752, 6336020, 7427343, 6771172, 19336199, 17465965, 4790289, 6608019, 16332323, 22129933, 140466, 85514, 657452, 2379116, 10900515, 18525257, 14827745, 16093456, 3442322, 5937550, 5675521, 21078567, 16882860, 9770247, 122974141503871532, 177762514510971824121888662356482] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item62 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 31, 17⟩, verify_sound 22 ⟨2, 5, 31, 17⟩ [22021, 17999, 302698, 78855, 688578, 275108, 208942, 1192018, 6476149, 21177895, 5751016, 2609585, 11012369, 597026, 4293250, 20195780, 7717069, 5607730, 5804041, 13964675, 4639078, 21509422, 7752330, 7818723, 20283724, 9799091, 1561702, 5713459, 6861280, 558604, 10602690, 19217832, 21288164, 17244819, 1314313, 5361325, 12893451, 1751156, 10476612793809420067909094, 414008128184579224297611305590244] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item63 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 32, 8⟩, verify_sound 22 ⟨2, 6, 32, 8⟩ [203, 7242, 284212, 591522, 513028, 508546, 411061, 510501, 395572, 639274, 15226051, 7818336, 8558723, 1299820, 21212229, 20271527, 1606062, 22364387, 2145683, 6965581, 10597873, 10073667, 17153217, 4763265, 10034315, 8925771, 15077681, 3646049, 20094212, 19342376, 2250320, 12013955, 19048928, 9837013, 5286029, 10944774, 6599761, 12758440, 16782788, 20488262, 669185654900, 578459961268274700829417928107010] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item64 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 31, 13⟩, verify_sound 22 ⟨2, 6, 31, 13⟩ [16712, 17813, 284238, 335539, 80266, 394802, 503821, 597160, 18984621, 12068018, 18044013, 17210453, 9489830, 15896115, 22530057, 16056788, 7459020, 6329986, 14295051, 19206690, 14990405, 16953492, 8534547, 174498, 17847630, 12034113, 7963137, 4247555, 4567698, 6882627, 1162440, 6771859, 18133511, 16257031, 9675306, 20385035, 3780681, 5612678, 12199342, 1698115668177208493, 165251958427785496410501429702925] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item65 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 31, 9⟩, verify_sound 22 ⟨2, 7, 31, 9⟩ [20104, 4166, 411968, 48401, 102880, 593428, 174755, 84179, 381255, 525778, 4732277, 13045813, 17011731, 16947762, 579081, 8390706, 10884356, 17054251, 1349095, 2795083, 9581041, 4827207, 7360563, 5877963, 14864464, 14301386, 15841578, 13763029, 15314221, 6725877, 6304865, 8717698, 1482187, 3490187, 14193743, 12848777, 20619631, 6792803, 21531942, 7934508, 17233737762036, 326010284879123628684592813784582] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item66 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 30, 14⟩, verify_sound 22 ⟨2, 7, 30, 14⟩ [18635, 19118, 266449, 262389, 38503, 644616, 11653, 212545, 399887, 20268035, 9981383, 13980267, 7489928, 534931, 1196268, 4294281, 5358152, 6378803, 18326853, 8823850, 17155470, 9554566, 2655844, 4636746, 11075663, 3610644, 467305, 3658795, 5555821, 2380269, 21374402, 6619821, 1551522, 3386028, 12010613, 13678759, 15909508, 18518477, 21334599, 298829190592777816303, 580718929223212353180759694351924] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item67 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 8, 32, 0⟩, verify_sound 22 ⟨2, 8, 32, 0⟩ [15592, 14516, 593417, 501971, 205966, 38097, 12624, 346759, 137258, 525902, 16305613, 13808085, 22219407, 2557546, 8033805, 4429298, 6889837, 5511569, 3835530, 3460165, 8932462, 566708, 2101729, 212359, 18883824, 7915955, 17450124, 15029643, 4459533, 12060897, 18949477, 12682516, 10500389, 18252931, 12666184, 19252501, 13737314, 6956720, 12169519, 4893812, 9011682, 20611428, 777080236804272783409365967280500] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item68 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 8, 30, 10⟩, verify_sound 22 ⟨2, 8, 30, 10⟩ [7649, 17993, 565440, 12910, 462229, 143616, 72244, 377481, 512237, 691458, 8555535, 14177476, 7749232, 1230254, 16258276, 2707915, 12662932, 2272847, 2237025, 17124556, 17377926, 378537, 3288466, 14274730, 10962530, 5718290, 22193197, 13814786, 17083044, 8768814, 19578215, 2336969, 3452980, 7967043, 13915494, 6406149, 1331634, 13147146, 9569487, 1394147, 633777303901422, 424876426300909253103631159698664] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item69 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨2, 8, 29, 15⟩, verify_sound 22 ⟨2, 8, 29, 15⟩ [6157, 14437, 572710, 244130, 142991, 657792, 601191, 394546, 460372, 531765, 13279239, 8865094, 5282144, 6436084, 19156325, 8900263, 14189071, 6399157, 2732498, 20386058, 22135106, 12094512, 2666662, 1485291, 18492068, 14164355, 5318253, 4790752, 17092659, 8506917, 22578445, 600243, 14757536, 13936756, 7672203, 4824098, 16915954, 13113801, 17445346, 11860306480682046361696, 747091939680167365648770563888611] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item70 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 0, 36, 9⟩, verify_sound 22 ⟨3, 0, 36, 9⟩ [1712, 19685, 2644, 4609038, 1647764, 3654099, 5342603, 19445796, 4214184, 6884736, 12781033, 1409130, 22185579, 8725617, 22625934, 10000654, 18233444, 2511472, 10921316, 10894354, 20219953, 433797, 15969350, 3683463, 10663558, 21500522, 9081323, 20436514, 7349772, 2602439, 12763720, 14881866, 11056341, 2535048, 6594091, 15283874, 11018279, 16785515, 562484, 16788158586437, 744672007730953845723932178830956] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item71 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 0, 35, 14⟩, verify_sound 22 ⟨3, 0, 35, 14⟩ [5230, 579, 8741, 2347567, 4792529, 2446964, 19403217, 14955539, 18917999, 16784929, 17085484, 16035496, 15218337, 22218033, 8520866, 9447846, 3194036, 8502667, 22105490, 4409421, 19211918, 4271667, 11045391, 15946261, 21347553, 15081474, 20098509, 6394508, 4210091, 12827301, 17409159, 9830770, 11745603, 4883082, 3448179, 5559690, 21416168, 16882854, 642450916084786858371, 18106163613014120818504142131601] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item72 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 37, 0⟩, verify_sound 22 ⟨3, 1, 37, 0⟩ [3524, 21730, 19505, 329287, 8468659, 18261607, 4260295, 15941891, 20354580, 20319791, 230477, 4720817, 12618762, 22515728, 12894581, 21317937, 5358037, 2601331, 21043303, 9590368, 4400203, 19137903, 8586925, 5559884, 7505392, 4623688, 11751904, 10784324, 172597, 6633728, 21147168, 15255913, 19409326, 18226666, 12792880, 5853615, 3813843, 6883667, 14898443, 7777929, 21008776, 455422397164829511507756131199651] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item73 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 35, 10⟩, verify_sound 22 ⟨3, 1, 35, 10⟩ [17679, 19526, 13587, 84076, 13739380, 17140866, 14829573, 17254881, 5771562, 19406933, 21142640, 9675407, 1359878, 4562444, 11183713, 21432548, 15898924, 3821098, 22418792, 10762260, 13849129, 14926860, 18287797, 22262401, 146632, 12178914, 7771754, 8561729, 15041651, 6980018, 9439662, 1231180, 3657096, 14133451, 6751825, 6829732, 10489380, 2771345, 379119, 610968037117153, 259055688389599792903666620775075] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item74 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 34, 15⟩, verify_sound 22 ⟨3, 1, 34, 15⟩ [8210, 16011, 3399, 495117, 22499941, 8866191, 18322790, 5490034, 10954152, 9021447, 11146513, 4524073, 9997936, 21170663, 22394442, 19571041, 460429, 9452691, 15212741, 4721202, 8426828, 7767438, 10996368, 4242636, 14095011, 16795019, 18461774, 5559820, 1627207, 21109026, 3361797, 6345968, 7646290, 4459531, 22452691, 6890880, 12649091, 7973988, 11846615839628577980589, 378023565443466682336149615674991] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item75 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 35, 6⟩, verify_sound 22 ⟨3, 2, 35, 6⟩ [10341, 4307, 16037, 367908, 401510, 22549875, 10956836, 12001424, 17125811, 15970598, 12714067, 16788526, 12126857, 6954497, 6862957, 15374912, 14320818, 181300, 18452108, 12093571, 20262991, 8587731, 17371811, 7676947, 10002658, 8437077, 13647248, 11083942, 6665536, 13672105, 8832500, 14909545, 13708942, 17942980, 10039663, 16864264, 9614832, 22630572, 18422932, 8455279, 175679539, 220829492991870914996674934186306] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item76 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 34, 11⟩, verify_sound 22 ⟨3, 2, 34, 11⟩ [13770, 12390, 17602, 363698, 39054, 18131459, 15369607, 19940774, 7421453, 6794665, 20201098, 18886914, 14865932, 5657729, 11817173, 22350991, 14975216, 9681954, 20326475, 13806722, 20008965, 16785963, 367893, 12207596, 19308684, 3573299, 13242018, 16857350, 3657224, 6626432, 9812548, 9938947, 9980101, 14306752, 1646249, 22625457, 16830693, 19188778, 21579076, 16472059756000401, 87874636253078839175252685796832] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item77 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 33, 16⟩, verify_sound 22 ⟨3, 2, 33, 16⟩ [8581, 18671, 6485, 237994, 667883, 3741152, 4854848, 19420704, 2609389, 7477417, 2697223, 6326571, 4703317, 11807265, 3815080, 1388845, 15248905, 12632706, 8964308, 4525746, 20136426, 20067843, 14788141, 14686699, 5771371, 19353260, 10125970, 20319426, 1529321, 7873089, 18450085, 17937612, 11616268, 11979936, 7971022, 15765875, 8852802, 9581012, 197791124436385475366381, 47031406424216639434814667397684] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item78 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 34, 7⟩, verify_sound 22 ⟨3, 3, 34, 7⟩ [8426, 12512, 13670, 369768, 500365, 206322, 21448002, 1674663, 9684618, 10625030, 10912917, 8919522, 10096018, 15878604, 22579723, 1412421, 11607154, 12929195, 8605701, 16433171, 3614213, 17384643, 1512038, 7932368, 15906080, 10139923, 14101522, 14320960, 3199153, 13257382, 133326, 17410548, 9852133, 7976084, 19989035, 13148194, 9081933, 4771491, 15777931, 12723745, 15283532389, 581234569328801245818103028493971] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item79 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 33, 12⟩, verify_sound 22 ⟨3, 3, 33, 12⟩ [3396, 9647, 7189, 73313, 337364, 659756, 8534434, 21236976, 2102388, 9637460, 1376692, 17187923, 16372260, 21137894, 1649072, 22193732, 8431119, 19405154, 14861923, 284267, 3674539, 5297643, 2803110, 12633669, 8796179, 3557737, 12964330, 2636009, 13912545, 137897, 13730325, 8596078, 5687535, 20097252, 18067118, 18042255, 604364, 7384616, 11806788, 258405506048626348, 46113821974431318630712068407779] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item80 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 32, 17⟩, verify_sound 22 ⟨3, 3, 32, 17⟩ [5127, 4640, 10351, 198027, 513643, 511202, 21274018, 13637968, 1192114, 11185415, 119342, 18460773, 2410693, 21121509, 16883241, 3346963, 1549992, 12146057, 21238381, 16813742, 8571916, 1511537, 19285488, 19549482, 6368437, 1347917, 8500691, 12003392, 17433920, 22100208, 6916369, 22055469, 19119304, 5283181, 13941391, 10893524, 18415882, 17185931, 15957158058794198718775972, 343558538268176876493845122103885] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item81 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 33, 8⟩, verify_sound 22 ⟨3, 4, 33, 8⟩ [18444, 15380, 15504, 394894, 277728, 432244, 368768, 14980354, 4754060, 1183055, 19310218, 10751605, 7722450, 17075237, 8867111, 17188146, 15244353, 2248914, 2786603, 21348552, 19441867, 17869103, 13815011, 12692661, 17011284, 546029, 2298156, 3751281, 5718066, 3689551, 14164531, 6465969, 14685831, 2273645, 10492580, 14129461, 5341873, 12003937, 16425363, 4634835, 2495841555, 365782319540748923503725675522562] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item82 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 32, 13⟩, verify_sound 22 ⟨3, 4, 32, 13⟩ [368, 5704, 21549, 503073, 310606, 81102, 70219, 3395073, 16265363, 13714756, 6622498, 15080880, 5487283, 14189029, 22386065, 2144680, 6998052, 3288623, 4196944, 3675220, 668013, 22167184, 11181136, 3581612, 6557940, 14141830, 14224403, 20402498, 17989902, 15280363, 5281813, 17015974, 20206115, 9838833, 21561683, 20317833, 19104038, 10529896, 6411537, 13385868501543172276, 139456524639278473114607638164805] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item83 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 32, 9⟩, verify_sound 22 ⟨3, 5, 32, 9⟩ [6162, 16742, 19907, 249108, 526804, 117421, 444034, 694880, 14156264, 14850688, 4598379, 1168745, 15835477, 10589537, 13146197, 22648137, 3357092, 5740578, 13992071, 566698, 11785778, 20323652, 21272837, 12623877, 19007781, 5801424, 21611628, 15804875, 12964336, 19370252, 8923687, 14228993, 7649826, 17375908, 9983027, 2735328, 19337418, 402925, 4247657, 18912692, 13728161708290, 494922860614187827680637074249390] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item84 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 31, 14⟩, verify_sound 22 ⟨3, 5, 31, 14⟩ [327, 18880, 17891, 635399, 80097, 667241, 374086, 557701, 17971841, 8404582, 15969864, 9586854, 15248565, 16918688, 22320242, 10953122, 6857956, 21114159, 22364355, 20190733, 10765889, 11573699, 22383105, 16089217, 4628104, 3813933, 6366546, 22465043, 2723944, 12006700, 18960588, 2802124, 10585713, 19376519, 409254, 72809, 15904813, 17273512, 20089396, 452221096664520643075, 755939535964986680701391583063561] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item85 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 33, 0⟩, verify_sound 22 ⟨3, 6, 33, 0⟩ [16717, 3268, 7340, 349487, 688497, 46662, 331432, 14981, 525685, 10792211, 4542867, 22086799, 2395187, 16322563, 10028302, 10077505, 2280936, 13999763, 10501490, 15106433, 4868277, 6928962, 5525711, 8799811, 7820708, 14298505, 7348369, 12656306, 17093167, 16856307, 570576, 3376686, 15045926, 14757004, 3678417, 19943477, 15968460, 13742597, 8955122, 15798804, 15215717, 75942, 370721441659957890804129156284992] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item86 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 31, 10⟩, verify_sound 22 ⟨3, 6, 31, 10⟩ [8369, 20739, 18090, 174290, 610311, 364117, 119876, 15523, 137697, 20427857, 12697102, 15246536, 13646468, 6469776, 19172973, 17223859, 4706824, 1427475, 17108524, 4829841, 22196527, 11608116, 9965005, 5297289, 21212627, 19215409, 13906129, 12091568, 1653838, 6665461, 16855175, 376140, 21278310, 329776, 9773742, 3380294, 1298089, 73028, 20007370, 11812076, 10145329355189, 735679799316641721764907740279472] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item87 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 30, 15⟩, verify_sound 22 ⟨3, 6, 30, 15⟩ [14960, 6401, 3443, 429509, 283856, 106162, 7755, 496661, 246097, 15278407, 11714702, 20002036, 18135428, 18273792, 2590281, 13274625, 8541538, 14296464, 22353441, 5865548, 7980610, 4277696, 21507342, 16095889, 6902016, 4826115, 3362284, 4794383, 10532294, 22328514, 9801935, 9581829, 5452385, 20985450, 8793635, 10617961, 10557071, 1134983, 7651919, 25429381220542771014885, 99732481507573522517394757858800] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item88 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 31, 6⟩, verify_sound 22 ⟨3, 7, 31, 6⟩ [5802, 15908, 5556, 527620, 436327, 689709, 109588, 426160, 211272, 601254, 9485421, 3780037, 4883009, 8933447, 15735340, 16274644, 5647554, 12812627, 5811719, 20088036, 1482830, 19113164, 21340626, 14990771, 10527271, 22415983, 9830514, 4638795, 17180883, 17093729, 21102867, 4306953, 19398735, 19433765, 14924996, 6326608, 7980715, 14111019, 18140212, 19149269, 3713676, 339825935, 428639267039357153271221978568809] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item89 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 30, 11⟩, verify_sound 22 ⟨3, 7, 30, 11⟩ [21968, 8266, 5429, 119178, 43148, 502869, 530439, 374435, 205199, 512461, 2306737, 16948897, 4460034, 7677037, 497026, 14288176, 13803745, 22367403, 14982283, 16010386, 18974316, 12898478, 20383303, 17451091, 17120384, 21339238, 18286886, 18500961, 6637165, 174504, 7906927, 13144711, 10038816, 2605637, 6473294, 11749648, 3711023, 3286432, 342293, 13776914, 22589677570732384, 771226897098869459277894058855078] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item90 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 29, 16⟩, verify_sound 22 ⟨3, 7, 29, 16⟩ [20590, 8238, 11468, 103824, 428234, 315440, 237644, 82607, 346756, 636544, 362837, 5441127, 4698402, 17217940, 3414321, 1463491, 8046160, 242959, 4598417, 109166, 11577827, 22645998, 19015083, 1220975, 2661523, 8984580, 9772687, 182768, 5690675, 20197926, 18207343, 1280169, 5782058, 15904262, 14746034, 593329, 7939531, 1135757, 3293461, 665089301273010327664968, 821450610745125345697545190757954] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item91 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 30, 7⟩, verify_sound 22 ⟨3, 8, 30, 7⟩ [14723, 2545, 15659, 329775, 279559, 567342, 702660, 104006, 295364, 239619, 213333, 10132654, 14097800, 8009257, 20458666, 15944804, 17238415, 12195853, 2724262, 8594594, 22620450, 16420199, 18186739, 10964228, 16797316, 3642794, 15270536, 18490787, 17380967, 1611024, 12128307, 1491624, 21079440, 18514002, 1225254, 19288135, 18929000, 12945845, 10883430, 5899667, 8505999, 5373134128, 10562659354047539515313626977484] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item92 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 29, 12⟩, verify_sound 22 ⟨3, 8, 29, 12⟩ [22030, 233, 14755, 428264, 277510, 528486, 573067, 493173, 544234, 167527, 40422, 18267443, 11774630, 4608170, 18001313, 14274674, 20133512, 6867252, 3648522, 14749898, 9963875, 466032, 18172992, 10016165, 21536942, 9481476, 4798765, 12782145, 1213092, 19249300, 1124949, 1711662, 146952, 12698693, 12918857, 22300684, 7876693, 4442291, 13189491, 5454223, 469089375972756528, 705107513900855124446278181922148] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item93 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 28, 17⟩, verify_sound 22 ⟨3, 8, 28, 17⟩ [18485, 9378, 4339, 369668, 468084, 504354, 445454, 605355, 463882, 269644, 105077, 19137060, 3674433, 5589197, 1562157, 21117152, 80550, 21203215, 21508139, 11931234, 13976772, 16976295, 16788677, 10001446, 4587631, 21284970, 20267281, 5654947, 14292527, 10135812, 17247777, 16097904, 19408352, 8036559, 14321993, 20318245, 1685908, 9062849, 3527847, 13927889513174900089687309, 46467839667572819631218640657801] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item94 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 0, 36, 6⟩, verify_sound 22 ⟨4, 0, 36, 6⟩ [6625, 11405, 21897, 8429, 1739946, 17465837, 15320456, 7709258, 13976001, 18174464, 10559061, 8504772, 331268, 9012305, 5646539, 18206223, 17870325, 5804690, 1283075, 4303948, 15813930, 6921864, 12815950, 17086792, 644168, 13247558, 8900789, 16950694, 7883305, 21442113, 9810543, 5708947, 21051825, 13182000, 6895278, 6984165, 20985443, 15839239, 301186, 5280322, 457539779, 305766985221356202430807332176245] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item95 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 0, 35, 11⟩, verify_sound 22 ⟨4, 0, 35, 11⟩ [6826, 12491, 1417, 5618, 13738533, 14107266, 16991667, 8394099, 9441938, 8033570, 8798322, 8857231, 5347824, 22554636, 9783812, 8429157, 14890219, 9933365, 13960388, 2103468, 15270533, 20491701, 11810293, 3655116, 19275202, 20586818, 4310603, 7648271, 7505571, 1529421, 13215860, 535637, 15309060, 19940993, 12195919, 1156708, 19007751, 18059596, 18161153, 16926441789733514, 423538258548471926504243201360965] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item96 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 0, 34, 16⟩, verify_sound 22 ⟨4, 0, 34, 16⟩ [15440, 371, 204, 11525, 7444947, 9948554, 19999779, 11141298, 18892015, 2663662, 16824972, 15386026, 6362225, 13945285, 9637996, 6464520, 7781548, 14978733, 17384500, 14270657, 3655058, 16798983, 21084306, 20088036, 1126888, 8032756, 10538536, 20204198, 4280736, 11175057, 17109397, 7418987, 13848848, 18486795, 11129122, 11833778, 16103434, 2363765, 566804404538325195763073, 471744415041874771535837556846861] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item97 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 1, 35, 7⟩, verify_sound 22 ⟨4, 1, 35, 7⟩ [19657, 6605, 14388, 17708, 401459, 18485646, 13711489, 4635723, 3507400, 165412, 3388940, 15869045, 3724512, 16107078, 86182, 3642634, 2280458, 9929362, 9083443, 20057136, 12668239, 19219944, 14915241, 22102286, 17447986, 17025445, 14006387, 14320010, 7709730, 7479305, 22663489, 22355442, 2690244, 11013766, 12959762, 15314608, 366125, 21405932, 18099847, 9613506, 5714219598, 668813253435638497109178517211494] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item98 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 1, 34, 12⟩, verify_sound 22 ⟨4, 1, 34, 12⟩ [2580, 6499, 18536, 12617, 280142, 2737600, 10560885, 4837713, 21529260, 6947233, 3671625, 5285539, 12865986, 14134670, 22158861, 4275406, 1445012, 4509024, 22592848, 12128525, 9635887, 4719206, 14925057, 11781556, 10720264, 10687972, 243026, 4244685, 17938786, 19107471, 20316455, 19965955, 9906285, 7618773, 19056006, 8572322, 20625584, 5655051, 16422192, 406009382113528481, 451779354649514319730348959977777] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item99 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 1, 33, 17⟩, verify_sound 22 ⟨4, 1, 33, 17⟩ [18058, 14348, 4718, 16596, 48203, 19137612, 1234125, 15349233, 15990924, 10786165, 10946099, 9648396, 510641, 13272273, 2629038, 333204, 18926960, 10593644, 12141664, 15963347, 1288276, 316947, 6573291, 4490566, 4896945, 610406, 8004004, 4308148, 14159953, 16420457, 2532903, 5326952, 13742290, 22289698, 12046957, 16883278, 10628368, 5779680, 23054742489964912695227413, 346529495072969953489632486479274] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item100 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 2, 34, 8⟩, verify_sound 22 ⟨4, 2, 34, 8⟩ [7313, 564, 20712, 2570, 179251, 706152, 21173362, 16373184, 6924401, 4495424, 5324329, 6686258, 2378145, 3519792, 10761732, 10737070, 2786610, 10990770, 7702657, 22201606, 11994216, 21379329, 20288962, 13112370, 6837539, 5917804, 10919313, 16264332, 539275, 16394635, 20233892, 3643812, 10504550, 14266676, 3154439, 2757065, 12226001, 2523751, 17371329, 9667242, 172210244039, 303137058868376686868400440423090] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item101 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 2, 33, 13⟩, verify_sound 22 ⟨4, 2, 33, 13⟩ [5327, 15009, 8834, 5201, 700754, 662827, 1332226, 3163492, 15014277, 20319828, 22660199, 13959397, 184624, 22522513, 198189, 19025387, 7977165, 2464429, 6554100, 1353868, 17139123, 14174286, 16158928, 11051489, 20123113, 18133255, 22202594, 6366801, 1195248, 21401100, 10136974, 14819504, 7720012, 9450061, 14787732, 3427499, 8749646, 11012245, 1288307, 20104227756711420495, 63631553826774011963615641685012] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item102 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 3, 33, 9⟩, verify_sound 22 ⟨4, 3, 33, 9⟩ [5203, 116, 13314, 18479, 532916, 410728, 661986, 9983168, 4784692, 10009157, 8433973, 17873269, 2310577, 14785890, 10553005, 4769987, 14090857, 9480594, 1412516, 1233267, 16956050, 7879982, 4698464, 7519922, 4268236, 13107363, 10730601, 21304999, 16160000, 8900106, 22162634, 16107626, 18461735, 8869479, 13239413, 10633585, 11800781, 9671284, 17246786, 15078611, 9461820368081, 854881064109409395201549457804608] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item103 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 3, 32, 14⟩, verify_sound 22 ⟨4, 3, 32, 14⟩ [3109, 7853, 19490, 17458, 441712, 599235, 463234, 21450121, 15847077, 10133930, 4464207, 15815873, 5702228, 16435712, 5577201, 15380003, 6367693, 340552, 19055206, 13764787, 435746, 21601679, 102987, 6462766, 5612672, 21185991, 12791392, 3850696, 4234739, 13254913, 665745, 13281832, 3391572, 2408491, 14236003, 10753313, 17112428, 9061794, 13996673, 794799012954380730596, 653220772924920404112183840637124] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item104 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 4, 34, 0⟩, verify_sound 22 ⟨4, 4, 34, 0⟩ [4655, 6468, 13589, 15528, 12903, 565771, 218735, 13898, 17844500, 19437963, 20041739, 21578349, 9971947, 11637157, 11747759, 20260320, 1160659, 13242959, 13174293, 9552354, 15075590, 4265417, 14192074, 1449602, 15827073, 8769728, 15209794, 13863494, 18121386, 8030213, 17180276, 9017006, 22579625, 8493668, 5814412, 11142412, 16435303, 19170855, 21437733, 7866721, 6458689, 1741166, 654395317563458483028029221292480] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item105 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 4, 32, 10⟩, verify_sound 22 ⟨4, 4, 32, 10⟩ [1638, 4611, 521, 20721, 459395, 110226, 74099, 476236, 435368, 631855, 22663555, 16274723, 20064656, 16365099, 3724333, 18139368, 1127633, 4573388, 19353642, 2793972, 22518866, 6764176, 14237877, 3151498, 16163217, 1283688, 5679331, 13281843, 5609794, 5292298, 15049928, 7479884, 15310197, 12620325, 9514404, 2309696, 145927, 10796112, 19011681, 14850058, 438864370193419, 821580357253332982328265199915686] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item106 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 4, 31, 15⟩, verify_sound 22 ⟨4, 4, 31, 15⟩ [19717, 18773, 10530, 18883, 497959, 529069, 578848, 659662, 9871763, 20617379, 16961955, 12043923, 12191783, 18271234, 5676625, 13846884, 5833068, 3419317, 21283976, 8724128, 12931078, 9616428, 16338979, 18233670, 6918443, 396846, 10524751, 250378, 15108720, 14958643, 9977266, 8884674, 16847084, 1219659, 13241359, 7603331, 6401704, 17873066, 13288002, 20779681206830269715915, 853658081347947940742688447529122] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item107 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 5, 32, 6⟩, verify_sound 22 ⟨4, 5, 32, 6⟩ [4496, 21105, 6765, 6600, 638632, 182608, 212044, 45552, 342371, 199023, 22381200, 4230542, 12959945, 3683497, 15775076, 22456966, 459858, 12161041, 4265354, 19244360, 7352865, 16339018, 21406798, 4308205, 22028842, 21386529, 7618187, 14191214, 9946791, 6443185, 19928391, 19106049, 444880, 3742056, 16864402, 7753008, 7438638, 5705255, 1216117, 6335077, 22131973, 323228210, 497576433641222172030304935000754] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item108 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 5, 31, 11⟩, verify_sound 22 ⟨4, 5, 31, 11⟩ [13895, 20742, 10916, 21093, 479467, 365088, 344303, 103724, 2670, 13181040, 6309937, 13747269, 8455278, 22450402, 11810245, 6600835, 7382387, 7635333, 22300259, 16163908, 7607630, 8898192, 20982339, 22318565, 12073164, 8783364, 22233696, 13090823, 2704717, 1412435, 8044618, 21112306, 13154356, 6372973, 19411973, 19577220, 1386088, 21354025, 15732774, 12917090, 22994260268894575, 661176449279092522273898733605061] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item109 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 5, 30, 16⟩, verify_sound 22 ⟨4, 5, 30, 16⟩ [13651, 19572, 13446, 5632, 120295, 307397, 99760, 133479, 393857, 6365710, 509347, 14684426, 22598162, 6669353, 4599060, 15106667, 2273514, 14788645, 10007021, 12078258, 19190964, 15094786, 7876928, 13911285, 19211340, 14224647, 22298177, 7807554, 7984596, 21473826, 5689635, 4298770, 9803251, 7651521, 15933488, 4229742, 12028420, 4528691, 4893809, 477366547138971637732563, 819624221301005915461193072465418] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item110 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 31, 7⟩, verify_sound 22 ⟨4, 6, 31, 7⟩ [10345, 20965, 7435, 7680, 279695, 342383, 432643, 624048, 349800, 316529, 22038670, 22548709, 3614278, 7741906, 5673318, 10552420, 21312011, 2313696, 7788106, 661548, 14223528, 7834803, 17872973, 5768684, 20223331, 13226025, 12665158, 12171477, 2765359, 2377905, 8520931, 15077008, 12136578, 10921201, 17837109, 20369698, 20251808, 17060402, 11833553, 8403189, 16023701, 19836974548, 373008127037252502234566333150704] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item111 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 30, 12⟩, verify_sound 22 ⟨4, 6, 30, 12⟩ [22052, 11442, 17866, 7566, 611846, 447777, 84115, 340996, 688769, 430379, 2239937, 21091562, 1183122, 4410824, 17078914, 7486865, 18889928, 6668881, 16402545, 12622165, 12913908, 21237029, 9909452, 16788749, 12172337, 14191079, 19207695, 10769481, 12847568, 111795, 20480468, 22520037, 6299214, 2490669, 165384, 19967050, 5356849, 5442600, 7411091, 22659723, 159995692565581108, 146118566776437364163914340085904] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item112 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 29, 17⟩, verify_sound 22 ⟨4, 6, 29, 17⟩ [2501, 7476, 13353, 5224, 675246, 328966, 171434, 363554, 638165, 509059, 18142342, 22387854, 11843857, 21383204, 17866260, 2696208, 6960238, 13807842, 4806059, 9570704, 603621, 336259, 17153606, 15991216, 7809331, 477423, 3362346, 8832180, 15814165, 22286949, 19971722, 12632657, 22058499, 22413858, 19206539, 22031623, 1428486, 2755878, 12918318, 14865200643563620771416230, 865188929370640045037822505131121] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item113 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 7, 30, 8⟩, verify_sound 22 ⟨4, 7, 30, 8⟩ [21063, 15443, 15563, 1451, 311437, 632928, 133772, 643273, 666287, 8263, 167565, 15346705, 6725744, 11698755, 3546793, 13866641, 16857103, 1674724, 1234545, 12059857, 18950596, 12893765, 4441161, 8567027, 10724816, 12924006, 15369864, 19202353, 5308851, 4557475, 8992277, 9816266, 1321519, 1154412, 16947820, 18005252, 4207157, 4858922, 14091503, 8932811, 19568716, 500901261574, 504665144690846934082767898842447] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item114 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 7, 29, 13⟩, verify_sound 22 ⟨4, 7, 29, 13⟩ [13842, 15725, 18725, 10625, 379989, 267918, 407570, 666086, 330310, 370214, 264227, 15210897, 20265377, 5314671, 6735529, 22432874, 2526863, 16954984, 6439989, 13082036, 2247696, 14790209, 4233219, 17993002, 500037, 147764, 12590404, 17891623, 13128232, 7979045, 4464075, 16372848, 6572595, 7945506, 10499762, 12761225, 22262117, 11780768, 11582612, 14766357, 8792446530094736804, 834299148862097282772517116123315] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item115 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 8, 29, 9⟩, verify_sound 22 ⟨4, 8, 29, 9⟩ [1702, 4675, 9581, 16430, 379215, 363764, 153191, 229455, 243786, 200362, 275040, 53331, 9583023, 12883623, 13187361, 205324, 13646954, 22418441, 6859147, 3412625, 20402765, 3167668, 6474864, 1231121, 15045141, 7769264, 10064276, 20426964, 11149680, 17957235, 1289391, 7419141, 526386, 15927976, 7604529, 13816304, 1195563, 1325066, 18287922, 5574737, 19580326, 6917699733902, 416549662559304084181981154609326] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item116 : {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  ⟨⟨4, 8, 28, 14⟩, verify_sound 22 ⟨4, 8, 28, 14⟩ [5390, 10485, 7214, 13382, 347409, 9258, 414825, 243337, 147018, 444714, 377893, 104593, 6784526, 12685778, 21205416, 22321711, 12831377, 17220628, 10059854, 17903173, 11144805, 10700944, 4869557, 22388208, 113008, 6299760, 20494736, 7513571, 10597868, 16396640, 6958579, 22644366, 8597525, 7354978, 8442948, 1474722, 22222354, 12847589, 9806402, 4238956, 592971214139321396361, 450729194539400107138555563814950] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 22 (shape 22 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11, item12, item13, item14, item15, item16, item17, item18, item19, item20, item21, item22, item23, item24, item25, item26, item27, item28, item29, item30, item31, item32, item33, item34, item35, item36, item37, item38, item39, item40, item41, item42, item43, item44, item45, item46, item47, item48, item49, item50, item51, item52, item53, item54, item55, item56, item57, item58, item59, item60, item61, item62, item63, item64, item65, item66, item67, item68, item69, item70, item71, item72, item73, item74, item75, item76, item77, item78, item79, item80, item81, item82, item83, item84, item85, item86, item87, item88, item89, item90, item91, item92, item93, item94, item95, item96, item97, item98, item99, item100, item101, item102, item103, item104, item105, item106, item107, item108, item109, item110, item111, item112, item113, item114, item115, item116]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 22 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 22) : Realizes 22 (shape 22 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order22

namespace BHP.SmallishVerifier.Order24

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 45, 7⟩, verify_sound 24 ⟨0, 2, 45, 7⟩ [170626, 559300, 17543620, 7975489, 20240865, 18526915, 2366575, 10966113, 14783078, 14324448, 9078403, 16819622, 6666851, 8568390, 16005845, 11207285, 23138897, 16064241, 5251508, 138708, 12862500, 4534761, 24463461, 18498119, 3522185, 2854288, 6996140, 17083776, 10035559, 468175, 7350384, 5855498, 21374699, 5495137, 20289066, 6294103, 1124877, 15290992, 18203123, 23499027, 14406739, 382121, 23125268, 21312983, 8028749, 13149255, 5684374, 1545975334, 427941537018070586469359374740767430] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 44, 12⟩, verify_sound 24 ⟨0, 2, 44, 12⟩ [561601, 365796, 23472553, 8466080, 245252, 9028020, 3874420, 8491333, 24302740, 9902635, 7635681, 24434124, 13150895, 2530032, 14853712, 4464178, 5284579, 2103969, 16484744, 17124007, 20984102, 23088324, 4638882, 10727459, 3622982, 15351217, 8815190, 5683910, 15017472, 23250530, 6638642, 3513993, 500779, 21355842, 20619781, 23564688, 22752887, 8991078, 20337743, 5914991, 21017708, 1260656, 4965491, 22586989, 14928232, 1787370, 88637600507742865, 647390883035602327687260773331051649] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 43, 17⟩, verify_sound 24 ⟨0, 2, 43, 17⟩ [558581, 6700, 23256519, 20228199, 13932078, 24564198, 8830251, 12693028, 3284335, 2821647, 11099810, 21518664, 20985412, 4528437, 8395955, 11965650, 24258248, 20009295, 17471116, 22268550, 21431510, 16781735, 19366352, 12794229, 3616845, 22044289, 24511561, 9457330, 6654115, 9481873, 5643534, 23658830, 20581966, 19149521, 23071172, 18064503, 19287553, 16286070, 4574945, 6733892, 8885766, 11111685, 1393736, 22120045, 10717936, 6098405632455320049000171, 147034091990709302697717207576692896] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 44, 8⟩, verify_sound 24 ⟨0, 3, 44, 8⟩ [593068, 199028, 735436, 8030478, 18104037, 368745, 10962572, 10066192, 19205877, 11700777, 7653536, 8981127, 24515271, 3386800, 14854772, 11144320, 6327840, 4234633, 4695698, 13968070, 24545760, 20189697, 20645932, 9045293, 17880428, 7513297, 5979376, 4638278, 2645260, 1545418, 605584, 6800759, 10624073, 2448531, 11590051, 20035671, 11687120, 21416400, 21714016, 19931309, 23645426, 470509, 22560357, 9900695, 18170485, 15435189, 3659094, 482726314668, 48859462411558606040866285165422248] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 43, 13⟩, verify_sound 24 ⟨0, 3, 43, 13⟩ [206853, 494116, 644652, 13740558, 13828405, 15937184, 20594256, 9151683, 10017364, 11935342, 18159107, 24777037, 12294663, 2283671, 441718, 23135502, 22363299, 7604749, 6862466, 17869966, 11980104, 1295638, 7354482, 17058868, 7646388, 14723718, 18601138, 12157492, 8604813, 1356983, 19344070, 3918921, 19251605, 17546870, 4412897, 13082280, 11622083, 19282568, 10719532, 2228967, 21085440, 9965957, 12632066, 18929090, 9901302, 19008896, 15028060658229553458, 720435287615148092272535829298560307] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 42, 18⟩, verify_sound 24 ⟨0, 3, 42, 18⟩ [700013, 334540, 470058, 13153317, 13976623, 7744802, 22289974, 1157424, 7356906, 12046592, 11620534, 15980128, 17375943, 23674125, 13744262, 4545984, 19958282, 2696844, 12893301, 20231528, 2247918, 18452200, 5555296, 2856405, 16917960, 23140948, 16501829, 24413835, 19354115, 4233781, 21078231, 15239180, 3320486, 18485483, 24256850, 16433510, 8106245, 14293605, 11222560, 23108713, 14161476, 663125, 1529996, 24543809, 14889491, 823505987700673855552065893, 30709155590837668294557339132310761] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 43, 9⟩, verify_sound 24 ⟨0, 4, 43, 9⟩ [269803, 102607, 362054, 606434, 23124995, 14265463, 19025614, 13679119, 11676265, 3715730, 12136461, 22437098, 5823055, 23381638, 16923235, 10950740, 14947991, 7734772, 23086695, 9982069, 22785477, 19060864, 10598066, 22108678, 15083540, 17056832, 14090469, 14762407, 20680992, 9540980, 18429230, 22285711, 24453135, 21599638, 11613462, 20004134, 1393331, 4283681, 8437943, 2438341, 11766837, 5293385, 18321803, 8798831, 1299604, 19143207, 6313527, 14439756994902, 636259645740365868401521777361140406] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 42, 14⟩, verify_sound 24 ⟨0, 4, 42, 14⟩ [89771, 560484, 41526, 341269, 21386758, 9025911, 23149076, 6703619, 11817551, 8854892, 20089409, 8508967, 22033703, 7843874, 2112849, 12200566, 15411277, 11705073, 2243888, 14179555, 12657174, 10682839, 16265780, 8070765, 6902867, 14831788, 1526191, 4587847, 18294400, 19006987, 5692073, 3784887, 1742086, 627115, 1381399, 13229703, 20432308, 1350339, 7984272, 13669830, 9768578, 8523146, 8886834, 23077999, 19192960, 5839875, 337451896063204207665, 937349818328635776550274848174456840] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 41, 19⟩, verify_sound 24 ⟨0, 4, 41, 19⟩ [251627, 515525, 242767, 476658, 11143336, 13842775, 9442993, 15420583, 13686859, 6917508, 3638952, 10690578, 4636256, 21154182, 7647274, 24687938, 10212043, 19647811, 17900694, 3168932, 7743798, 12206131, 18221266, 4864523, 3185321, 4752851, 382287, 20585513, 8433203, 8754385, 22619789, 9940069, 7975184, 3674613, 18003527, 673922, 20465698, 11215264, 24522176, 23569136, 4661495, 408240, 2329808, 17078989, 13242085, 6597115857688342436681700752, 518593492400194433138441777081713846] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 44, 0⟩, verify_sound 24 ⟨0, 5, 44, 0⟩ [593577, 85670, 209463, 726087, 758093, 10015178, 6930691, 6472068, 17498721, 14006351, 6848976, 11943445, 9914444, 1546247, 16386309, 3586791, 9493581, 8985046, 17971894, 13273639, 10998914, 4467785, 20067337, 11851856, 5624045, 12588371, 12045540, 13893776, 4686177, 17440810, 12701230, 3877463, 1157782, 534162, 9100682, 6594221, 6013033, 24466452, 7524463, 16493681, 21399108, 23480678, 5355795, 23579179, 14190227, 8586417, 10724064, 7953006, 1755308, 235653974198992819232035118024493102] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 42, 10⟩, verify_sound 24 ⟨0, 5, 42, 10⟩ [726410, 378348, 623943, 307853, 366164, 20010415, 10604580, 9581250, 20578743, 15962213, 9046606, 3167447, 8765581, 12167831, 2492078, 6661160, 10073330, 1118418, 9901319, 24660072, 1299761, 16895701, 529615, 14102546, 15220299, 23442976, 4825620, 5561389, 24283503, 11011526, 24461009, 7900468, 21135654, 8530998, 18035438, 9088010, 18503909, 23595570, 7022050, 13961456, 15834504, 3555942, 20384805, 22431058, 6720224, 4773198, 4214447, 129438041775574, 427723118599229804346978010499060389] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 41, 15⟩, verify_sound 24 ⟨0, 5, 41, 15⟩ [165900, 444129, 328036, 600781, 105193, 2470512, 7505043, 19639950, 23148723, 20234563, 6596833, 7716432, 1513999, 23282947, 21111152, 20133096, 13308114, 13949155, 14177451, 11149361, 8410614, 9488524, 5981325, 19169387, 23447137, 17174085, 22630473, 2720247, 17928210, 15997009, 14799466, 15972713, 5745030, 15209203, 21388529, 22794283, 8739856, 2438828, 15082148, 24298952, 2523381, 739572, 22065635, 14112367, 21283845, 2595137, 26755432475487121841454, 422244893571709806021027658094326325] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item12 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 42, 6⟩, verify_sound 24 ⟨0, 6, 42, 6⟩ [700418, 559717, 298647, 218132, 341609, 689650, 5744897, 10492086, 2567590, 16141783, 7812783, 9490581, 12945680, 5646787, 7741910, 23138505, 16993603, 18160068, 7452405, 16029410, 115973, 242739, 4489495, 1288722, 20629128, 24322163, 15378516, 9981170, 7031939, 23182880, 3543275, 21510550, 3190514, 4637750, 23762386, 18878804, 434423, 6867265, 2508944, 18133047, 23616913, 7520756, 11712021, 11749647, 7411337, 11801075, 18202670, 2698893, 11843279, 167544667406800377017597020734137035] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item13 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 41, 11⟩, verify_sound 24 ⟨0, 6, 41, 11⟩ [315984, 725740, 443440, 602660, 402535, 318065, 15354934, 15764010, 11786739, 183754, 6689027, 10917388, 16989568, 8000969, 694934, 3658144, 19050593, 21059144, 22785095, 19222914, 636395, 13948018, 24774312, 24674793, 19606187, 7774743, 15880194, 9525510, 24716422, 22592787, 5549590, 3774510, 17274228, 18190862, 18099410, 7604385, 17934855, 4217901, 22427862, 3520589, 14919829, 14405003, 233512, 17998150, 10652819, 23190989, 1378921, 17155061656868023, 509418178306258108504922835514874209] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item14 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 40, 16⟩, verify_sound 24 ⟨0, 6, 40, 16⟩ [566455, 644586, 50189, 217325, 635405, 436427, 24220204, 4459542, 10030448, 12598644, 4638034, 3383621, 4819264, 6470167, 19126886, 1190343, 15323398, 12782226, 23774701, 4665844, 12885163, 12224228, 1136755, 7865523, 23727393, 1329588, 14395701, 24787215, 5777644, 10109062, 24721493, 22253955, 18437381, 700498, 17274566, 18104340, 15960614, 370382, 19603841, 20684136, 1267011, 9919565, 638089, 20449649, 23563723, 13797384, 799287371479202574896686, 715246633645623874118590515608430998] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item15 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 41, 7⟩, verify_sound 24 ⟨0, 7, 41, 7⟩ [765315, 211338, 10786, 532821, 688772, 467050, 316516, 24546660, 16011975, 23670377, 13639215, 570563, 5487299, 6921366, 18242017, 15751490, 24136243, 9846103, 1686668, 11837110, 17939659, 2512493, 21481569, 19207241, 16824740, 12800072, 1483305, 20387412, 1819109, 9015339, 22184459, 5439895, 21498455, 14371851, 20100746, 23141025, 2465294, 14978699, 14795332, 9766149, 7047848, 10634416, 17412278, 6829281, 18032117, 7951831, 19353901, 8639031, 7587504716, 724337470081782397801583454902751510] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item16 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 40, 12⟩, verify_sound 24 ⟨0, 7, 40, 12⟩ [672430, 219627, 772645, 186081, 7255, 40271, 316461, 5586950, 2295140, 15211680, 10177808, 18294856, 4968630, 6408460, 19046724, 22158731, 19402210, 12194211, 15936032, 13977622, 10520739, 21714033, 13113481, 5680844, 12591793, 11804400, 7724373, 87627, 348260, 8848943, 315779, 12733906, 14759171, 16171091, 22446694, 17505573, 11225395, 5708435, 3881331, 4240110, 21257767, 11843970, 14197863, 16047728, 20627181, 6555345, 19119745, 91355555378181716, 46373926087503568748094322396307600] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item17 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 39, 17⟩, verify_sound 24 ⟨0, 7, 39, 17⟩ [598032, 113040, 765417, 735368, 17847, 705133, 119985, 21223555, 12631575, 11820615, 9575744, 14867944, 2537808, 12589572, 18068047, 6561194, 19012293, 5654144, 10584532, 12147246, 12705382, 6671410, 711181, 16157733, 2757937, 9542826, 15838727, 20659537, 12235401, 15273153, 22061481, 3429989, 19945774, 20003556, 17041646, 6998095, 23140897, 6605221, 20325428, 1421386, 16419123, 21704100, 10618294, 24783879, 11246216, 2246327, 22415972956436788222973056, 800332516212952389343853338887008963] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item18 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 8, 40, 8⟩, verify_sound 24 ⟨0, 8, 40, 8⟩ [244782, 431588, 635331, 348208, 36364, 695654, 165110, 167047, 8018121, 23771725, 14392336, 11554497, 13947240, 5855241, 5875063, 15127603, 20461845, 185842, 8928324, 7066148, 9916578, 22567972, 7689779, 17096068, 6902864, 2822888, 84623, 16140835, 12863210, 13721155, 10912425, 773489, 20134639, 12267534, 10558865, 13258150, 17867894, 11614765, 4675923, 17446130, 8587653, 3550346, 7444808, 16056966, 3845704, 10174641, 9047407, 6342981, 276037084288, 560373309657153482085191780924569921] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item19 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 8, 39, 13⟩, verify_sound 24 ⟨0, 8, 39, 13⟩ [154785, 673224, 263249, 768720, 201170, 639169, 220527, 22635, 2314279, 1417900, 8595692, 5580431, 20365590, 9473423, 11943982, 2510958, 4622921, 18209171, 6984288, 23767060, 18336161, 13751911, 10965506, 2605751, 5771906, 10927777, 15307783, 12901478, 2409643, 9965127, 20690467, 13839662, 20199083, 18162407, 14896773, 13636086, 9002528, 4575564, 14011045, 3462372, 7832308, 23315012, 16780778, 19273014, 4772866, 19205381, 7604933, 18134422528645857857, 108358944996410266850864440773296597] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item20 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 8, 38, 18⟩, verify_sound 24 ⟨0, 8, 38, 18⟩ [154956, 773397, 50319, 65873, 49161, 86726, 432529, 138531, 13916738, 22457427, 20022624, 13187240, 7361616, 8720976, 23074357, 20495462, 11654665, 4630624, 16429093, 21240946, 14933365, 10653089, 11158640, 1128790, 19572205, 23633328, 21206403, 20298764, 16384744, 17532556, 22260325, 17292459, 24416972, 7935052, 23701071, 4888834, 4575681, 600369, 8075521, 17420454, 18585614, 20068559, 12130440, 23518665, 7976226, 14293358, 643495263894338978267573646, 310738183418842085031605381121904331] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item21 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 9, 39, 9⟩, verify_sound 24 ⟨0, 9, 39, 9⟩ [534707, 5635, 360676, 121237, 623083, 217719, 694408, 114056, 187819, 14297552, 79398, 20325551, 23253737, 20272593, 12670574, 24730242, 15873296, 21214512, 14910999, 12687972, 22580873, 17848395, 8640563, 4893793, 15353987, 13682387, 18423471, 1429894, 12060951, 1226952, 11815401, 3482647, 6604042, 1129706, 22784150, 14366741, 16079206, 5637717, 12821648, 4963380, 13845059, 14235909, 23331471, 17024128, 436812, 5802566, 9522403, 2350126, 11592500824226, 358987728899792676644926404627151279] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item22 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 9, 38, 14⟩, verify_sound 24 ⟨0, 9, 38, 14⟩ [762560, 741392, 530441, 636932, 72243, 185062, 675143, 707744, 108170, 4273259, 9572015, 1125841, 9484677, 5627489, 19574029, 23279786, 7880083, 18537650, 7841810, 7770819, 20196080, 6408271, 4689298, 7741602, 12112353, 20130307, 22452366, 12268551, 17899535, 19092554, 5758518, 18229287, 19254990, 14394702, 19632385, 9899659, 22753480, 4862261, 24172834, 12671221, 1575565, 15352215, 99531, 10042801, 19143856, 10629137, 16007603, 117203515584730668177, 713183614848767689940801200220003432] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item23 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨0, 9, 37, 19⟩, verify_sound 24 ⟨0, 9, 37, 19⟩ [83698, 689735, 607944, 394386, 70254, 85249, 350310, 704819, 179637, 1587461, 7416419, 11054669, 9900267, 12061836, 2479312, 7626240, 13806646, 71381, 1614499, 11647028, 508525, 7974378, 16924268, 15345335, 21732390, 7735565, 9616044, 9681220, 14108966, 13742817, 9951697, 15090694, 16290920, 5657298, 297675, 21311688, 24434829, 3639729, 671459, 349732, 21568101, 23603776, 2760166, 20594929, 24325380, 10673160, 5210942134693668113907492980, 61743827584433833296304164816723667] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item24 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 44, 9⟩, verify_sound 24 ⟨1, 2, 44, 9⟩ [1476, 501393, 337422, 11749699, 11117606, 2759986, 14092299, 16174832, 22436193, 5745966, 2673718, 1323463, 24807825, 630442, 8629999, 12586167, 14947947, 17382497, 13883573, 22303430, 18123368, 24362306, 15798560, 21009719, 20593868, 4310352, 22512720, 3418354, 22135507, 7346915, 1451722, 8460448, 14168662, 15341877, 3772820, 14298657, 8820107, 2278605, 24718464, 449685, 4624079, 8992087, 23545060, 18421060, 23087793, 6816388, 15319698, 9357835505094, 901193809309969525734539617652710475] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item25 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 43, 14⟩, verify_sound 24 ⟨1, 2, 43, 14⟩ [12449, 170549, 111057, 19530946, 18008781, 11063782, 19936741, 16941293, 22152622, 15769703, 4760759, 6835555, 14238346, 14010772, 22338982, 7969358, 9477664, 10657175, 2655350, 11193828, 22559055, 2597011, 23078980, 16821506, 20578801, 11623686, 16896743, 16275724, 9023565, 5619406, 18230518, 13273322, 12586569, 4656457, 13107654, 6434454, 12306005, 3591881, 15057172, 23405217, 2101825, 24220946, 4314864, 6606295, 9867508, 8400167, 866493331560503641427, 8605315324417638261011616992709687] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item26 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 42, 19⟩, verify_sound 24 ⟨1, 2, 42, 19⟩ [2539, 513312, 510413, 16062838, 24188936, 24576658, 4556202, 8424964, 24364651, 13769352, 21206711, 19413187, 23144166, 2631784, 5985427, 15076373, 10173057, 7426537, 11089268, 16975340, 6455829, 10766519, 19564070, 20587727, 19930476, 24168691, 7668432, 11061637, 22122570, 1679845, 23495220, 9853546, 15309201, 21149773, 23115911, 771756, 7738056, 19243554, 17975587, 17534411, 5809584, 2491923, 22449320, 18195599, 3781871, 13234526613838429555927699585, 50772595129368936279978941599100066] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item27 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 45, 0⟩, verify_sound 24 ⟨1, 3, 45, 0⟩ [5391, 11537, 367311, 87365, 22067945, 23446697, 7884849, 13049135, 19276845, 10632279, 19373719, 4659208, 12138759, 8488087, 6721199, 1647810, 13706773, 15751827, 16931142, 11000948, 22659409, 10962632, 19007495, 13937812, 7766483, 15125893, 13962487, 2704531, 23148909, 21375589, 22185350, 5778528, 11582565, 7493313, 9050226, 22404306, 13323377, 1821958, 4507264, 23596423, 10562944, 19539408, 10800146, 6477924, 540215, 22295063, 13802568, 2512340, 14157425, 932150415699702807077598559268658354] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item28 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 43, 10⟩, verify_sound 24 ⟨1, 3, 43, 10⟩ [8723, 637446, 37107, 624781, 22415040, 24265091, 8749239, 6704503, 5526599, 15777861, 12731574, 9556146, 15440996, 21016260, 24795253, 3786305, 23774855, 2701993, 6727759, 8902240, 15730883, 14856198, 8836334, 16061636, 14362763, 9444844, 14227799, 18191990, 16892938, 10099047, 19214895, 17073333, 3519200, 10532945, 1262855, 23351312, 8995466, 18284969, 4787657, 7677650, 12039408, 2870923, 8539430, 13055618, 15062612, 16266326, 24158610, 459228746923761, 404356975120238286570764077381059147] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item29 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 42, 15⟩, verify_sound 24 ⟨1, 3, 42, 15⟩ [21105, 87154, 249890, 99028, 22236535, 16400706, 10040404, 2464204, 14287254, 19442113, 13959699, 22069966, 3791398, 1325571, 22455749, 24256198, 4300083, 9120877, 9601094, 6829554, 12696149, 21727532, 21178990, 15915297, 4240390, 22165745, 2721092, 7626037, 18898314, 1413719, 20682287, 7840261, 11256901, 298244, 7717907, 7938668, 1302028, 22554080, 23663989, 22299791, 10731606, 5652205, 8719526, 21245220, 11964943, 13154315, 7649222506586835031308, 291096261137594822706095550906270925] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item30 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 43, 6⟩, verify_sound 24 ⟨1, 4, 43, 6⟩ [13315, 440426, 558295, 476869, 737773, 12797097, 24710347, 6931114, 18880136, 2434731, 24813796, 18431189, 21339191, 9539634, 383566, 15839370, 6469128, 5358319, 3909108, 8436406, 3183688, 12094089, 7783767, 8397969, 20095431, 10717776, 21024241, 17025460, 19575492, 9481798, 4567060, 1126986, 16097717, 2626963, 23695842, 23279203, 15434246, 3526183, 23409184, 4281389, 7748629, 4480181, 13117044, 5590023, 20201166, 1456790, 14989026, 21170471, 480252427, 819582170071588772501190275622028405] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item31 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 42, 11⟩, verify_sound 24 ⟨1, 4, 42, 11⟩ [11852, 514285, 361555, 18030, 116430, 20692613, 12101303, 12915951, 9452707, 5317678, 13672626, 216114, 4239573, 11634150, 23206629, 4469866, 5545361, 7489248, 13942437, 18262095, 24651368, 4655536, 23343637, 11082241, 15371978, 4215187, 20622607, 18074726, 6456874, 17046208, 2632716, 9801798, 19549711, 11617556, 13059721, 24365524, 14889992, 13313495, 3803820, 10488975, 4807277, 2102646, 8506090, 3690823, 21202660, 8038926, 19576553, 20837237532972290, 802580500823184797136987319175825056] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item32 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 41, 16⟩, verify_sound 24 ⟨1, 4, 41, 16⟩ [17728, 98543, 444808, 309389, 405191, 24314578, 11575814, 9540887, 11609328, 10014090, 18024950, 21415383, 22582913, 22142285, 4959464, 16122533, 18207820, 4902162, 24828162, 15378122, 9608929, 1133764, 5623910, 7388738, 21387687, 12125358, 19978442, 5579216, 4427092, 17976786, 19947043, 21266703, 369282, 7950869, 23700995, 1626830, 13748737, 22615663, 13846542, 2283658, 445807, 10990672, 13111651, 14886028, 13277673, 16783085, 52176728756103342540010, 474016059177111043902021805028321865] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item33 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 42, 7⟩, verify_sound 24 ⟨1, 5, 42, 7⟩ [2323, 412180, 623697, 432196, 645610, 524776, 24786628, 12691030, 17026052, 19217060, 22130095, 4575411, 12113427, 18034856, 18592047, 3801482, 2275636, 24352235, 17205647, 19113509, 2838741, 21247425, 11935746, 3192499, 23400913, 16495956, 24315250, 710695, 7624078, 20417676, 8993995, 22195498, 11552071, 4441128, 14786231, 1200690, 6838538, 6770098, 1346071, 5678694, 3735877, 2349239, 17178081, 24416803, 10161568, 8608110, 2448398, 114982, 22100874766, 819413394158975475708449711628793076] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item34 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 41, 12⟩, verify_sound 24 ⟨1, 5, 41, 12⟩ [20835, 71373, 503360, 632244, 153968, 735911, 23287347, 22159475, 14857456, 22449708, 1573250, 575971, 13110571, 14147214, 4542743, 3193158, 5777908, 15934924, 2311346, 9077994, 19319950, 4791700, 20416872, 22316656, 17090822, 17451720, 1779826, 13843040, 8838370, 14702307, 18190358, 24202432, 16470101, 12727351, 14196778, 14930231, 17388662, 9520352, 23138508, 20283735, 20976993, 4433233, 8783407, 13216421, 6659173, 9583845, 6330098, 422820918134805774, 168072352779678062822244936616069507] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item35 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 40, 17⟩, verify_sound 24 ⟨1, 5, 40, 17⟩ [21519, 543054, 708247, 690221, 729255, 214100, 12734793, 20039690, 17980438, 18430090, 12962222, 10899725, 7428269, 1816808, 14390854, 13164150, 14959654, 17447030, 23665807, 9508375, 183810, 1709270, 20000943, 8897707, 9000644, 2691754, 2302071, 16043274, 10039918, 1234435, 12232243, 7053996, 376227, 13763952, 15936948, 7352437, 7691664, 3812486, 9969668, 1290738, 15044065, 7702993, 6642099, 23724457, 6817056, 18490595, 1935855587530536719291861, 778021111227195576111937534464376052] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item36 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 41, 8⟩, verify_sound 24 ⟨1, 6, 41, 8⟩ [17708, 478633, 721483, 167408, 764308, 698382, 79923, 19022934, 2154150, 23533699, 21171569, 20654639, 539042, 6332560, 2710768, 4442422, 3737013, 5659156, 4267424, 2793067, 3185683, 14297392, 108744, 22577362, 16418439, 7621925, 1359184, 23111759, 510213, 19268272, 5806797, 9157263, 7058917, 20982931, 5293483, 24620236, 5843575, 8078441, 3582092, 2398821, 15016498, 17540460, 2862764, 13047475, 21124374, 8789360, 18582766, 4509965, 112143598964, 715651776563819487410817121532710419] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item37 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 40, 13⟩, verify_sound 24 ⟨1, 6, 40, 13⟩ [13678, 153810, 660078, 397766, 396501, 183543, 299063, 14144970, 14324080, 3612823, 17831332, 10700453, 13866278, 22329896, 3718192, 24805775, 5771755, 19455617, 16351432, 9836182, 14289586, 9120325, 3811365, 7457258, 12208588, 4304614, 337124, 20305239, 3192854, 11050338, 6803713, 20323348, 12847158, 14928592, 8400176, 12668321, 20237040, 21375239, 5456118, 20627459, 16036944, 3426826, 768073, 23562443, 17891766, 19252386, 18490419, 19659601173985037036, 292523980394430576900412014649256066] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item38 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 39, 18⟩, verify_sound 24 ⟨1, 6, 39, 18⟩ [6894, 243776, 78317, 175842, 575883, 468212, 592118, 16386614, 22234544, 12750534, 10986866, 11616900, 10786945, 20057356, 9591156, 1543187, 23073228, 17831183, 23364339, 12824247, 3915786, 5985902, 1809574, 21403378, 23544065, 4621994, 22580809, 1577637, 18914788, 2133514, 20042001, 462027, 19341318, 7450026, 10697905, 14226766, 16961174, 2302543, 14355104, 24609418, 10771596, 9884913, 20206992, 18482476, 9973235, 14256391, 834771699858381951266872611, 142444791584229552412336417020299276] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item39 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 40, 9⟩, verify_sound 24 ⟨1, 7, 40, 9⟩ [8581, 205424, 48790, 591599, 229488, 666711, 40686, 695648, 13926978, 12652914, 13830314, 18992168, 86320, 9580737, 11213412, 4479573, 11045123, 7623242, 18104707, 14994837, 15283888, 11248847, 22298113, 6856164, 22328035, 4801219, 347855, 13638288, 12045766, 12260919, 11934803, 14189262, 6000659, 16948522, 23220853, 19180710, 166956, 19047527, 24823437, 5941716, 461335, 11820245, 20352369, 3609007, 21307852, 2437679, 1711531, 4773953, 5945893837103, 262258463266788748328705716005372547] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item40 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 39, 14⟩, verify_sound 24 ⟨1, 7, 39, 14⟩ [5165, 306614, 545028, 693640, 548141, 566450, 301744, 86422, 5768463, 20615392, 17928683, 20030007, 17518927, 12593717, 5512227, 364102, 18461772, 23177361, 7897813, 2304737, 16123209, 4248898, 18001286, 11210766, 9128176, 1521199, 14141831, 12695818, 497844, 19631618, 14994615, 8462048, 19339381, 20447540, 12073601, 7447691, 21211654, 2111127, 20393708, 4638995, 7066998, 6728267, 19176948, 166197, 5979214, 4660838, 20645410, 310908679306046213623, 221463197618700335193230888118303431] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item41 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 38, 19⟩, verify_sound 24 ⟨1, 7, 38, 19⟩ [8727, 187752, 51746, 110638, 98647, 533728, 469654, 645638, 15129132, 16503050, 5443143, 24553685, 18525193, 11641540, 19241111, 8010961, 147029, 1222247, 2342598, 21026251, 14944402, 17241647, 7606743, 9654444, 23466498, 1594710, 3324973, 20450542, 20191274, 20038933, 4905251, 11777100, 22195911, 3490197, 17966733, 13895219, 24198534, 9522314, 2799173, 8880850, 6770752, 20424033, 21509489, 19268009, 18599072, 600468, 13707009414182565531608201235, 523940319669459520980569057773542408] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item42 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 8, 41, 0⟩, verify_sound 24 ⟨1, 8, 41, 0⟩ [17484, 202379, 672782, 528596, 133364, 171509, 19116, 54985, 417257, 10135943, 8800555, 18340279, 13752528, 21088457, 20201953, 12236229, 9445090, 15996964, 18006600, 4958856, 20391249, 19339367, 5684823, 8735757, 2431713, 23233904, 16093900, 24226261, 4785578, 10652687, 11030145, 5527890, 18137483, 20153859, 18292833, 532171, 4503079, 4640853, 10065379, 12288077, 14752167, 667861, 6296175, 21563927, 738984, 5656258, 15043969, 22666691, 8473959, 19435990, 881798250039731979570276283752526288] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item43 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 8, 39, 10⟩, verify_sound 24 ⟨1, 8, 39, 10⟩ [6578, 364112, 350695, 99911, 592320, 207307, 725602, 69741, 269028, 22531626, 22232238, 2269867, 4867174, 3908648, 8783089, 22162599, 21442573, 2434568, 74998, 9915078, 18567204, 697510, 3856814, 22620343, 19147372, 6965409, 10918915, 2144496, 665000, 2673132, 17408705, 24517992, 16005728, 21496107, 3876389, 8008196, 4676687, 5685932, 9841668, 6364912, 14134817, 5976180, 16299639, 24496269, 10987105, 24135050, 20594179, 6870195, 61171623997045, 841461021689136914027514738880394914] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item44 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 8, 38, 15⟩, verify_sound 24 ⟨1, 8, 38, 15⟩ [6661, 659670, 86374, 79468, 35507, 429297, 181569, 513413, 475825, 15413803, 12725744, 24678402, 18945772, 24350979, 17938706, 6302988, 24780149, 16069267, 7659088, 20044066, 637321, 535208, 5722418, 17541346, 23235891, 13807311, 7524789, 9062639, 2382404, 1359590, 15129738, 16886824, 6603186, 7387347, 20676714, 437541, 1484879, 18974346, 2840139, 1779985, 23086381, 6984212, 15847974, 4248755, 337362, 15442144, 7803372, 19706211953427573484929, 646511135977432291473684464809390100] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item45 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 9, 39, 6⟩, verify_sound 24 ⟨1, 9, 39, 6⟩ [13024, 145421, 328370, 308498, 243242, 414774, 606287, 756340, 544805, 503306, 7420081, 16309429, 19047633, 22170247, 147569, 14244971, 6622258, 230600, 7055429, 6666356, 7702931, 13840431, 10096917, 23406067, 23252071, 20061585, 16401862, 21150860, 7876942, 15845751, 3365237, 2360832, 17476023, 504115, 21454114, 1680010, 15217746, 23141037, 312020, 11812069, 24384836, 11688403, 9544075, 14099587, 22103086, 1186413, 12747459, 11553489, 23776776, 320085729, 980462391602911953706850347052503605] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item46 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 9, 38, 11⟩, verify_sound 24 ⟨1, 9, 38, 11⟩ [13634, 695341, 72808, 633929, 604438, 727625, 384175, 673814, 245166, 560642, 12246513, 13149543, 19283665, 21732779, 17242413, 14399558, 19418340, 8981655, 22240268, 696489, 8883859, 7901194, 15813299, 2768950, 4702593, 13220514, 8786112, 16388617, 24646898, 16079218, 5672618, 24422860, 11993328, 9050283, 10628296, 23318837, 17040870, 2242181, 24757251, 20104230, 5656622, 535085, 14357554, 3492905, 12783049, 3773089, 23545092, 2140800, 25438495962378595, 131848598450005845741806551878517452] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item47 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨1, 9, 37, 16⟩, verify_sound 24 ⟨1, 9, 37, 16⟩ [4782, 740590, 230038, 175363, 307205, 182387, 754784, 42581, 18786, 410709, 22545994, 15976873, 18559429, 10683763, 7999496, 18072181, 13093008, 18596046, 7737719, 5677620, 16452180, 12265780, 22031848, 2767159, 23213702, 23176722, 12763587, 24584228, 22741419, 3520852, 527561, 2644136, 24785170, 13666926, 9164214, 20682913, 2540591, 11062679, 10560880, 17290477, 15902851, 7385291, 497939, 19269777, 14269574, 7671337, 10994880, 197296478002869572997429, 210577811769584272392609475943577079] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item48 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 44, 6⟩, verify_sound 24 ⟨2, 2, 44, 6⟩ [3094, 17551, 116100, 428544, 8922699, 14168513, 8995914, 5867981, 6696116, 22187286, 18275905, 2303700, 1330411, 9866594, 2866860, 16401095, 14917827, 5743633, 20230196, 6729380, 16929029, 6298966, 17465798, 16122454, 9559077, 15228086, 21573965, 14844402, 18961648, 17124833, 20621335, 374914, 20137665, 264915, 6637163, 15248522, 7054389, 14270831, 23502116, 18484263, 15306996, 8890948, 9080151, 6884741, 22327025, 15799523, 7943436, 24820020, 38515338, 895887086598295773004417809457479821] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item49 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 43, 11⟩, verify_sound 24 ⟨2, 2, 43, 11⟩ [7600, 19509, 396641, 428324, 21412235, 7822537, 19310180, 16994859, 23467046, 13257410, 2859439, 5482511, 5249645, 10527926, 9535893, 6694538, 3801687, 15833162, 13128911, 17906176, 21604790, 19350826, 17273289, 1192168, 19115171, 18546959, 19287557, 3194550, 13641419, 21438567, 17945623, 21514615, 20488847, 4307624, 22192210, 2734432, 24528100, 4396490, 22250564, 18527282, 24450663, 23119184, 11845331, 23534152, 2808880, 7344482, 16097911, 22676441903183589, 465242467651472423447637469920768341] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item50 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 42, 16⟩, verify_sound 24 ⟨2, 2, 42, 16⟩ [6193, 5842, 532804, 152257, 16014578, 20404646, 8605772, 12834822, 20167841, 264436, 24425806, 5606816, 13083988, 14107893, 23439014, 13813012, 4898515, 18207859, 16500753, 21286369, 17280045, 24232554, 9980547, 20593047, 8982817, 16172788, 3606951, 14987777, 15835298, 22567025, 12927040, 14232659, 1288195, 8630005, 23202129, 634057, 23335317, 4671889, 5463113, 21496037, 24248997, 16988171, 5592108, 1398866, 15943780, 12010221, 95968190047754506651974, 853577221722231875787385363138491659] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item51 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 43, 7⟩, verify_sound 24 ⟨2, 3, 43, 7⟩ [24105, 24231, 764296, 595137, 11875, 14099988, 20272397, 8076493, 5934128, 15975785, 7880238, 15310096, 13150723, 19995092, 18549094, 21148107, 20318261, 9773557, 10591373, 24709455, 17905364, 6591216, 231123, 21564791, 15906475, 74359, 17928517, 4401745, 1675342, 9442420, 4214869, 14801493, 7028748, 22217296, 15770188, 13684995, 9874823, 1816747, 24559174, 334927, 8959563, 5492936, 5325207, 11218062, 10076306, 22034710, 4862262, 9474531, 6024092033, 417398526117279549494340583798558196] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item52 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 42, 12⟩, verify_sound 24 ⟨2, 3, 42, 12⟩ [18819, 8370, 300463, 240160, 404520, 3192968, 22123888, 7410179, 18011270, 2471667, 1390672, 14914112, 14342502, 19191255, 12304064, 8619504, 2768245, 6772815, 23482951, 7032226, 7906037, 10489142, 20087948, 21741803, 11087156, 15226930, 18127446, 8409197, 22653228, 3490417, 24230150, 5484578, 23178708, 20419974, 18327819, 13778164, 4960330, 14237870, 2852512, 1619270, 17977621, 6455907, 7788681, 13074736, 18304290, 6296180, 21158928, 773795650343350834, 597131260266951068861621982046244905] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item53 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 41, 17⟩, verify_sound 24 ⟨2, 3, 41, 17⟩ [11941, 13448, 268464, 607721, 767488, 18045541, 3869358, 24660612, 15048020, 6794755, 4807338, 4890145, 10552512, 184813, 21052753, 14820972, 8438071, 12668114, 15211921, 24496229, 23463501, 1716585, 12165366, 566660, 1769591, 2711177, 11033219, 12848757, 3714249, 19108341, 14306759, 24463532, 5505705, 11682432, 1548853, 14962917, 3657131, 2382304, 1492115, 10663382, 10794188, 6639349, 10944737, 6425826, 2858480, 14997666, 25702700959923304021083213, 518136286711954681058066348577820336] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item54 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 42, 8⟩, verify_sound 24 ⟨2, 4, 42, 8⟩ [5173, 22663, 605870, 536803, 727725, 656704, 10903208, 5617987, 8504528, 15969669, 23191072, 20623471, 4544916, 1661232, 19637575, 1675720, 15794536, 6703214, 645167, 16160201, 5849738, 23450865, 22169878, 21408499, 15217779, 24162448, 17281045, 6298659, 16072948, 20095399, 12112976, 2392804, 19552333, 2281932, 17998984, 17897897, 18298212, 19236905, 11063558, 6008294, 9652899, 9817644, 8405159, 4313837, 24399143, 14730742, 24193638, 2733070, 88051063156, 293705276199795795919950764803505902] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item55 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 41, 13⟩, verify_sound 24 ⟨2, 4, 41, 13⟩ [3571, 7241, 8810, 187894, 383063, 471589, 15883789, 14881008, 21083350, 4539638, 692782, 6598770, 12194897, 1316087, 20977777, 6564243, 19378453, 16991905, 2438696, 3422288, 22270702, 16403145, 13796915, 141027, 7453325, 20072494, 13717198, 7714506, 15966337, 1426050, 9801386, 17384741, 24553098, 362885, 13282756, 10668321, 13187297, 22195330, 434540, 16265419, 20451433, 5740595, 6992948, 534743, 19938999, 3492118, 23087852, 20824979674259280487, 434943799294430963524700297680770350] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item56 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 40, 18⟩, verify_sound 24 ⟨2, 4, 40, 18⟩ [23176, 11446, 306215, 636950, 756333, 17764, 4405538, 22184587, 11998639, 10574039, 10900691, 2278098, 7690288, 24485264, 12788867, 14091818, 6298769, 17053845, 13651190, 307343, 23208625, 8982191, 20422229, 8601603, 14911984, 5808375, 24749556, 19628718, 15847461, 16464198, 4639009, 12162160, 19544623, 14798082, 86636, 13906471, 2140748, 11962092, 12622004, 8737079, 23759267, 6413460, 379050, 24677685, 11023913, 1687698, 510263007057389571112677545, 394709895020940944866214963335379350] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item57 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 41, 9⟩, verify_sound 24 ⟨2, 5, 41, 9⟩ [22787, 20524, 702567, 700656, 472586, 306677, 426437, 20648168, 17842281, 8723541, 11777312, 1640458, 5932775, 4270752, 21518639, 14947430, 6931796, 3477937, 12965288, 23449696, 180806, 2595092, 1484994, 13319428, 3771073, 22620452, 17254561, 7022769, 2282216, 7359118, 3916141, 18977521, 18190951, 9689633, 13075822, 5752486, 10080402, 8919410, 7045769, 20286191, 20099829, 3648235, 23256686, 19270070, 14399631, 639276, 8441233, 14294514, 15434384557129, 802701305351102594755418877124972749] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item58 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 40, 14⟩, verify_sound 24 ⟨2, 5, 40, 14⟩ [8803, 22091, 679190, 370230, 734690, 547020, 230576, 8003938, 24578351, 10571174, 14793899, 13243488, 13686804, 2302551, 2505768, 24332809, 2117133, 4412450, 17479009, 8038507, 8075921, 16003690, 20307265, 4215890, 18913792, 2275601, 22657079, 499021, 24281651, 18421175, 6473391, 23245107, 19617225, 4302247, 3387857, 21304015, 248974, 214410, 4859208, 24257703, 24653443, 19535981, 11930660, 22432228, 267945, 8632656, 14106769, 243819864078000632521, 457870501084593223392761541018503622] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item59 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 39, 19⟩, verify_sound 24 ⟨2, 5, 39, 19⟩ [16787, 14935, 693713, 250135, 607846, 592197, 252426, 1496369, 14998544, 16908360, 21583596, 731189, 11604352, 18341389, 14135563, 3300687, 3541686, 1269392, 11997825, 6752676, 3779825, 1354316, 6557356, 15416611, 21696549, 20355360, 7812673, 15736069, 10500753, 7756051, 13061413, 10160875, 3326260, 12046416, 13865288, 17906917, 5876395, 1815555, 3529296, 19978402, 20069589, 13801795, 18088582, 8036498, 9580076, 16974415, 2524829116274527831905212519, 302540478573396581419464549143712432] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item60 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 42, 0⟩, verify_sound 24 ⟨2, 6, 42, 0⟩ [9345, 23567, 754760, 729700, 665248, 177776, 268997, 466948, 13644231, 16374086, 9638432, 1495499, 21375464, 10540403, 2329619, 18109579, 19153380, 17990765, 22748908, 9685387, 185770, 10561127, 21564132, 3487824, 11605283, 13128433, 17087552, 24435186, 11799696, 21597575, 1788076, 24549779, 468374, 9769037, 17484326, 19082990, 2788916, 6962421, 23607842, 8427687, 6410423, 11768207, 20404325, 18071990, 11189367, 19314880, 1545588, 14732853, 13904459, 1655121, 63267933994160636067314330585738247] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item61 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 40, 10⟩, verify_sound 24 ⟨2, 6, 40, 10⟩ [16998, 20530, 201289, 177460, 230062, 469568, 48331, 54835, 1266020, 8949478, 11131106, 23570096, 14243055, 18339431, 4480373, 24450130, 11000972, 22239589, 112906, 13060198, 23371170, 4427470, 16007635, 8506720, 23200372, 3592513, 1450422, 307682, 12754434, 15260747, 19148261, 14985317, 13309458, 18568948, 1348813, 21433004, 18140897, 3680491, 13208192, 24654373, 24559662, 9966114, 23351538, 5283091, 13965329, 21079183, 16801163, 2381220, 531212869905824, 589408413862067098801695979314221677] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item62 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 39, 15⟩, verify_sound 24 ⟨2, 6, 39, 15⟩ [7808, 11465, 669168, 622859, 727151, 187056, 74054, 459426, 7833091, 14850640, 1262861, 18878933, 5675764, 12229682, 186082, 17935543, 8560054, 3412526, 9556434, 4692577, 14889203, 337356, 16321666, 10636930, 20615542, 13257444, 1227799, 13345393, 7887990, 11227681, 5325522, 8585921, 16286005, 14239433, 4860310, 14263818, 20032172, 4506701, 21290351, 22233475, 24364202, 2499143, 533131, 14918699, 1160556, 15447713, 10986579, 19385601996586795639012, 592795768242040208318068384965723222] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item63 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 40, 6⟩, verify_sound 24 ⟨2, 7, 40, 6⟩ [4681, 19095, 403476, 467622, 275057, 731777, 770148, 246796, 139473, 21190733, 23770624, 15767979, 19157218, 15879349, 5790115, 11641905, 16817770, 6836684, 19979344, 24619283, 12240358, 644425, 14395844, 10600013, 8749731, 7363972, 5481163, 17243435, 20039113, 20385350, 10691653, 23319589, 173455, 21541218, 21284559, 10178032, 24395177, 24223153, 2115989, 6358405, 18915402, 2594222, 19114123, 11993204, 17998354, 17480396, 24809518, 5855380, 133741, 45341891, 482424852122283043375731232709621943] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item64 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 39, 11⟩, verify_sound 24 ⟨2, 7, 39, 11⟩ [10816, 3430, 494893, 728586, 665254, 284852, 634932, 196673, 732173, 8589793, 4921728, 2589222, 15449289, 1479959, 9013612, 11047523, 24823364, 14783890, 20098358, 4234987, 14106931, 22136554, 21307510, 3592928, 16103594, 22199532, 6456690, 2793701, 1741139, 19609684, 13838641, 18952485, 8533746, 10933870, 18055874, 8010116, 9519776, 18993711, 20494603, 13094122, 5263728, 15375428, 1648368, 7462094, 21388912, 15993264, 3674401, 1786257, 17639919857967670, 929548713945551666533551437800289877] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item65 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 38, 16⟩, verify_sound 24 ⟨2, 7, 38, 16⟩ [2549, 1776, 542953, 600084, 118965, 279715, 446825, 624337, 111339, 21733577, 16106531, 23381126, 13698646, 13062290, 20580360, 20273798, 4206863, 23614798, 19566957, 11736776, 14913576, 2251443, 17171778, 5249483, 5770259, 299445, 2393335, 5575175, 8064755, 17061325, 544210, 10063183, 22381783, 14267046, 13094594, 6627555, 4599368, 10029603, 9847831, 18496686, 10884167, 16293303, 13976003, 19088815, 5552279, 13239783, 12065248, 326239407799322815169957, 736576512137895420266271830956889386] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item66 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 8, 39, 7⟩, verify_sound 24 ⟨2, 8, 39, 7⟩ [2661, 12757, 184598, 427664, 132336, 526688, 444965, 711025, 525701, 344744, 9980133, 15834565, 5516966, 17055459, 21705280, 10927459, 18993391, 6849234, 8398468, 24593707, 12864855, 2360941, 14298500, 1659991, 210277, 20393559, 11066642, 10161602, 1260675, 6399556, 16047763, 6377962, 4931943, 22321871, 20034054, 6771020, 9484435, 7979456, 2661676, 708298, 14209239, 2100647, 14343305, 13162575, 1413445, 509548, 152823, 8869937, 15114474, 19405001829, 168809889997718168376801268960796785] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item67 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 8, 38, 12⟩, verify_sound 24 ⟨2, 8, 38, 12⟩ [4819, 10951, 688193, 312646, 283206, 497066, 277123, 273703, 735848, 7752, 20988205, 4523298, 200182, 22742473, 2514351, 14788775, 500115, 3709097, 15028740, 6700546, 24689232, 4786420, 5781921, 7788715, 13996339, 16894326, 17024486, 19303429, 4753763, 2381386, 21021015, 3849587, 18220531, 6986893, 8957143, 13324777, 11190696, 6958131, 11111052, 22380932, 5647829, 3376342, 464132, 24823497, 7750263, 24188448, 1653911, 18439265, 492460273319468482, 897273176175239531270371023375354562] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item68 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 8, 37, 17⟩, verify_sound 24 ⟨2, 8, 37, 17⟩ [8835, 21200, 534732, 669162, 499110, 408192, 16867, 601360, 15059, 736384, 7916854, 9113169, 4822537, 19585207, 10575333, 24520752, 24229159, 20383882, 14385494, 4758190, 21575127, 1491558, 22302083, 9475351, 5679668, 13175337, 6600804, 3771015, 16932519, 12732724, 231782, 365641, 1412306, 16326690, 19970607, 12191475, 2797837, 4900267, 7952460, 14853802, 600322, 15778976, 11928688, 15056518, 4443821, 6568165, 12113973, 7883374434699302259655223, 231645487604371496388730840842613781] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item69 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 9, 38, 8⟩, verify_sound 24 ⟨2, 9, 38, 8⟩ [17574, 2099, 738576, 764112, 151633, 167349, 431343, 268430, 132364, 631468, 665859, 16074482, 1777222, 16274883, 12006023, 3515728, 3485991, 7756394, 10203213, 1457226, 8404151, 14198374, 23663279, 8886626, 1280180, 4917705, 13782753, 4968960, 3871794, 12291381, 9507297, 13183408, 6379107, 21454025, 12137920, 3293237, 19410089, 18219311, 23279659, 8632875, 22269398, 18072160, 706164, 23740141, 18417667, 4437640, 342533, 437638, 19058036, 813435103936, 604912371803949444267252591228915077] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item70 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 9, 37, 13⟩, verify_sound 24 ⟨2, 9, 37, 13⟩ [4210, 9969, 205317, 39950, 110959, 37096, 84424, 187969, 733681, 432610, 23973, 17534607, 16351909, 7979051, 4508774, 4696115, 2819812, 2764944, 9685155, 11063470, 18437537, 23499296, 2577515, 10885876, 13280979, 22264433, 15245815, 14293331, 8497909, 18895312, 16889190, 7841201, 17505706, 16331030, 9022925, 9162410, 11096438, 3150465, 398886, 10558116, 23759462, 6607570, 297360, 22068656, 11536624, 2268567, 9805834, 14980452, 11037798481906055553, 722115445127105737214829947950405666] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item71 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨2, 9, 36, 18⟩, verify_sound 24 ⟨2, 9, 36, 18⟩ [8898, 23789, 208941, 382057, 611564, 294993, 598021, 166197, 373238, 703906, 468688, 21249072, 12125428, 9671887, 665773, 20120944, 11676119, 7493078, 18074309, 1138358, 9871594, 20005302, 6440982, 10074118, 11980014, 24741044, 13223030, 7876930, 19530862, 1188233, 11191511, 19370391, 18336872, 6361603, 570475, 22037224, 21051779, 18191988, 24221199, 11055789, 10753328, 502372, 23223345, 6961424, 14096722, 15827179, 21284964, 210525127310350911075857039, 926956154380997549519714748902707636] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item72 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 43, 8⟩, verify_sound 24 ⟨3, 2, 43, 8⟩ [19759, 15943, 10807, 742835, 401505, 18027143, 13703536, 6343759, 558818, 14943754, 15309099, 14996849, 1226852, 9559424, 22620337, 4805047, 8597728, 5512559, 433683, 19093515, 12666571, 18947377, 22067863, 5673362, 23142537, 7972929, 16952940, 6016547, 14822450, 16881833, 5910631, 16470564, 24645650, 9485986, 13317162, 8961366, 23613923, 8038414, 3752429, 9001109, 8724203, 5978626, 10092716, 21308843, 24120998, 13962888, 21615622, 24597903, 661968566340, 723769834760411345038049126107126220] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item73 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 42, 13⟩, verify_sound 24 ⟨3, 2, 42, 13⟩ [7476, 6193, 14855, 305335, 658694, 755881, 14231778, 16318923, 3647020, 21550698, 13959654, 12594305, 10982000, 17456741, 13096311, 20358292, 6655278, 20021969, 19151009, 11190670, 12129683, 22141586, 23375015, 9637109, 24232070, 8816246, 23576578, 16165960, 18003396, 21052960, 22782509, 11783176, 16495623, 12801287, 19635758, 14736534, 22192662, 7394692, 12659410, 3194501, 9018060, 1130868, 4278381, 6891106, 1591432, 12917257, 14789175, 13297632866684899649, 426595313630438127049135101598479895] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item74 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 41, 18⟩, verify_sound 24 ⟨3, 2, 41, 18⟩ [9537, 8821, 8535, 699553, 251951, 15093783, 11062752, 613776, 7454002, 15795666, 3545396, 13668721, 23536803, 11030980, 8786347, 22777385, 20293346, 7901186, 21210193, 20318887, 21405782, 2481190, 22436333, 18983330, 16395368, 19061100, 21240266, 14961282, 366917, 3579219, 9126385, 16964755, 21147940, 431590, 8574160, 7812293, 19566666, 23773933, 314545, 12812545, 7490059, 17255619, 24331951, 1577682, 1294771, 23072209, 679833181326939637948830327, 588129404601487731264385629015124459] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item75 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 42, 9⟩, verify_sound 24 ⟨3, 3, 42, 9⟩ [8833, 23978, 5521, 670226, 444803, 626988, 4218022, 15375973, 13721263, 12655936, 23365958, 11555298, 19139083, 19936547, 6966636, 15971843, 7722692, 17934980, 16142903, 3835124, 19573006, 22559793, 1479106, 4463127, 17911990, 18944375, 1349139, 10106547, 1517699, 11573686, 23605486, 16008490, 23665191, 13797579, 15237387, 18929927, 19176544, 88549, 6313271, 20656397, 14696742, 11017971, 16336486, 13275178, 309366, 5589096, 22187752, 16924020, 12267927588337, 635208570700854094916631906015057120] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item76 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 41, 14⟩, verify_sound 24 ⟨3, 3, 41, 14⟩ [13390, 6274, 9362, 273070, 600716, 374343, 5771491, 7776384, 24122640, 22450284, 306252, 2359941, 18057701, 1290517, 21027426, 447221, 16045300, 12157009, 2134473, 15303847, 9831540, 19048035, 24695047, 24238254, 23317773, 5625322, 3578443, 24423108, 21584075, 113710, 16493078, 24563365, 8433158, 7849162, 24722571, 20502538, 12789267, 3357384, 9550417, 15245676, 1269137, 218639, 15025300, 22134834, 13949584, 20066790, 24199752, 604332945136062346784, 877842223834841533146031652086360177] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item77 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 40, 19⟩, verify_sound 24 ⟨3, 3, 40, 19⟩ [19139, 23080, 13346, 184355, 273063, 197954, 14685392, 18340133, 22485345, 219592, 5606709, 1671396, 3579988, 6905452, 21697871, 20486581, 15106565, 7776555, 575561, 12065871, 18931371, 14758372, 15311351, 11944516, 10047635, 15851145, 12603857, 19218709, 9060460, 4957617, 12934213, 8074401, 20307375, 13286454, 10947795, 334475, 3714503, 11064388, 13246007, 20165189, 13994707, 1577353, 22232086, 15899952, 4899560, 598116, 20334853654140746848075392546, 27394742851270340756687626243359330] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item78 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 43, 0⟩, verify_sound 24 ⟨3, 4, 43, 0⟩ [11506, 13334, 9772, 277795, 367091, 594005, 530038, 18338166, 7972183, 17849522, 6817517, 17091061, 12303397, 2641935, 18526946, 1649292, 20258440, 4859043, 2759201, 8718912, 22056494, 9655905, 7066152, 9161863, 13740034, 9113890, 18253067, 16068781, 4634961, 8913572, 18992584, 11653826, 5257333, 361924, 4702529, 10670534, 7395440, 11933870, 13119144, 18070035, 5482166, 14234313, 4410794, 13079630, 4587639, 14306375, 17545938, 215785, 22457831, 6402294, 712984381059399872798722673767819959] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item79 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 41, 10⟩, verify_sound 24 ⟨3, 4, 41, 10⟩ [15084, 9732, 20557, 695648, 492274, 238196, 526899, 19598892, 14731635, 448807, 3152001, 12757092, 10749129, 7388790, 276914, 563692, 24382868, 5937410, 18589844, 5455977, 14822890, 12913382, 15972437, 11186452, 12301448, 10134220, 2350383, 19436660, 19356170, 14204545, 15216256, 22613485, 6642318, 16832877, 7014803, 4830402, 15248579, 22741603, 8902829, 7964973, 9810161, 21150384, 5299730, 19107170, 4204593, 11064371, 1363115, 7870180, 185268030297839, 680233995061554556468179889356855439] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item80 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 40, 15⟩, verify_sound 24 ⟨3, 4, 40, 15⟩ [14646, 17845, 9264, 382227, 766674, 446466, 599716, 20678862, 3153558, 16418153, 2329928, 4865258, 24461894, 24425995, 6566253, 18026803, 11052115, 20086992, 20359382, 10652928, 21026985, 6470741, 19276811, 12017063, 4464302, 12913156, 14857812, 7486513, 1646285, 5803650, 462575, 12748226, 6334755, 9054801, 24822151, 11719684, 10995982, 17551968, 12257839, 11746824, 22649891, 737389, 16013459, 18296855, 15831084, 19046434, 20140588, 24079577788507409323248, 845133188128873132738212606940264965] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item81 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 41, 6⟩, verify_sound 24 ⟨3, 5, 41, 6⟩ [3084, 4439, 21523, 145984, 703716, 306860, 444654, 89761, 17119634, 1362567, 16490885, 6767251, 20095697, 20684202, 21338400, 15861388, 13637207, 15437067, 2443632, 2688456, 10604725, 8916653, 23156270, 12277329, 14857716, 23673920, 13153424, 6620273, 7713481, 21417350, 8538214, 16944435, 17878727, 16045264, 13749387, 10994996, 1321271, 12821124, 23106864, 17537069, 279630, 18590730, 20152808, 5969943, 15384803, 18483492, 6462541, 5607114, 12027266, 742591087, 90257358248541601960865699226401892] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item82 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 40, 11⟩, verify_sound 24 ⟨3, 5, 40, 11⟩ [4770, 17088, 19618, 379329, 282337, 607440, 89775, 380932, 12761527, 13118099, 7417352, 21743670, 22549792, 15240578, 16024900, 1186388, 2769194, 11978870, 7667827, 3594794, 17975969, 16355713, 4300429, 2373216, 200199, 17213025, 9111589, 23208053, 6639119, 18267845, 18103319, 3615211, 7658699, 8804974, 4429175, 23315846, 7945335, 18186633, 13876970, 13064500, 24299534, 16852174, 6984801, 11815317, 13640326, 20125109, 11191941, 11843820, 23064543807317134, 890949883262816986916599567350838311] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item83 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 39, 16⟩, verify_sound 24 ⟨3, 5, 39, 16⟩ [17543, 6828, 22757, 698418, 202409, 88107, 297297, 14416, 17374952, 15381540, 20152823, 1325447, 17445579, 20002319, 12003443, 1527173, 21299883, 219732, 5865872, 3311629, 19029457, 9028690, 15966915, 6571667, 19247594, 11239780, 2142311, 1813795, 7658708, 4688140, 6436304, 21439874, 23761194, 11734471, 5806670, 6791821, 16470129, 23692777, 13976239, 22090263, 5833421, 5576756, 8762661, 3429920, 19169463, 4311475, 18583041, 836166003295250630196593, 876653263121453034201118087495109921] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item84 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 40, 7⟩, verify_sound 24 ⟨3, 6, 40, 7⟩ [1672, 23170, 12776, 142774, 688291, 695955, 408234, 207378, 604203, 18305357, 22109637, 5916726, 7523457, 1613090, 23598408, 6786197, 24363413, 11043105, 12167462, 8405453, 6293974, 24224427, 6718033, 4206066, 4446832, 13206260, 14391344, 4271505, 1542423, 15063331, 4475052, 13776911, 2673927, 13801609, 1746675, 23668323, 2542826, 24685804, 21278915, 106060, 2272364, 12060872, 14991847, 8858321, 17448550, 18529573, 14291698, 18481475, 16471626, 16894768165, 718306862469501277804794758425192591] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item85 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 39, 12⟩, verify_sound 24 ⟨3, 6, 39, 12⟩ [19702, 22738, 4501, 432274, 537650, 41591, 446769, 741386, 114382, 12597559, 10897031, 639661, 12223568, 9443882, 2767366, 9930768, 18056483, 24678854, 22125745, 20436715, 23223788, 10997939, 8528974, 24773794, 11539849, 23757296, 15114785, 8894068, 23155905, 19536053, 13112673, 23354469, 6599788, 8988779, 15324402, 22362281, 17905355, 5740872, 7364044, 3410068, 13960708, 4432075, 13814503, 18992687, 11610644, 11766380, 19431692, 3287792, 412342204078610738, 186088222886763653847942530487392353] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item86 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 38, 17⟩, verify_sound 24 ⟨3, 6, 38, 17⟩ [5676, 7586, 325, 593652, 666313, 514226, 431297, 612898, 533877, 19222028, 15935716, 6559180, 1710705, 24593537, 8912964, 13289763, 381196, 12619027, 3886513, 14405295, 18329031, 19107473, 13932176, 7702569, 24267008, 8851793, 10062016, 8063628, 19321550, 7055477, 12888322, 11964822, 1392270, 16494144, 1559573, 7362708, 24645733, 6821558, 13741096, 15375842, 19974659, 17126671, 3163494, 13845806, 7967831, 14684528, 10149263, 6483152183949954212642855, 875560262331477174640592699702594289] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item87 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 39, 8⟩, verify_sound 24 ⟨3, 7, 39, 8⟩ [1747, 22126, 2509, 579779, 534154, 337571, 378479, 118867, 134390, 88080, 22521014, 13849968, 11667718, 23601292, 22250664, 2403425, 21010892, 11049349, 4764161, 8636142, 17258919, 16132320, 16941522, 8717619, 14811723, 20450604, 5818755, 11936289, 10040486, 5611150, 14209283, 7809033, 22158049, 24398035, 4636306, 18922031, 23167627, 2860746, 2268646, 14306487, 2481679, 18940469, 774856, 8884525, 11254898, 445781, 4426416, 10703023, 24817906, 162539154451, 889592368139799052727188991977708101] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item88 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 38, 13⟩, verify_sound 24 ⟨3, 7, 38, 13⟩ [3527, 11885, 14921, 470694, 580673, 185036, 199104, 137479, 278176, 703111, 436804, 10695731, 5591407, 12959858, 9086577, 8445541, 1573610, 8729133, 11023522, 17372393, 15741204, 19609761, 17973955, 20994743, 13244994, 15936695, 331410, 16159094, 10106540, 2660051, 3543507, 317859, 19115061, 22564035, 1250980, 3523908, 13113647, 24416331, 15803107, 20152680, 15438320, 20433644, 13719826, 10730537, 17449986, 17024293, 4933064, 9509923, 13894297034559010535, 442749971823867029222661692211972655] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item89 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 37, 18⟩, verify_sound 24 ⟨3, 7, 37, 18⟩ [5197, 19139, 17647, 220835, 174358, 688470, 283826, 754825, 524423, 597748, 11539572, 8041096, 12889554, 1743146, 15378952, 16091425, 14361711, 16407090, 15304322, 18027072, 9461285, 4627082, 16955501, 8805825, 16428640, 23083343, 15407588, 18530957, 7811689, 4856844, 3507264, 16132851, 9864305, 11741270, 9158737, 16992686, 12633456, 24266341, 10727149, 2364103, 20025878, 8573542, 6369505, 19582473, 12134956, 14322280, 12689893, 206880483216060453510942209, 193796586669975998144450852083699027] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item90 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 38, 9⟩, verify_sound 24 ⟨3, 8, 38, 9⟩ [9555, 22067, 18727, 186612, 311877, 80197, 74860, 274671, 735501, 345283, 770437, 21567821, 15805668, 17468790, 20403703, 20456129, 4510794, 16329360, 18986530, 11666629, 6554932, 14728626, 6377870, 11178439, 18229988, 2824804, 15936515, 3621281, 22039789, 23477268, 21022063, 23649344, 18437321, 11013270, 22792332, 23694610, 13648051, 8096945, 24787104, 11993232, 4457012, 19243745, 9023143, 9047266, 7870848, 10197419, 23565365, 15245485, 13698441, 9906387923567, 973948773141276238794036545625004173] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item91 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 37, 14⟩, verify_sound 24 ⟨3, 8, 37, 14⟩ [9387, 15575, 17494, 297014, 380594, 700717, 305840, 230605, 372872, 762243, 347233, 10767382, 13994161, 7015650, 5571233, 5454423, 14140436, 23734853, 15081003, 18124311, 3513988, 4626089, 24551904, 8914402, 14366834, 22488657, 23706255, 21746789, 17868428, 16908738, 17204486, 5880928, 3809862, 16953942, 13079830, 23316619, 12797264, 4840686, 10618242, 22396039, 22169032, 7674543, 8395047, 2252064, 605707, 19536482, 10961517, 2852468, 757589595301838474480, 435244714111337646969044225129364204] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item92 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 36, 19⟩, verify_sound 24 ⟨3, 8, 36, 19⟩ [23086, 15505, 10673, 394949, 775443, 185935, 698432, 557196, 67127, 433192, 702753, 14295506, 2605222, 18103622, 23220968, 16365671, 3152236, 5818441, 12784034, 2244967, 12304616, 17044934, 13679830, 328909, 18124116, 280711, 21019023, 17240748, 16881376, 10027727, 21334640, 11652821, 19928145, 23156330, 7756087, 2756304, 21210482, 20297748, 3841197, 12049985, 3637604, 13215159, 22325709, 24217190, 9849168, 10752037, 7819474, 11324394836740738537204826790, 666862899425392452887302525356135917] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item93 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 9, 39, 0⟩, verify_sound 24 ⟨3, 9, 39, 0⟩ [5204, 15538, 23150, 266804, 140341, 531860, 628234, 5389, 401905, 317973, 75917, 349932, 3201262, 17254788, 17929261, 23735528, 10661152, 9526821, 6930827, 8393454, 18459777, 22288935, 21202310, 14306032, 3739882, 5676102, 24446601, 8989099, 3357107, 18140206, 2505057, 12308822, 3558887, 22413398, 24618312, 19175554, 23167429, 17042857, 19086774, 17910806, 2476072, 527503, 17374214, 4853422, 2599957, 22398541, 20593783, 14987754, 7028225, 22650598, 22207505, 625323418270322301978626040116413013] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item94 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 9, 37, 10⟩, verify_sound 24 ⟨3, 9, 37, 10⟩ [20008, 1397, 22092, 315118, 756305, 107143, 569638, 491698, 263916, 500071, 84996, 396592, 12822003, 24395979, 20258470, 5363796, 758018, 560470, 6788406, 7973969, 14337163, 10784882, 17106309, 2283663, 23708399, 4391244, 18257174, 10706600, 7354085, 3574069, 13974228, 12027126, 15248563, 1661442, 21380641, 21500489, 10618324, 8103336, 23462357, 21332644, 16156181, 1684933, 7953730, 13840836, 3525267, 17238226, 14926258, 8392326, 3670671, 397519260681326, 355683811025349814209125274199231694] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item95 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨3, 9, 36, 15⟩, verify_sound 24 ⟨3, 9, 36, 15⟩ [18790, 6304, 11921, 739471, 591264, 345783, 134592, 35143, 431779, 234021, 268599, 139948, 1232431, 12046723, 24775726, 2575077, 14195720, 8070477, 22466702, 14237410, 17018574, 23247404, 22665483, 19206883, 10062850, 629488, 12625271, 13091520, 1258068, 9963765, 14930221, 22063490, 9622126, 12763502, 20355147, 14354576, 3645840, 17439410, 10705536, 8981130, 3394697, 10018223, 563701, 4235718, 20254401, 16079394, 20325608, 1581227, 13003985472938900466340, 270879361150246830457289715034588707] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item96 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 2, 44, 0⟩, verify_sound 24 ⟨4, 2, 44, 0⟩ [9442, 12306, 20675, 1573, 701649, 470256, 9058005, 21354050, 22200449, 24296705, 1681667, 3916878, 2606470, 20655511, 2621740, 10488420, 24543954, 24483079, 10956945, 22531274, 3390988, 3298835, 6445143, 7936532, 150007, 15438184, 21373462, 1118516, 21304544, 15868321, 6576619, 501803, 2376821, 23369358, 14231274, 7684689, 23167441, 10595881, 10564786, 17551843, 15109286, 8028334, 13277238, 12068531, 21606450, 19337643, 7775699, 6606006, 1359239, 9025056, 355805876561772830580603054337342135] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item97 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 2, 42, 10⟩, verify_sound 24 ⟨4, 2, 42, 10⟩ [4718, 6513, 23851, 13486, 606926, 284356, 23185898, 22392912, 1268196, 19631125, 16401730, 12865591, 5908936, 13741654, 6684909, 15255785, 11979781, 17144909, 12257824, 4962836, 14732940, 23235136, 17860968, 24614976, 4268465, 12045540, 10658829, 12736241, 8425079, 20455116, 12634537, 3458229, 7845550, 16289285, 13131410, 4214890, 22109420, 6958117, 12766403, 3395662, 23712993, 10724041, 6307977, 8502790, 9971759, 21288142, 19062088, 9021455, 462020727590177, 675016798082621806485761853372120737] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item98 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 2, 41, 15⟩, verify_sound 24 ⟨4, 2, 41, 15⟩ [8294, 22867, 4353, 3630, 477389, 441426, 22172215, 2237847, 20228269, 5456979, 24336071, 17534280, 17269444, 8957646, 22294894, 12700677, 22584432, 23612801, 19388707, 13862484, 19582092, 12036512, 11015214, 21336613, 19040560, 10502197, 24292937, 2565664, 21187817, 3513029, 10723908, 24629569, 479270, 282084, 5494063, 2798945, 19214823, 23342156, 5518453, 9066914, 17433326, 2338538, 17207751, 18459937, 7733364, 20387991, 18323980, 26054045173057165100515, 506677035760748168896602901027660974] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item99 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 3, 42, 6⟩, verify_sound 24 ⟨4, 3, 42, 6⟩ [13495, 14672, 20175, 3592, 108833, 18086, 559340, 21436965, 16046347, 2150058, 8801637, 248995, 21050920, 22196271, 12802402, 22775254, 21744288, 12911811, 11735328, 12585643, 7683470, 14695858, 2377871, 9973479, 3453076, 7946385, 21176363, 23221514, 10195173, 24229320, 23503952, 5292050, 24579441, 10138994, 14821538, 11129367, 20044176, 13774131, 18546817, 20683240, 10100398, 19386790, 14162080, 2839090, 8412647, 19531178, 20399430, 3642887, 19992689, 705944140, 441861253794864715066898226129146464] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item100 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 3, 41, 11⟩, verify_sound 24 ⟨4, 3, 41, 11⟩ [9802, 21792, 10513, 5170, 14949, 269797, 150215, 22190792, 22172226, 3587662, 9486707, 527687, 14301747, 11110757, 21595276, 18427968, 7777555, 23726217, 6334956, 11581132, 6802442, 20979786, 21279462, 3857878, 7718533, 3905036, 17389156, 3200519, 14825195, 12832872, 14204018, 23215786, 3512745, 15219783, 12027445, 24140296, 20456998, 7902933, 20661399, 139725, 15021570, 6991912, 19630374, 14879276, 13809698, 398438, 24784167, 24173033, 11403047515705879, 350051934869043385290500807647108148] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item101 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 3, 40, 16⟩, verify_sound 24 ⟨4, 3, 40, 16⟩ [2071, 6295, 11566, 20136, 218496, 229558, 351268, 21573133, 13798899, 2725616, 7720264, 24561358, 10882688, 10731622, 16005675, 22100353, 11031245, 19437640, 11152465, 11975169, 20685334, 20321318, 725583, 4605991, 23103727, 4622639, 23381154, 1685609, 384309, 24526162, 18486593, 12653012, 11656677, 19339520, 9838739, 6902928, 18983600, 24349969, 6599727, 14919237, 7022900, 17417225, 13882915, 2606324, 16392565, 3847172, 23468213, 726519417419308760222403, 924273232913396128483327343952639179] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item102 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 4, 41, 7⟩, verify_sound 24 ⟨4, 4, 41, 7⟩ [11671, 17028, 8804, 19467, 107648, 349922, 401609, 302478, 20491703, 8723077, 15925801, 15833131, 20254405, 4282700, 21021760, 3317292, 3419795, 8445519, 14796837, 22742345, 5846154, 11767920, 17259533, 16357765, 6011949, 15319245, 10998999, 2609606, 2721067, 693614, 16786501, 4797089, 22132327, 8925847, 12276294, 21552429, 16456977, 17978902, 17095111, 23704036, 8857826, 18953774, 23351602, 22453355, 3186257, 2762764, 23503424, 22626641, 1575598, 5574991328, 278276024140757223833445804656927921] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item103 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 4, 40, 12⟩, verify_sound 24 ⟨4, 4, 40, 12⟩ [340, 21921, 23026, 24128, 43593, 215114, 110102, 565426, 7459340, 13780659, 22393975, 5474656, 20330788, 13910612, 8098069, 11590852, 20037681, 1529317, 8502711, 7472618, 18067050, 17925353, 8738306, 9536162, 24689806, 16272418, 23463571, 13948487, 24518864, 8892723, 13819238, 2509261, 22754884, 3496389, 9441995, 11819058, 5971466, 2870289, 3544142, 3278854, 18262309, 5906899, 16401856, 9649524, 15358022, 12961478, 4609236, 15958537, 851602825076195786, 792646009298337367094798028515256047] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item104 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 4, 39, 17⟩, verify_sound 24 ⟨4, 4, 39, 17⟩ [3755, 19680, 20709, 22579, 678381, 47380, 344815, 543855, 11570486, 479427, 19374837, 5669379, 17467109, 3389608, 16975438, 4408801, 22464662, 22106737, 4439731, 24729709, 17972233, 15934891, 21388529, 18162860, 6881614, 8721063, 17053142, 5945734, 21082633, 16132681, 19454981, 11120705, 5331339, 1609287, 15040727, 4283692, 21111888, 8755264, 4564008, 23418247, 14190960, 22037766, 5572886, 24791123, 6925549, 20384229, 3486871, 22370377178658082727704168, 712703871366913775916315067168067694] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item105 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 5, 40, 8⟩, verify_sound 24 ⟨4, 5, 40, 8⟩ [22797, 5227, 17987, 16835, 432487, 98892, 658660, 701571, 17876, 731368, 248144, 10498193, 9874704, 7396901, 5711912, 8603055, 17413286, 24449033, 11152677, 21047913, 11934448, 6434515, 12161602, 9551218, 13080682, 23671810, 23769735, 1214700, 20321943, 17270221, 18187951, 1618669, 9904753, 21399606, 19579009, 4931823, 24583851, 2574596, 24608978, 18074676, 2791116, 3903777, 6628854, 8967779, 24296789, 22043720, 15082131, 2735696, 22485065, 216574989844, 878080044454713550525261786058735654] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item106 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 5, 39, 13⟩, verify_sound 24 ⟨4, 5, 39, 13⟩ [16485, 17906, 22024, 15556, 75429, 4390, 592407, 568812, 630114, 8993399, 23468100, 21241123, 2556615, 20031761, 11243985, 13228240, 9996946, 21149220, 15113537, 1547828, 8425574, 22754348, 18044513, 315024, 6668622, 382412, 429735, 16257696, 11981089, 14165463, 8836832, 24785477, 15411371, 5643302, 23449605, 17373831, 11119874, 23175329, 5803753, 21708202, 20420048, 4830284, 12137687, 1754834, 14914115, 1154786, 9011535, 22521226, 12835706957529958403, 693514707258177508959513930778035937] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item107 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 5, 38, 18⟩, verify_sound 24 ⟨4, 5, 38, 18⟩ [3094, 9271, 18912, 13314, 240291, 529677, 151285, 511525, 369842, 19531175, 18987052, 6928651, 14813703, 11018342, 12301952, 5933095, 4568753, 22071446, 3768591, 21251479, 17840714, 8034607, 12275852, 16165332, 15411692, 16267947, 10141383, 15817841, 21158498, 21180522, 309605, 2411014, 23105736, 19432791, 17084673, 24358544, 8721828, 6475190, 6872525, 22567219, 20154721, 9089031, 12749968, 3813995, 10881577, 212708, 14223825, 44815947990588668089008870, 853301281136100744888270296640949673] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item108 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 39, 9⟩, verify_sound 24 ⟨4, 6, 39, 9⟩ [8337, 454, 7470, 6420, 656677, 704200, 40112, 299330, 639683, 395943, 23528866, 3366058, 15020403, 9154017, 13091269, 400043, 12863972, 17146316, 20336968, 22610657, 512105, 7482930, 14274710, 2724033, 18326867, 18286848, 4787362, 7883185, 23465446, 20234262, 7438511, 21693618, 15998285, 20109889, 17126807, 18154121, 8013491, 14394950, 705165, 13162857, 2313970, 13806672, 1416906, 15359523, 7769239, 22457934, 6655657, 4676705, 17915557, 151683017186, 25301457219774468843110580437241927] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item109 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 38, 14⟩, verify_sound 24 ⟨4, 6, 38, 14⟩ [14674, 15782, 6548, 10515, 760906, 605357, 44146, 461351, 206944, 508341, 8951863, 20372583, 7680677, 9819859, 11779092, 4884742, 296427, 14717638, 6998768, 4675879, 4708736, 5593362, 2278416, 2466038, 4309229, 468725, 24496782, 5286039, 2505844, 22580833, 8927340, 5256294, 18325965, 18226817, 23088274, 275746, 17472530, 22127242, 17441971, 12895895, 2153103, 12957008, 17142326, 12174789, 10145519, 4266604, 12619058, 1578701, 300095727389183004293, 809106816529979974361428793592271266] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item110 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 37, 19⟩, verify_sound 24 ⟨4, 6, 37, 19⟩ [22250, 11313, 19106, 3093, 723377, 722563, 366182, 76272, 177423, 132308, 6690383, 8932772, 16815117, 23748199, 1289964, 12223812, 24418852, 239212, 13938962, 21318381, 13174037, 5898743, 22497573, 14879888, 13741135, 20501942, 6310037, 21372425, 4602131, 4265679, 24587857, 22557033, 342635, 9543857, 2369774, 3479815, 23270857, 17498854, 8043554, 24200643, 20264180, 18169864, 638242, 8094831, 13095510, 4489686, 12207216, 8128329202662933564944188868, 295983079702438887119956455087955474] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item111 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 7, 40, 0⟩, verify_sound 24 ⟨4, 7, 40, 0⟩ [14986, 18967, 3825, 2507, 55660, 38504, 558176, 569351, 369677, 149826, 765540, 19193489, 24552968, 15802804, 11544975, 8523055, 10075342, 6606935, 24520234, 17970370, 22025928, 658822, 11716867, 21144903, 4243887, 22584003, 23211605, 10176615, 7477621, 2112169, 13317794, 11804129, 24753601, 23402535, 5935496, 12836528, 13981283, 4523636, 16418448, 14794834, 21251532, 19941878, 23730786, 10982803, 16954950, 16291552, 20168846, 15214693, 19117121, 738672, 7807173, 10796668506301993650751250447631652] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item112 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 7, 38, 10⟩, verify_sound 24 ⟨4, 7, 38, 10⟩ [18818, 14379, 11335, 23744, 478512, 369157, 400721, 151637, 398934, 383442, 19094, 16356900, 499153, 7790130, 23122671, 23497461, 15895573, 20587073, 8529955, 3284238, 436716, 20493952, 13945039, 2315844, 3905191, 10001039, 2134230, 1255143, 5490029, 13255411, 536898, 3677897, 13679730, 21321097, 2381171, 9810122, 19377296, 5540385, 13913424, 3562854, 13740755, 479784, 154885, 2271982, 15074570, 6817070, 3848372, 13785350, 20628163, 387289156601328, 348064436954045784817684977734500431] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item113 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 7, 37, 15⟩, verify_sound 24 ⟨4, 7, 37, 15⟩ [15973, 168, 14412, 5175, 148166, 266893, 393827, 213292, 603286, 75504, 55312, 2236006, 1412561, 14847275, 19148291, 21185878, 3286438, 16457143, 1137043, 18550092, 5656809, 22627766, 18940652, 22101037, 20274408, 12309974, 7522787, 14721415, 18464994, 24717832, 21280975, 11552006, 21152435, 22401349, 16154869, 4204759, 12945685, 4882929, 10028170, 1267235, 11963663, 482420, 15015396, 19993801, 17222802, 14952532, 11765394, 10177905, 12591076525075404963201, 853141768285581502848664080503641800] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item114 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 8, 38, 6⟩, verify_sound 24 ⟨4, 8, 38, 6⟩ [12807, 1775, 22695, 3564, 411302, 634280, 706870, 477825, 402550, 401620, 340130, 19981, 1157740, 13358114, 20978954, 16974306, 19012680, 10994773, 12203585, 23512235, 12124881, 20155565, 22300398, 3297998, 24289419, 15025197, 85173, 4921385, 13780201, 21152211, 14881832, 22462163, 21547496, 9111971, 24662310, 20436193, 24788328, 4899530, 2565478, 6425219, 7848302, 24201386, 3717515, 11787392, 534179, 19409207, 1576522, 15872009, 24131731, 10919494, 644382889, 227423771527555966993798763972468366] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item115 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 8, 37, 11⟩, verify_sound 24 ⟨4, 8, 37, 11⟩ [11335, 3659, 15747, 22855, 305829, 284686, 562230, 20914, 624054, 104887, 53458, 466564, 10105026, 18206989, 19989696, 20634071, 19442199, 1512648, 10699043, 5842312, 17928679, 17477761, 23186770, 5643855, 21565966, 5319075, 18125428, 5485936, 2641326, 9915552, 4936423, 24398208, 23277004, 8501935, 4949224, 22400503, 18523567, 16060502, 7884917, 1556917, 17507808, 11686984, 17830099, 11830368, 1376529, 24521898, 6860887, 24676843, 2758048, 21648513765286412, 921279781256199184069580165516439595] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item116 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 8, 36, 16⟩, verify_sound 24 ⟨4, 8, 36, 16⟩ [22257, 13866, 19982, 131, 20210, 568402, 298229, 580197, 755269, 701612, 114771, 145448, 9015778, 2311649, 6753928, 10073226, 7415909, 19534568, 9591170, 21344305, 23412144, 7811186, 16495989, 504113, 4247942, 11260192, 22354276, 5613134, 16335060, 20154054, 14233289, 5964418, 20588811, 9602407, 13877254, 10528261, 10898928, 13752398, 766184, 23567918, 10953938, 2788567, 5921446, 8786166, 22568392, 16831499, 13143312, 13909152, 772115831978069252523085, 776777247280942828312972888725653516] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item117 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 9, 37, 7⟩, verify_sound 24 ⟨4, 9, 37, 7⟩ [436, 10540, 7265, 20791, 175817, 171522, 401618, 673809, 88551, 164951, 350885, 103144, 183570, 1776932, 7781041, 8400949, 23205936, 17421668, 15340192, 2403917, 4676659, 17075605, 199051, 14920172, 22625574, 12755414, 17178336, 13684947, 1641649, 149235, 19404196, 10000850, 13940918, 12011208, 12079505, 22367939, 16007917, 15938164, 11976899, 2464468, 7056426, 18090451, 10601975, 4463631, 5751104, 22464071, 2445540, 118242, 3614996, 10915570, 9713339477, 627636679911781673188083546204549877] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item118 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 9, 36, 12⟩, verify_sound 24 ⟨4, 9, 36, 12⟩ [15373, 15687, 14856, 14411, 397745, 298475, 770338, 481425, 20869, 672360, 659723, 12983, 664753, 14276948, 14365123, 15384301, 20688002, 7046324, 12232013, 17836651, 20070641, 21059623, 18589813, 23077414, 16951698, 23435732, 14827105, 17466954, 9639271, 13668560, 20241863, 8730807, 6569514, 9485836, 23252082, 9440914, 11540577, 19308939, 2327213, 4786343, 23627824, 8994183, 9997487, 6905077, 20616782, 10527396, 12781587, 16898722, 3277383, 349314547875185869, 93680952128996258576028956672707242] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item119 : {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  ⟨⟨4, 9, 35, 17⟩, verify_sound 24 ⟨4, 9, 35, 17⟩ [4631, 23890, 7237, 15475, 99639, 447665, 4403, 80459, 120342, 472819, 628436, 331269, 727428, 18199223, 21272145, 20292164, 9022159, 10683048, 5743630, 1606023, 1511052, 13877858, 18157826, 7931241, 22331786, 16130082, 11733679, 10995086, 8932039, 430632, 536308, 6895095, 22630838, 6605189, 1384069, 1740909, 722661, 18043022, 22252814, 15941716, 13305859, 11549732, 17107245, 19976557, 22225619, 9902700, 18124135, 15219959, 27018157958885478778357873, 798339058966270078091218078535200433] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 24 (shape 24 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11, item12, item13, item14, item15, item16, item17, item18, item19, item20, item21, item22, item23, item24, item25, item26, item27, item28, item29, item30, item31, item32, item33, item34, item35, item36, item37, item38, item39, item40, item41, item42, item43, item44, item45, item46, item47, item48, item49, item50, item51, item52, item53, item54, item55, item56, item57, item58, item59, item60, item61, item62, item63, item64, item65, item66, item67, item68, item69, item70, item71, item72, item73, item74, item75, item76, item77, item78, item79, item80, item81, item82, item83, item84, item85, item86, item87, item88, item89, item90, item91, item92, item93, item94, item95, item96, item97, item98, item99, item100, item101, item102, item103, item104, item105, item106, item107, item108, item109, item110, item111, item112, item113, item114, item115, item116, item117, item118, item119]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 24 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 24) : Realizes 24 (shape 24 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order24

namespace BHP.SmallishVerifier.Order26

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 56, 6⟩, verify_sound 26 ⟨0, 0, 56, 6⟩ [100057, 7092940, 6335139, 8835142, 12264024, 16819955, 20751712, 4556369, 24666248, 9225684, 8784312, 11145280, 26285514, 20319687, 9581728, 22060105, 13164295, 17380905, 16294008, 6905226, 23151667, 16007846, 19553398, 6438932, 26877089, 15230530, 17434349, 18069184, 6011282, 409688, 9613671, 10931894, 11818466, 7067409, 15752432, 3735818, 1526434, 23573157, 7020205, 11652357, 18518740, 20228645, 14949961, 3583737, 7495146, 7857600, 2731594, 26349037, 206212, 18464035, 22401433, 11033363, 25333385, 6677680, 20055470, 4687626, 524458443, 543180728549514864205684418563206252801] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 55, 11⟩, verify_sound 26 ⟨0, 0, 55, 11⟩ [23441550, 15909297, 25208971, 15369450, 4197014, 17533708, 26263665, 25509511, 7621174, 22307269, 5482024, 13678962, 21187296, 20292405, 12772431, 2720330, 174603, 15118051, 8891956, 6727190, 14124600, 4462775, 21088659, 6853112, 6637227, 19008784, 741101, 15508551, 1154629, 16440087, 4436781, 3793065, 5624406, 24339573, 12796053, 3950880, 24158830, 21420848, 15074098, 10097771, 2833653, 24360264, 10065996, 26347572, 9768132, 24674644, 2646024, 12625364, 9649749, 5677506, 544085, 26838730, 2465393, 20370959, 26980463, 7248239848120449, 456318527509549298885278841424716093708] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 54, 16⟩, verify_sound 26 ⟨0, 0, 54, 16⟩ [24597080, 18228644, 18634117, 18565576, 26281172, 17382475, 20596388, 413975, 11012358, 2855687, 26980822, 23442483, 11585926, 6430773, 13640371, 10183026, 20716098, 16093268, 15021731, 9920615, 14859897, 8935928, 23158788, 4607713, 13906727, 1527045, 3153235, 25824965, 12163598, 23315745, 14303973, 22255209, 23418662, 21153814, 704907, 22193294, 2800832, 20490279, 3759753, 18286891, 26719441, 1157904, 5463458, 11251332, 3915056, 12633162, 14469398, 19316753, 15787168, 25562921, 8629418, 24350833, 3586287, 26225136, 814774505240726698863403, 25926572275527938384961088690722310350] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 0, 53, 21⟩, verify_sound 26 ⟨0, 0, 53, 21⟩ [14234210, 22497010, 24166860, 12149860, 14779528, 7517195, 19443494, 14130952, 10505958, 24385577, 19664097, 5298609, 23560265, 13376143, 24448299, 4830986, 10050318, 12158036, 16105911, 10569332, 26558961, 16861363, 22548047, 22025581, 6873132, 17519943, 10098387, 9210341, 23551623, 12671168, 24831280, 5034029, 8931990, 26223137, 6816514, 8030674, 14834937, 15016435, 22826216, 14456340, 21112312, 5545100, 25315351, 16057798, 26973295, 22393107, 9853041, 12265891, 659108, 470211, 6440613, 8461699, 18240810, 30780807799414672403942473521296, 479283258046601992967520587939585865912] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 55, 7⟩, verify_sound 26 ⟨0, 1, 55, 7⟩ [148034, 15083154, 18620941, 15029878, 11312205, 809006, 21794311, 17997120, 8635477, 24936719, 4494959, 20370158, 1648930, 8839827, 1183128, 13307240, 16106194, 17273934, 18498358, 26927429, 14885604, 17870581, 3655274, 3728525, 25303362, 21700332, 6948249, 15500821, 1245832, 1496087, 19647497, 16037100, 19966438, 16460525, 25411378, 19081005, 24203013, 10170126, 24683555, 5282912, 18886801, 18979493, 20285444, 368303, 22395524, 20323081, 13113771, 5350093, 8531498, 14944965, 21152355, 7816466, 24336400, 7657028, 26584578, 6369451, 22003438986, 641533686341680016442996868107106146977] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 54, 12⟩, verify_sound 26 ⟨0, 1, 54, 12⟩ [692579, 8618186, 18927158, 11092261, 21018056, 9638991, 16441908, 23465120, 21706890, 12848631, 7791619, 4817334, 9449220, 18437645, 24466883, 3362217, 24294546, 5505718, 10032660, 1346215, 14699313, 20088087, 7681390, 7097625, 1165964, 21615929, 4277441, 24248838, 15937025, 20323824, 1614326, 24778425, 7038476, 24142274, 18965639, 7647249, 2481686, 14723877, 2547146, 12952142, 11067152, 337268, 16868039, 3807699, 19995823, 11134360, 19079599, 18014627, 19250508, 18221316, 16924419, 22219405, 9921910, 7973944, 1749497, 625146363352570133, 141837062438105015386772310376906707193] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 1, 53, 17⟩, verify_sound 26 ⟨0, 1, 53, 17⟩ [73876, 22395910, 26345990, 14791691, 23247064, 26611266, 25833489, 1332649, 23463342, 20175044, 14967300, 25417227, 8989239, 22433124, 21399881, 19353868, 5742307, 10716301, 5560977, 14277304, 773577, 6619735, 23421231, 26380489, 24156559, 4599522, 13112970, 19701289, 8838545, 6743087, 20585921, 26716435, 25650881, 20630274, 22034775, 3688881, 1380043, 12754040, 23215793, 82265, 1155284, 11609330, 9968716, 10078005, 5868696, 7613600, 24415604, 16357745, 17045071, 18025954, 23510656, 17620755, 15206050, 4953138, 20120463284647052557592749, 788277249661113046901130532434374415526] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 54, 8⟩, verify_sound 26 ⟨0, 2, 54, 8⟩ [544151, 614597, 21442695, 3629781, 17128036, 18163331, 9213425, 3574281, 18045385, 4235776, 10897600, 1776941, 17619045, 2864267, 21517472, 2374375, 1696879, 19023587, 7723297, 1431338, 13098680, 21055172, 14171377, 10664623, 19535406, 700633, 23494732, 12077105, 4969071, 11819607, 14734544, 12166733, 11187474, 13110283, 16470825, 26726593, 18482585, 2823945, 22621991, 2907428, 21382776, 2930930, 16109848, 11244579, 268440, 6724622, 10552856, 18883791, 14125267, 25271629, 13803118, 9032842, 5330220, 5609576, 24391699, 3779019, 832423386129, 690371864642773590709000860625574050838] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 53, 13⟩, verify_sound 26 ⟨0, 2, 53, 13⟩ [137554, 561608, 12665962, 13178985, 10769895, 12183118, 22566995, 26232521, 20711848, 3554322, 20097700, 7724053, 23215360, 10014036, 15804436, 21586436, 25220557, 16999822, 8560004, 24547663, 16792121, 21704237, 23235603, 5019361, 11669128, 19961623, 21440947, 2349547, 7463634, 16819693, 18517272, 25544998, 13878617, 10203328, 3527187, 9963672, 2804193, 25632271, 5461392, 2855161, 13146464, 177848, 7353384, 6726899, 5645099, 5815406, 25560276, 3876921, 26925102, 5916402, 18948813, 24348240, 9789099, 5557698, 21806295, 18742517479332166371, 93657098202120505627449777722790421632] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 2, 52, 18⟩, verify_sound 26 ⟨0, 2, 52, 18⟩ [661578, 484935, 20491663, 25635425, 20285973, 16820504, 21571694, 3334756, 11181222, 9799385, 12910885, 9909012, 12027565, 18099361, 5846262, 18558752, 3675825, 1497574, 21076719, 667755, 25289767, 22176038, 23085512, 4460240, 25367190, 234029, 5579929, 24652344, 17614472, 476757, 13146818, 269400, 21599321, 24428935, 9088239, 23211593, 6694574, 13220420, 179746, 15795481, 114182, 2789102, 18992431, 14398024, 19406114, 5713428, 10619501, 24786209, 7998195, 16429869, 23541514, 6676275, 772132, 13786374, 667075279395781436829109669, 302131607327645483179626879833360241130] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 53, 9⟩, verify_sound 26 ⟨0, 3, 53, 9⟩ [480564, 633425, 794081, 15868528, 12926057, 17882319, 17253612, 11964198, 22057297, 9642326, 21578021, 20157093, 19631371, 24251405, 4589913, 3845939, 25873900, 2307113, 6955445, 24805898, 1794131, 3180997, 23214865, 19387719, 14277924, 18983944, 21608490, 7385271, 16854580, 2123030, 21371457, 13806738, 23309619, 19185080, 1318064, 25487045, 17959725, 5255718, 21119200, 24955048, 24492464, 3880174, 25940339, 23483476, 22296978, 15504886, 12062360, 2336296, 17611782, 137550, 25498703, 23267125, 2533394, 14975543, 26877041, 17051768, 12851354383087, 1026954178074276864637531712041304642024] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 52, 14⟩, verify_sound 26 ⟨0, 3, 52, 14⟩ [679150, 688839, 444051, 15046981, 25665715, 24722466, 2473305, 8988972, 5355905, 4962513, 26338024, 6701645, 2605805, 22786283, 20978425, 18196224, 10945329, 11806962, 24749251, 12703186, 25579617, 17043510, 6993432, 3705348, 13807988, 21500935, 22766895, 18057356, 9045432, 7456964, 6334181, 9028257, 4829903, 1515763, 14130702, 12182736, 26806574, 21269519, 19019025, 22100531, 11256880, 13094210, 18919109, 26457092, 19567305, 3642451, 25628977, 11720013, 8391302, 25879732, 25338891, 3494600, 645906, 23520742, 13289162, 815540541109842547458, 730068500012217430552669582392484310767] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item12 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 3, 51, 19⟩, verify_sound 26 ⟨0, 3, 51, 19⟩ [282253, 241449, 797301, 15417593, 73295, 7922063, 24910254, 11977007, 307312, 11684308, 4830313, 9659787, 21245607, 4293288, 20232289, 23322701, 7360844, 26840626, 26795618, 12761361, 12105507, 6398544, 22059721, 24396097, 19661068, 15809281, 4659527, 22370391, 12129491, 4627633, 10763972, 12079607, 5539375, 6306466, 10235092, 21046712, 5036608, 24269605, 24553778, 3954740, 13798977, 11723265, 25811631, 16074195, 22612518, 19322420, 10961593, 2367212, 15851012, 820364, 18464928, 23463080, 13109382, 5594134, 4103510507534042129604238998, 950980940584357332573243558503845256497] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item13 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 54, 0⟩, verify_sound 26 ⟨0, 4, 54, 0⟩ [770759, 314480, 103673, 262645, 22844452, 2527253, 18415938, 25701425, 302131, 21201683, 26589610, 19717589, 21725734, 6340151, 23726284, 18997994, 13094617, 20680071, 17246509, 16931237, 2602226, 21087384, 10700935, 19545230, 15246408, 6307929, 11980596, 10999925, 2828555, 19254597, 1807362, 15348390, 25578759, 4860459, 25466466, 23271089, 16977172, 5644886, 20457860, 6578889, 25373941, 23536737, 732643, 8567025, 447033, 1347690, 26529806, 10199477, 22563201, 3616839, 24722956, 5313263, 16035000, 14432306, 20492661, 26714625, 25212651, 6431533, 575789427137925916651797411776798523747] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item14 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 52, 10⟩, verify_sound 26 ⟨0, 4, 52, 10⟩ [596728, 50530, 350662, 559833, 2755943, 8030393, 9840759, 4759152, 23665716, 18551205, 17543240, 25674115, 2922671, 9091220, 1880616, 1400915, 4995462, 20302133, 1747695, 23470547, 17505547, 16889385, 15925556, 13370661, 12240329, 250434, 745681, 17469536, 22237551, 26322344, 3834127, 21810513, 19938892, 5715733, 26697135, 10731714, 19704225, 24818891, 2542702, 4284192, 25709300, 21386821, 23172431, 24135783, 23350925, 1507723, 9653430, 10805604, 7819269, 4966152, 12367365, 16360676, 16028273, 11011272, 19031566, 24153349, 259543109543960, 864594030100506769022124557234996028496] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item15 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 51, 15⟩, verify_sound 26 ⟨0, 4, 51, 15⟩ [699621, 263577, 597070, 602225, 22029770, 17913898, 16919756, 2228339, 12750355, 3660074, 361913, 7659540, 10687168, 4492020, 21792936, 24168045, 5917350, 15918666, 10094201, 20428550, 26420590, 287047, 23648042, 7822713, 6358607, 20612212, 12101221, 14788084, 2635084, 19247608, 18636160, 14826568, 18601188, 9495212, 24371727, 13741828, 23190706, 8532693, 13651732, 9002787, 16817576, 1213156, 4314649, 17257546, 21389494, 10667283, 15326001, 16003521, 23501351, 24322416, 2906324, 18980361, 2537664, 23527915, 21514667, 6500825159063647598249, 184286794595101461082451584897161160181] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item16 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 4, 50, 20⟩, verify_sound 26 ⟨0, 4, 50, 20⟩ [459158, 736596, 386497, 604472, 23251300, 10799909, 22190385, 4829303, 9177611, 17905924, 23498005, 14826739, 26236211, 24479917, 14289305, 26730881, 382186, 24753280, 17210966, 19440367, 24361076, 5654327, 1401942, 443602, 3383695, 20481784, 24588482, 3785361, 18626231, 16173312, 3188454, 16796719, 6316373, 8562305, 12723626, 17050214, 3748536, 15482997, 9215542, 8600207, 15061232, 9820256, 2146884, 20612331, 13707046, 1640453, 25847300, 7083114, 10950001, 17079370, 25202934, 5746068, 22844050, 20004054, 924365360229123090238916919532, 184211674497709474946502500955037129507] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item17 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 52, 6⟩, verify_sound 26 ⟨0, 5, 52, 6⟩ [349305, 435363, 762306, 373768, 669007, 8052809, 7911186, 23421540, 9495974, 16034423, 13419830, 17422584, 15807122, 4733172, 9575540, 7668087, 17603317, 15122817, 12964361, 10540046, 13150424, 12280309, 20321937, 9091169, 12096771, 3933702, 7864825, 6677221, 23279993, 11714050, 25430836, 238114, 20628622, 6347027, 7741931, 768804, 1280589, 5776001, 3553920, 24457699, 20287757, 20241455, 19350537, 19715510, 4606519, 12780245, 23603374, 3789521, 3279498, 6436594, 5949464, 18982241, 2429430, 17556754, 13797583, 6873397, 838885, 68307123, 149354239040069511509964234415510185142] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item18 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 51, 11⟩, verify_sound 26 ⟨0, 5, 51, 11⟩ [36270, 738505, 436244, 834117, 696537, 21774722, 7450895, 8923249, 13650056, 3691109, 17090214, 25924689, 14859460, 23565095, 1131257, 20405891, 20125387, 16560279, 12308273, 14467428, 704071, 16395843, 15741392, 18911765, 21316745, 2925143, 9022183, 1678647, 14237707, 18228391, 14403190, 19680326, 18327809, 24810246, 7821908, 75982, 20366921, 9931459, 1756653, 11995724, 18504366, 25515307, 10719961, 25171619, 13873826, 5625072, 766120, 13840709, 11788769, 5905089, 23607052, 12353667, 9766080, 15468904, 9490690, 25486440, 21395899680577860, 1028200296596811751355279061041925268917] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item19 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 50, 16⟩, verify_sound 26 ⟨0, 5, 50, 16⟩ [217229, 396341, 614486, 434895, 724460, 21727439, 21021867, 10277188, 2720345, 17160387, 25499252, 17575973, 11114945, 12225772, 19220180, 4238898, 9461318, 22166903, 16253570, 24909872, 395734, 6699637, 13707785, 6666538, 1299976, 21381193, 24617337, 4671569, 12170244, 19121155, 3718324, 14320385, 18094892, 24223812, 14160142, 8620042, 177721, 20165993, 18139317, 9209125, 26690757, 25888488, 9687491, 24693869, 5495458, 22371951, 13222359, 20719073, 9060940, 499022, 201479, 23904005, 23717197, 25862731, 26352995, 392157906405094262626435, 11428744421849450176325901580240487499] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item20 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 5, 49, 21⟩, verify_sound 26 ⟨0, 5, 49, 21⟩ [737361, 25906, 285351, 837068, 514409, 17238804, 13338630, 4771527, 24596960, 1751140, 9878710, 5940977, 8526307, 6758827, 12951637, 11767456, 16894511, 16827594, 5027159, 21741233, 430550, 13116657, 8135405, 25893517, 25564593, 17936618, 3445227, 4282688, 5310169, 1686091, 25528530, 7101973, 18108555, 8721153, 6051632, 12367891, 7053107, 5544448, 268327, 6395225, 14227094, 20317352, 12291685, 21281536, 15819896, 8986224, 1711634, 1345955, 12932708, 14338131, 9785728, 16141049, 20580687, 10946354, 15548012028398292111699830198025, 199885559051912698104883870438301918866] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item21 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 51, 7⟩, verify_sound 26 ⟨0, 6, 51, 7⟩ [113958, 413206, 98869, 465496, 377249, 213305, 4721199, 15947021, 10246564, 11288757, 534600, 10684179, 22487223, 14209319, 10508889, 13421825, 20239490, 13082132, 19376421, 21569730, 4590902, 14254538, 24395811, 7081120, 10524082, 11830851, 2787115, 11255911, 25873768, 3973462, 4874635, 3615956, 12590896, 21479879, 824399, 1512054, 681397, 5918446, 12136653, 19973251, 9450946, 5575398, 14988401, 12052180, 24364364, 5975603, 2852342, 15318700, 12849191, 22614795, 26979556, 14404052, 18617576, 18002009, 18947840, 22268470, 25680898, 25376266793, 323256839682912386283014862885930853846] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item22 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 50, 12⟩, verify_sound 26 ⟨0, 6, 50, 12⟩ [787732, 526539, 247524, 659471, 692716, 211510, 12725750, 3942985, 8621105, 11149006, 21521730, 16975205, 10767436, 26416164, 120102, 25756360, 26285699, 21422144, 1821933, 24954484, 15058241, 17114464, 24332322, 23504324, 7817346, 7886328, 1751047, 8825554, 17229513, 4993126, 15488360, 20354768, 18122244, 1875279, 2607798, 19062996, 20387055, 12967603, 9856024, 19638413, 19260025, 13055080, 16026193, 17581239, 5652963, 5865813, 14392721, 10277587, 18514342, 19115715, 3780241, 15449369, 2793998, 21023948, 2364909, 4316169, 364080914059648293, 902946188363060279950984443062074771821] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item23 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 6, 49, 17⟩, verify_sound 26 ⟨0, 6, 49, 17⟩ [699907, 759315, 821844, 405232, 104717, 45219, 18323539, 2895077, 24914723, 26532424, 14802999, 25381893, 14226937, 12600786, 15769847, 4196619, 17924364, 14092833, 16271667, 4439682, 21074630, 16132267, 22263104, 11558209, 19211441, 26981734, 5297555, 25777872, 24699922, 12691982, 21118387, 494089, 2413772, 6634807, 19374731, 12884406, 11854070, 12181922, 23106304, 13421892, 14337316, 7997234, 7964227, 14982681, 23875758, 3658934, 1135888, 22175000, 14309713, 13254663, 14719544, 20388950, 15030052, 8966435, 14893192, 24565210649494466975513271, 610265801269744834465277709713643477012] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item24 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 50, 8⟩, verify_sound 26 ⟨0, 7, 50, 8⟩ [722115, 448899, 71310, 245081, 202347, 188460, 112967, 2318880, 17407555, 4437045, 11014769, 19970326, 15371556, 21273636, 16261163, 13187636, 8718833, 24521300, 2920173, 12667307, 24435474, 9027331, 11802325, 26627173, 475183, 2659687, 16122617, 9987349, 22657184, 21070056, 8598848, 24464696, 21708070, 17192436, 5673239, 24359118, 19702849, 736011, 9878730, 4792803, 22817421, 15870629, 9192098, 14210240, 10536291, 658163, 26781070, 17229451, 6904164, 26926230, 12000786, 2904310, 12305993, 26232993, 6855856, 17532192, 12716664, 467923584152, 171148066278664192061437920884671646073] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item25 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 49, 13⟩, verify_sound 26 ⟨0, 7, 49, 13⟩ [582026, 265925, 735753, 842831, 12815, 509222, 334101, 352464, 7905877, 14373256, 24399982, 14017665, 24459921, 12760206, 15053017, 17011173, 4869354, 4216616, 23142145, 3747341, 20276326, 21741266, 23310001, 13978133, 22326547, 18014873, 19334424, 2733845, 2102608, 1286609, 24136237, 24169580, 1460714, 13274146, 23874568, 11752952, 13083155, 15837259, 5624226, 5869657, 3694193, 480313, 12281121, 10228067, 13950720, 1645285, 19174071, 21142816, 24221127, 18960621, 5460297, 4915436, 15778441, 23268112, 15328678, 3294560, 29476289443137277415, 50533250210251925900525618631214052852] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item26 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 7, 48, 18⟩, verify_sound 26 ⟨0, 7, 48, 18⟩ [640505, 728585, 799203, 635083, 774499, 753734, 427461, 23453940, 14817867, 6409741, 3724617, 2836590, 21271565, 6794777, 5449749, 24425849, 25614805, 25938312, 25837154, 2481832, 19205524, 12586233, 11309624, 23568113, 18043956, 6346760, 15250093, 3421925, 7096622, 9114346, 10552487, 9018945, 14260874, 23692428, 8520144, 26297582, 4281647, 7429621, 510769, 12813646, 637202, 22171289, 11113996, 1840937, 13746233, 15773224, 26952424, 20981096, 12658213, 7770624, 15482386, 22386320, 5587734, 19303044, 7015561, 391967929257140969694368847, 768966215842297141341020622977758702293] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item27 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 8, 49, 9⟩, verify_sound 26 ⟨0, 8, 49, 9⟩ [110224, 561518, 645536, 294993, 501987, 689344, 695884, 575830, 4495636, 6787700, 10192309, 12587686, 6817266, 20986953, 3189248, 26489383, 2135383, 16847980, 7122980, 18457251, 4674905, 23902308, 16953668, 13912132, 6039815, 25433297, 23280370, 14732528, 25250932, 243350, 25224567, 19014345, 24554809, 3915402, 20716939, 18925198, 187922, 14990744, 20689541, 16567053, 6734103, 6636962, 21725753, 8754979, 20473257, 3868018, 4447928, 14241870, 15959313, 9973447, 14957920, 20144237, 11123081, 10574592, 16419222, 14921381, 20420309, 19072663707941, 237497894944899099687346363073894758733] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item28 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 8, 48, 14⟩, verify_sound 26 ⟨0, 8, 48, 14⟩ [511687, 746952, 89906, 732973, 660142, 200485, 557801, 262790, 16045421, 26433025, 18003169, 7942169, 19180134, 11293376, 11718401, 26795792, 11258637, 5282562, 5639406, 12013233, 15879415, 11613236, 10706440, 23663857, 16569457, 15247469, 8498925, 20334221, 18258436, 1747602, 19571498, 19925121, 8964472, 1456137, 2152649, 5360143, 11936992, 3289363, 122480, 9617817, 2309767, 8993505, 22260184, 15776458, 10628706, 2513583, 20240916, 8905410, 19019887, 6436363, 7608044, 12026281, 2760857, 5264788, 6034165, 17031459, 173069162357228647168, 1044266498452176033013304604668865980451] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item29 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 8, 47, 19⟩, verify_sound 26 ⟨0, 8, 47, 19⟩ [274546, 216181, 545158, 353001, 116327, 803974, 244996, 548398, 2540759, 19073423, 14243525, 19406585, 427314, 18539129, 24297269, 23375370, 14756001, 26319114, 17174837, 25428291, 5450868, 11550839, 9115991, 23890695, 23536171, 9977169, 9684153, 24165940, 19282277, 4982165, 17040708, 10933010, 11974760, 4230318, 3441142, 25596268, 5867145, 13306085, 7389344, 13871769, 8474324, 24565068, 4834063, 7952808, 12204706, 23626529, 12589513, 24754980, 2136553, 8015257, 20207083, 17907442, 483701, 2101844, 3587680, 25006993796936877530991559364, 347810407673420357384824768372524459225] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item30 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 9, 50, 0⟩, verify_sound 26 ⟨0, 9, 50, 0⟩ [142132, 377176, 116153, 333379, 366221, 831984, 472769, 612679, 494817, 20593942, 22131846, 8072272, 24465960, 20629765, 26493669, 12732950, 12093609, 5293294, 9176487, 26594775, 9948278, 680360, 8753260, 19087968, 7836373, 26524181, 21692617, 4278560, 10499265, 21346630, 18175236, 17079939, 14962466, 18030697, 1678089, 254691, 24722195, 15817158, 23871033, 4834990, 12880544, 22381719, 4512821, 526127, 26815886, 13213414, 14146949, 12659120, 1652468, 10904114, 20239850, 5260739, 8455572, 6667446, 25776192, 5791846, 22208589, 26225892, 2339383, 622749508996674626342325669696453586656] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item31 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 9, 48, 10⟩, verify_sound 26 ⟨0, 9, 48, 10⟩ [481584, 626372, 16821, 43780, 536756, 12555, 427817, 316738, 416329, 20228501, 3675924, 6899310, 8901312, 18485509, 5720502, 25599378, 16471121, 22254328, 7819567, 14764545, 13810884, 15076721, 8477905, 22161616, 25273803, 5949687, 22129387, 26317335, 5629606, 10966770, 24554019, 16357429, 20152983, 13748386, 1222900, 8492045, 12036114, 17130699, 15748825, 25465218, 11945396, 20360421, 26888232, 16344578, 26631438, 9801798, 482788, 26647313, 25799727, 17401231, 1775719, 21604614, 2335488, 25895532, 23159825, 26363175, 24675616, 519234174715939, 990515774319736770217238315650056962817] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item32 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 9, 47, 15⟩, verify_sound 26 ⟨0, 9, 47, 15⟩ [471745, 119061, 626016, 144393, 796245, 532068, 264419, 721552, 248587, 4967864, 13753409, 18882928, 22364590, 16352845, 1550023, 11966003, 9215472, 23505187, 9871571, 25409893, 25205203, 26632754, 11099396, 9115791, 7115136, 12028054, 11058978, 13242383, 15343158, 9986318, 22799973, 16863269, 22260102, 13873460, 24171892, 8438794, 12695627, 25516706, 11310292, 11749783, 12655123, 16401702, 5657607, 2549248, 17253473, 5524118, 9616181, 14401286, 15011351, 3747129, 17978984, 25937718, 10668115, 22522065, 14685304, 24413319, 115958334157884281015, 286201716013393586108206356200116262371] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item33 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 9, 46, 20⟩, verify_sound 26 ⟨0, 9, 46, 20⟩ [704738, 838731, 795045, 779662, 712995, 331896, 628997, 113799, 347495, 2884972, 20069169, 8477327, 24545621, 12236009, 8506871, 24911397, 1715341, 3613776, 9947204, 12705128, 21439056, 14204683, 410659, 20973623, 9972950, 285485, 6066726, 1886357, 23319310, 10066981, 15116496, 18200770, 24464140, 15779946, 12146149, 23178256, 25802449, 25887949, 8033870, 4243628, 15929366, 26494548, 4729108, 13322261, 7844151, 21308460, 24761792, 20471342, 19630726, 26920224, 6299433, 16175712, 3981702, 15030434, 10657025, 498024434730189312491386211882, 520493104106013103929261677445872007219] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item34 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 10, 48, 6⟩, verify_sound 26 ⟨0, 10, 48, 6⟩ [216485, 710968, 214123, 772102, 364760, 472114, 738976, 647489, 577706, 199278, 18068779, 13764648, 2448921, 24814631, 3983894, 19027139, 8765617, 9982691, 14012047, 17021732, 16078224, 19169451, 7940396, 13345432, 14764293, 4688657, 10511859, 1859024, 14728745, 23143641, 13311748, 25268453, 23338638, 1782871, 22632935, 154983, 674280, 15740579, 21696778, 3499696, 22649966, 13239503, 26771528, 4239155, 469197, 7672457, 14162563, 19267685, 20492560, 15489196, 14455893, 2646449, 24946272, 1232625, 19083597, 16422199, 16523723, 26259540, 113629800, 825168999160923496950960262190672925731] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item35 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 10, 47, 11⟩, verify_sound 26 ⟨0, 10, 47, 11⟩ [350249, 564904, 513731, 702848, 612614, 470777, 177890, 345827, 52331, 411795, 7385284, 5935512, 4731137, 8981671, 9536691, 18552339, 14460641, 7346262, 15441257, 11621478, 8858115, 9189940, 12891767, 2497960, 26416619, 22331405, 6836334, 15205965, 16127257, 23874092, 24797504, 592180, 11155461, 7464482, 6936353, 16290218, 25385393, 145657, 8740427, 512802, 22073578, 1846666, 17022696, 4276664, 20301095, 20276628, 16374413, 24923396, 4708724, 22562999, 25242197, 19932642, 26819268, 4317195, 563619, 22578662, 12081445, 27569470908602160, 555677816946635968264316206147943117483] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item36 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 10, 46, 16⟩, verify_sound 26 ⟨0, 10, 46, 16⟩ [106016, 419479, 121324, 243061, 309368, 596577, 599779, 540205, 366131, 287436, 13751841, 278247, 22515990, 24745490, 10895669, 834319, 21299811, 26949263, 26452490, 11211575, 5572373, 19350156, 12095704, 8763714, 19310201, 13279854, 18879798, 7850358, 4620935, 24313941, 4541952, 12656228, 17605655, 16815544, 4249783, 19455010, 467755, 21063334, 25829538, 8434455, 16866659, 13142310, 15917289, 9841716, 5843139, 10730019, 8829059, 5441895, 14750369, 6820129, 22658381, 26647011, 5722732, 23277201, 16174786, 18107146, 28972166033353382254102, 997861037766631690182798764647761333325] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item37 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨0, 10, 45, 21⟩, verify_sound 26 ⟨0, 10, 45, 21⟩ [531223, 345127, 58948, 808225, 215603, 829509, 418368, 35338, 599746, 722355, 19139973, 10649843, 8029368, 757521, 9921004, 24203473, 5785707, 15012108, 2361063, 12933657, 3844310, 4427567, 26877289, 25693364, 4393248, 10784205, 712299, 14211444, 23520462, 484589, 13308338, 11163663, 8859207, 18923786, 2657924, 6559439, 12029367, 1153388, 2576139, 15773474, 26492469, 2727960, 4576780, 23351815, 10110355, 19529941, 21598956, 15208753, 8953303, 13811211, 25466541, 24788601, 2100853, 24418735, 22168750, 7663572730907733972888966933221, 815119862757103119981852473612251052673] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item38 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 55, 8⟩, verify_sound 26 ⟨1, 0, 55, 8⟩ [23586, 25547287, 21256361, 7684908, 499886, 20996246, 21300593, 22646152, 16943912, 15094391, 15766260, 3335815, 17470499, 11265711, 16517833, 7423245, 9522634, 4830953, 6809176, 11778489, 15479282, 25691606, 22332811, 7481366, 5017291, 23504243, 14799921, 2795724, 7052577, 2430436, 4896102, 3427494, 24611474, 633264, 9459417, 3508429, 1465901, 19403209, 17031279, 5913100, 20221497, 21416614, 16310887, 5247569, 564808, 14943846, 24822976, 13305056, 1644856, 2528608, 23291218, 8729272, 8173928, 13172836, 16851691, 6049906, 573731649011, 768902869577586086906551791673308404203] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item39 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 54, 13⟩, verify_sound 26 ⟨1, 0, 54, 13⟩ [25998, 4667120, 2138326, 633269, 19312133, 5913257, 9061880, 6008099, 3759889, 2732530, 19681569, 20485473, 6463905, 26257809, 11948515, 17475865, 25893934, 19698697, 18898422, 11218130, 12131778, 5033708, 10195600, 14429664, 3914246, 7442744, 23252320, 1605909, 7865440, 12631190, 7752207, 26943875, 14290195, 3594798, 20975975, 22614787, 11814649, 3887178, 16802178, 6734602, 18066229, 20424020, 9524433, 7621273, 2658647, 464646, 16180234, 20157494, 15061193, 2306361, 20711696, 5312757, 20634054, 24349158, 16421285, 18826640302897421996, 1023037296494172632600685678985547957621] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item40 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 0, 53, 18⟩, verify_sound 26 ⟨1, 0, 53, 18⟩ [11649, 24172913, 17177159, 8141473, 13639152, 12732120, 1854093, 15312618, 5638182, 26477203, 23376130, 17456210, 18918020, 4408429, 3744950, 9929520, 7450085, 26956262, 26446030, 10661398, 3654916, 16471362, 16351393, 11691127, 1368676, 9024238, 3627592, 21070024, 15353522, 6921485, 22208784, 605860, 308465, 11012274, 11112108, 16165676, 7683861, 24359014, 9166859, 6947946, 25617702, 15256994, 17245733, 26916020, 25498115, 9783042, 11778069, 23223976, 26265163, 26774135, 9689492, 4501122, 4666744, 5997075, 851558881551035597340838566, 883280240405367518622863062165193735303] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item41 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 54, 9⟩, verify_sound 26 ⟨1, 1, 54, 9⟩ [22115, 446535, 1153686, 21086924, 16340753, 10602912, 20387330, 5586645, 4918816, 6905160, 10523182, 9548257, 6004305, 23635626, 6349271, 24205572, 12870256, 1446128, 15083252, 22033197, 26433264, 14109316, 16174635, 11131906, 9937477, 17091288, 24681480, 13721616, 13272491, 10257099, 26321526, 18255082, 26249701, 8753447, 22157864, 23232622, 21323987, 26885653, 22401294, 11548897, 25331916, 11612323, 20177376, 24946895, 6476064, 8464077, 10800932, 8445349, 25279723, 21022872, 6671502, 19240172, 13975753, 12372759, 21514321, 26689679, 8436812134489, 374220744792284478986432413162073799024] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item42 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 53, 14⟩, verify_sound 26 ⟨1, 1, 53, 14⟩ [4401, 335668, 18484563, 9178295, 23415588, 1199371, 20130093, 11968537, 15369387, 22093440, 8137141, 10034649, 301223, 17489142, 11779856, 3523797, 25539250, 9231878, 7921968, 580267, 14468431, 14704836, 3187949, 5848213, 22650008, 4307378, 12911705, 15281282, 23728131, 5321337, 12159535, 5963860, 8733475, 9059505, 20669153, 16824083, 16801396, 9111093, 3659858, 4969032, 13076912, 7056182, 6751634, 13262887, 23365900, 5553902, 9800014, 18589059, 6373953, 24566220, 398607, 6961932, 16922158, 6297187, 8447472, 200188609388709258922, 863476704956892257129243281227982362081] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item43 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 1, 52, 19⟩, verify_sound 26 ⟨1, 1, 52, 19⟩ [24336, 409198, 15406119, 9091224, 6333943, 4706727, 15208070, 26433637, 3662180, 6555660, 13714570, 1854667, 19978892, 10204163, 18243247, 24364227, 24798218, 13742384, 26648689, 8735505, 26577198, 23705264, 22272128, 13111946, 8996139, 12862261, 759303, 23860594, 20012288, 19318407, 179572, 1746551, 1399139, 14421582, 26713194, 5854766, 13852982, 1336461, 13312226, 2771684, 10574643, 13404619, 5908263, 15782418, 11774129, 2797157, 14695768, 22807082, 1189072, 15355425, 5458060, 212050, 20633616, 8561907, 26232193354013074531333717252, 76744357606130454376388678598576320002] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item44 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 55, 0⟩, verify_sound 26 ⟨1, 2, 55, 0⟩ [13971, 278606, 330928, 13277302, 9014873, 26390775, 7677440, 16392755, 4856333, 179458, 22780073, 23159335, 471595, 26664588, 14799147, 24677760, 12722217, 15750418, 14353803, 13682698, 7986276, 4557202, 1868326, 1291938, 6645293, 25277932, 25674935, 5023174, 16499317, 21584485, 25703154, 24390404, 11164023, 4722479, 21015217, 20715776, 26950739, 10572306, 25638485, 11746352, 13654277, 25431077, 7822642, 2316466, 20273444, 4200842, 3856937, 2273033, 7431528, 25216077, 1194517, 14851860, 16043466, 8043216, 1533579, 15967235, 22169163, 26430823, 774001754370584494129129812363555547694] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item45 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 53, 10⟩, verify_sound 26 ⟨1, 2, 53, 10⟩ [10787, 80230, 49643, 19926820, 4792332, 8146649, 7687637, 23506478, 15212169, 24171267, 20195813, 11559972, 24956397, 13805326, 24588527, 24792256, 2279816, 11319393, 26595042, 543045, 17417463, 1652757, 21153037, 25211200, 7099542, 18146950, 13786297, 22330486, 15930593, 133462, 11185670, 669959, 17515529, 25741960, 1492450, 26629542, 5659992, 19387961, 11767394, 25545378, 2532466, 3432208, 5947811, 12793897, 22656582, 6401316, 1776934, 23658569, 4479152, 25678540, 17972481, 2330964, 10067543, 10936462, 17051276, 12665475, 624171765062124, 231593334880760071666787565176066781793] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item46 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 52, 15⟩, verify_sound 26 ⟨1, 2, 52, 15⟩ [6720, 25762, 442375, 25235656, 2589845, 19339351, 22220114, 26369672, 12255416, 20367143, 9886502, 26612077, 10083726, 14689613, 21078703, 5287731, 21781862, 7690455, 20287028, 26908210, 22401473, 2349329, 24662737, 26514850, 16852719, 20406479, 11767183, 10885744, 23872705, 5645367, 25170339, 13672774, 12822008, 21217641, 3879600, 4934024, 19383330, 20200768, 21127786, 22746695, 19013392, 15011941, 17972640, 25759477, 18918153, 3158094, 15502823, 13905300, 7398920, 18452949, 5592368, 10174865, 23154739, 5621192, 264535, 28093440977466058442254, 989720308575191536476732874253640533773] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item47 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 2, 51, 20⟩, verify_sound 26 ⟨1, 2, 51, 20⟩ [6849, 476939, 331815, 19257985, 23185865, 8053801, 21764718, 24426283, 11096153, 24779893, 3710123, 11193856, 3639351, 26748581, 2364960, 25905961, 13229298, 19966225, 17565238, 23415833, 8983860, 1422440, 21301679, 15025512, 16860901, 8906200, 14361265, 4402424, 170328, 13883896, 672213, 7974031, 18036460, 22743250, 19026040, 16875915, 9856623, 14833132, 3325476, 4958608, 14164206, 20097315, 12760326, 7429568, 17539477, 12630178, 21372045, 26420292, 6310452, 2458035, 25867863, 3490273, 140918, 6416111, 503153304881984813245202748004, 735813940781361874869594788742141526265] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item48 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 53, 6⟩, verify_sound 26 ⟨1, 3, 53, 6⟩ [23730, 246457, 468135, 739853, 1674658, 22749285, 7851218, 820519, 18655350, 7386487, 22137199, 20584920, 19016748, 409751, 8595152, 6346097, 8722124, 188900, 25451968, 535939, 5279091, 17402401, 20619438, 6433432, 3944079, 19938852, 15425576, 13816518, 3724695, 383601, 22817476, 13043178, 19573481, 6399596, 9571981, 7738147, 19534082, 17112441, 25561329, 10499634, 25482663, 26942735, 16449751, 1818708, 25939757, 11609640, 712329, 15046041, 16034348, 2118149, 15283522, 15257845, 19162191, 14387972, 7129130, 9967801, 14262926, 474028528, 896814983378773895802169760441115747686] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item49 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 52, 11⟩, verify_sound 26 ⟨1, 3, 52, 11⟩ [20591, 706980, 724267, 460045, 19143339, 15436268, 1790406, 3355344, 19641017, 23249400, 21369034, 18200650, 9622648, 730543, 13971714, 21111480, 14385699, 14864100, 1611145, 14682698, 20225775, 25503462, 17598758, 26883242, 11822242, 18657031, 2326740, 18981633, 22464202, 20205813, 17548786, 25814028, 17188993, 7767215, 11586765, 14418451, 373348, 10007342, 8560142, 6018083, 16007819, 10765920, 23892493, 21030098, 9934928, 17911012, 5623494, 3477863, 14920419, 18438232, 10098240, 3154681, 25930852, 17483224, 19126953, 1304042, 1550472946778799, 1027511141413752252135983546764715185618] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item50 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 51, 16⟩, verify_sound 26 ⟨1, 3, 51, 16⟩ [5872, 286375, 18900, 144470, 9086160, 18242694, 12303688, 11639384, 123533, 14196293, 15013568, 24580482, 9056470, 18629199, 2609321, 16048300, 15121625, 23549140, 2148650, 25900616, 25418754, 1330487, 643311, 17470675, 19996355, 21281401, 25202912, 23704779, 832741, 4773651, 2677870, 15263211, 10684076, 5329039, 4201226, 23114857, 16785511, 19616898, 22462595, 14406187, 26616874, 25679212, 20502871, 20264204, 1288303, 1524083, 4805641, 19546411, 12824374, 3748377, 26259909, 2796121, 26482217, 17869960, 16892938, 42071460435286693061104, 448727635127829802162369725435731874868] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item51 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 3, 50, 21⟩, verify_sound 26 ⟨1, 3, 50, 21⟩ [9368, 177602, 634959, 581824, 19195124, 18883085, 14802068, 6907497, 17946997, 15248055, 20625698, 4570841, 24450537, 22289112, 1152562, 13275220, 4693555, 22074105, 21284224, 18966154, 11576557, 17546638, 2350090, 1853581, 4403240, 90635, 18095215, 22029712, 4661424, 6963434, 19567971, 19927604, 18258006, 6670817, 11317494, 10792737, 1822065, 24300812, 8491730, 16551306, 5912038, 1297744, 8034834, 23466222, 17424544, 3843507, 9156367, 14372970, 26379984, 9114872, 3362264, 25191691, 13646178, 14715622, 10240820414160566068255422755188, 628996247887337853922796347344214535922] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item52 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 52, 7⟩, verify_sound 26 ⟨1, 4, 52, 7⟩ [24882, 511725, 838979, 56524, 252718, 836866, 18501007, 8554548, 7423137, 21577495, 5579797, 11178529, 17214944, 15020201, 25205349, 5364064, 20633736, 2514741, 15808904, 19695213, 25741544, 26632436, 13162532, 3548533, 10630228, 22627021, 134354, 24414820, 22588559, 20292174, 25795597, 18993601, 5496496, 3190286, 10718758, 26661642, 4850281, 7126667, 9962998, 23159302, 13304021, 412376, 4283929, 13115851, 25531972, 3589744, 24580293, 9551089, 6728238, 22260856, 1311181, 23730661, 757002, 21498665, 9680149, 24385839, 24480082, 5861884153, 153786477136512334225062032041080872480] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item53 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 51, 12⟩, verify_sound 26 ⟨1, 4, 51, 12⟩ [7248, 108748, 608013, 630881, 164643, 6796950, 11043479, 7381525, 24740515, 1524820, 4858083, 25906535, 10268344, 19029510, 2589409, 11719203, 11320004, 12095542, 14862564, 349256, 17181300, 13739392, 22421670, 11087278, 14925312, 9078198, 9528740, 26986183, 20121380, 8544465, 376999, 12952148, 2567670, 22798354, 24722989, 18139957, 6602135, 22753897, 23399186, 12825921, 26791336, 3876591, 4888256, 20723929, 10651792, 8598615, 8021513, 15271939, 3363160, 13141294, 21272163, 8900120, 21338255, 2496267, 24597989, 13189176, 551958634340648121, 710861963135314743949154316699346372163] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item54 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 4, 50, 17⟩, verify_sound 26 ⟨1, 4, 50, 17⟩ [16097, 602624, 757874, 211320, 98442, 1608374, 22777065, 21467436, 6335093, 3508529, 8544307, 23466343, 24322168, 26346604, 12602833, 22636173, 20099847, 378602, 17979417, 19082625, 25806098, 10666705, 14931318, 1429232, 7935533, 24351246, 795010, 26595530, 26498598, 4823573, 21141806, 26295553, 12036744, 9626273, 21050407, 10049707, 18323872, 20327188, 5483193, 2827699, 16168981, 21522153, 24526349, 19553070, 2150423, 8169072, 9787664, 2284814, 8567554, 3783861, 16455751, 14454072, 14236790, 15024708, 13734920, 24829040552237657930019267, 909493511155942343212186993441552897070] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item55 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 51, 8⟩, verify_sound 26 ⟨1, 5, 51, 8⟩ [2417, 107309, 220673, 834688, 45202, 558862, 7038242, 18426099, 23345528, 11109664, 22162126, 12817189, 3159343, 24749699, 6469156, 10525967, 9684373, 8931718, 22593152, 7424180, 11851829, 14892640, 21345892, 25273863, 3779830, 21255664, 5737130, 13120558, 4513229, 23483152, 21706327, 5771051, 15353177, 25810671, 4933870, 20758850, 23246965, 10954120, 22551186, 8097839, 11749128, 12078340, 26627538, 2893376, 16450316, 167238, 2856708, 8179781, 24521009, 5518547, 3703531, 26779682, 26436023, 2621933, 12257664, 1153701, 9143666, 729191033485, 1049801482394725098635927330806735025495] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item56 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 50, 13⟩, verify_sound 26 ⟨1, 5, 50, 13⟩ [17522, 112967, 85220, 241391, 320641, 656172, 4927149, 23896578, 6628441, 24729363, 2370679, 8859718, 13216388, 3641958, 11963032, 11282084, 763330, 23566096, 12104385, 6767629, 1229207, 15750868, 2679047, 9053898, 8078528, 17971209, 11189602, 19323096, 5848098, 5549526, 21729473, 3774184, 22552197, 1614531, 22413890, 4501874, 6693483, 26656975, 19215988, 18326644, 4293131, 5715238, 21791982, 13369618, 26981866, 24813361, 8150226, 26579987, 15515698, 24364656, 15470259, 12750346, 22072808, 5677098, 1495566, 16125368, 12166233851097670336, 283737366521932795559316605694462001524] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item57 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 5, 49, 18⟩, verify_sound 26 ⟨1, 5, 49, 18⟩ [11442, 48824, 298177, 310296, 597177, 581967, 23509523, 1127018, 21509674, 18043464, 11624868, 12235872, 2245751, 14394151, 22331507, 26323692, 8849749, 21436900, 16961807, 21092937, 9810030, 17195623, 6478112, 4537004, 22614113, 8542247, 7834135, 17163464, 11214380, 16157251, 153398, 25534118, 14466452, 26877075, 25347367, 25715784, 6684906, 20386528, 19980081, 24746353, 2824948, 17891798, 21776849, 25637047, 16102675, 22753539, 16835876, 19993929, 9616983, 13684746, 11638017, 5669429, 833586, 19420230, 23871115, 364618322874713179794080902, 956697591686736485743376505047969371764] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item58 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 50, 9⟩, verify_sound 26 ⟨1, 6, 50, 9⟩ [23718, 137653, 754289, 789989, 316530, 445056, 630570, 26516115, 5809588, 17934603, 11965176, 11852916, 23763726, 23862754, 19699766, 14204118, 12259570, 18956490, 827601, 10241249, 23249672, 13212005, 23420521, 3153977, 11996601, 13917674, 17257229, 5019059, 16028723, 19635630, 17082934, 15384677, 13273321, 19663119, 7700686, 3292203, 25175498, 12314323, 2734122, 3773513, 25869953, 5850240, 18107041, 17140104, 20621456, 4867467, 7616576, 21511879, 3887841, 11149420, 6700050, 693482, 19017968, 26751759, 4229934, 13059767, 1462349, 23369008808345, 908503622474582855957738930409363806311] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item59 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 49, 14⟩, verify_sound 26 ⟨1, 6, 49, 14⟩ [1128, 199853, 714095, 510504, 626404, 349801, 73461, 9160336, 15326386, 23893319, 14342659, 8392933, 19672244, 2665526, 16814898, 10209688, 15030563, 17472947, 12259907, 23536005, 8644149, 22486309, 14898315, 11833666, 1850086, 12896483, 14441099, 19087106, 21245603, 6457732, 21300663, 13933103, 8837138, 1459653, 2245395, 19926567, 25931136, 26435920, 25847268, 208111, 20276294, 1737154, 2754000, 11544976, 21444396, 2591885, 9976881, 26981075, 21595936, 2407767, 10096921, 11097873, 9029318, 17220768, 13655090, 16363764, 889704479781982512135, 729031065704608547934764299355449729088] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item60 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 6, 48, 19⟩, verify_sound 26 ⟨1, 6, 48, 19⟩ [23992, 792054, 212624, 725363, 333312, 275790, 182823, 23135765, 12323336, 4449655, 13943136, 16909522, 20389217, 20755524, 16440641, 26327724, 23258848, 17618094, 10164780, 6591608, 2285031, 23528714, 15873608, 8099989, 25835601, 19602849, 26363318, 4500076, 787860, 86563, 17282695, 20160518, 3465907, 1710407, 1345749, 181993, 18108777, 3202669, 7749193, 10592656, 15471241, 3357252, 13194519, 22451569, 20007668, 22137642, 13053504, 2613834, 3637814, 16069395, 8480051, 21797251, 24194768, 472437, 9225829, 30957096586851660310899765615, 240018801091750270536683065104398007073] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item61 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 51, 0⟩, verify_sound 26 ⟨1, 7, 51, 0⟩ [17834, 176802, 432804, 407969, 197920, 512109, 819336, 281771, 15014705, 12074035, 26727437, 12240014, 13910123, 9576119, 6409602, 3970097, 8993795, 20594904, 23219623, 11081013, 9122900, 15945226, 25626753, 14959826, 11557639, 537234, 26828906, 5034744, 18013586, 14724310, 5909635, 9772046, 3548231, 24564910, 23895331, 16500118, 14435977, 8438572, 573204, 15996683, 19635817, 8739367, 20000341, 16377571, 1396258, 19026375, 17541508, 10498260, 10175160, 22305998, 24263979, 24168512, 15325763, 12275769, 15974821, 9642064, 25695554, 26302517, 7757829, 525763925899958373742789428625778793551] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item62 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 49, 10⟩, verify_sound 26 ⟨1, 7, 49, 10⟩ [4716, 636976, 14937, 674294, 451755, 500396, 58616, 807465, 25280930, 4433366, 8873076, 10145572, 4994754, 13976338, 22485802, 6886031, 15012099, 12665070, 12226025, 15466580, 536361, 1194356, 22528823, 13945952, 19125379, 15212741, 14200836, 6695072, 1154227, 20718383, 8815863, 11590216, 19420332, 20486218, 10175205, 763094, 21421145, 17867079, 22233377, 7771411, 12133696, 13375907, 3917494, 15772395, 7705324, 7406984, 6329419, 284847, 4762246, 23414865, 16539234, 18633746, 20656768, 23449223, 12326001, 16059607, 22462009, 330425509791170, 234130036508018607288919370150185372980] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item63 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 48, 15⟩, verify_sound 26 ⟨1, 7, 48, 15⟩ [2473, 99893, 76210, 212228, 179936, 779751, 21721, 38471, 3713800, 24760648, 16886802, 21521954, 16977706, 20458693, 18296493, 16421484, 11077397, 15370278, 10258452, 8404121, 10215665, 8830658, 14734029, 21767372, 22616481, 18228823, 17586764, 26391670, 2237487, 12867719, 4733204, 17532239, 16113297, 7515699, 2628870, 8036409, 5647414, 16403203, 3396402, 5577417, 15008516, 24252013, 19342353, 17505589, 7417995, 23761998, 14868563, 9021585, 17091944, 21443373, 3910016, 24535654, 16529427, 11960536, 3330409, 19972118, 15516442826104139877703, 585575074539509409183716317201801224368] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item64 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 7, 47, 20⟩, verify_sound 26 ⟨1, 7, 47, 20⟩ [19211, 185843, 430282, 211287, 660259, 806240, 239400, 542991, 25277007, 25245478, 10804800, 6734191, 18633509, 22321881, 21567553, 17966435, 13283114, 16081657, 8536450, 13802131, 14368928, 10772641, 23644597, 14800656, 7997571, 319545, 20128449, 17544564, 19187502, 18107682, 23145063, 22262032, 16037334, 16899616, 16172663, 200300, 18230506, 15387337, 25890116, 2593349, 5589103, 11998856, 19695841, 5605399, 26460243, 24790471, 12624548, 21696972, 22068465, 22647008, 14729556, 14945299, 12296214, 24159404, 25565229, 557893285210778721567217593495, 387023976552632335267953409947343635244] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item65 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 8, 49, 6⟩, verify_sound 26 ⟨1, 8, 49, 6⟩ [12433, 581397, 266954, 113156, 530551, 592374, 212241, 399669, 591572, 5489058, 24773061, 6049145, 21170488, 10898887, 13644551, 9782033, 26230450, 11699287, 7492886, 4996398, 1411800, 26528204, 6638005, 21114145, 4233666, 22134291, 16386561, 2345480, 13347595, 12010816, 17086144, 3448490, 24828521, 7392471, 12833123, 26298064, 22843584, 17180291, 9609796, 640055, 8643918, 25171654, 3794413, 12148182, 21536362, 9225389, 121218, 24628889, 5879436, 18262191, 3978450, 5913347, 18428395, 16060423, 1330261, 26419297, 4645143, 1486510, 184918034, 312625172576001990369649869645536330275] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item66 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 8, 48, 11⟩, verify_sound 26 ⟨1, 8, 48, 11⟩ [25204, 47114, 78470, 505479, 306584, 382038, 181323, 109801, 239735, 15344332, 19455626, 3727630, 13669664, 9161735, 16901675, 19713350, 13797713, 6316471, 22317831, 21016354, 21285571, 25710614, 4751480, 17379332, 9635044, 540226, 10749452, 8890508, 24493077, 14378377, 10280335, 2250113, 4834785, 14860053, 20304044, 4300200, 19666176, 7918288, 20157965, 18515574, 11216622, 11679520, 6824492, 11035831, 5454435, 7101973, 3849953, 3356008, 22372406, 12125486, 21564921, 20616911, 8468633, 4410546, 9013490, 15213901, 15407911, 2729736745991319, 199690683898351923211352869279117085172] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item67 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 8, 47, 16⟩, verify_sound 26 ⟨1, 8, 47, 16⟩ [24737, 41540, 514712, 321264, 766434, 407563, 231214, 562998, 344551, 12836133, 2308246, 5843085, 26659051, 18156715, 9178539, 18448564, 3753216, 22319769, 3677335, 23664917, 15328274, 23114003, 6803891, 9060505, 5790039, 15224107, 7101793, 19700468, 10669101, 13275219, 16844264, 8053152, 14729890, 17904323, 6671840, 19255413, 26779394, 5460278, 14851722, 7772275, 16503850, 2462474, 9142570, 26611728, 8501925, 17877069, 6828617, 22403840, 2409940, 24551569, 13384384, 25464305, 4695427, 14180943, 11640623, 22653318, 544586782224041821019208, 269546475157151665840088874265088483940] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item68 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 8, 46, 21⟩, verify_sound 26 ⟨1, 8, 46, 21⟩ [11864, 306418, 427816, 516787, 414289, 678192, 104768, 436532, 307479, 9048309, 22036545, 7803632, 7682693, 22602852, 24943651, 14947104, 6016192, 12306932, 1544910, 6966377, 18014925, 25598338, 23649480, 23397504, 6465327, 11110866, 1215942, 11814190, 16822445, 7904054, 13703843, 8918735, 7842818, 2594603, 10669348, 26749666, 7364712, 576553, 10893986, 18331246, 3869319, 16503331, 10753621, 12698322, 24914734, 11978897, 22436473, 2713001, 18618945, 5726731, 1843220, 22446487, 4740467, 6831499, 12738803, 14817810094876398830068305600580, 393078381739843740708927749026818901327] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item69 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 9, 48, 7⟩, verify_sound 26 ⟨1, 9, 48, 7⟩ [20484, 793010, 120889, 728152, 394418, 769536, 594697, 790129, 8747, 545139, 2463238, 13779528, 21808202, 15863545, 13370663, 25871959, 9218596, 18144918, 12667221, 1605798, 2786056, 5748055, 14276048, 10269706, 6399150, 10618920, 12884246, 12060388, 5322865, 10064320, 17538211, 19075745, 18983988, 6708303, 23144112, 5686666, 7484025, 8502967, 613049, 23442212, 21255529, 2742452, 3152589, 15277068, 25552591, 26391026, 22467333, 17086732, 15440193, 17611170, 20200692, 9940717, 23552608, 18318439, 17047306, 1685831, 13998759, 21482819, 21696327121, 815164104153357412058501410164621220407] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item70 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 9, 47, 12⟩, verify_sound 26 ⟨1, 9, 47, 12⟩ [6305, 773188, 731138, 832802, 828899, 50258, 330147, 775569, 643329, 579973, 6677230, 10068785, 22623889, 9833234, 2282219, 16857312, 4611235, 10703919, 4758861, 5940751, 7997650, 19038499, 9197937, 25865509, 9472248, 11675824, 7489797, 24129575, 10522387, 14837228, 13818542, 14949733, 24565903, 7093795, 18286386, 3818176, 6303222, 16004467, 23894753, 26916384, 9593255, 11147889, 17173970, 15305994, 7979340, 18899479, 9916806, 22525536, 3874608, 10118487, 13370888, 4890118, 21773099, 21584320, 11947720, 4463072, 11086965, 759406341885912808, 553294686484273537044725863361216340518] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item71 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 9, 46, 17⟩, verify_sound 26 ⟨1, 9, 46, 17⟩ [14696, 450757, 155825, 14647, 44554, 113194, 648333, 269009, 729895, 244032, 16425346, 2155544, 24774928, 14720119, 16146886, 19138315, 12948548, 2737568, 10108661, 12696745, 15977224, 9939204, 20339790, 21168240, 17422521, 11606615, 7739112, 13930120, 22059122, 19444431, 3774123, 2438608, 20269781, 25659075, 182316, 24911174, 2803341, 7864909, 13046361, 14326379, 25866832, 15860281, 20702884, 11830831, 23152394, 14368919, 20994187, 22031907, 20234644, 9650617, 19192276, 21143210, 26547252, 11246665, 19931233, 11768025, 24333375429293000921464423, 430741963548721197145039823877358431436] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item72 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 10, 47, 8⟩, verify_sound 26 ⟨1, 10, 47, 8⟩ [13326, 287851, 235125, 332889, 254614, 98386, 231944, 148198, 43111, 614560, 23862, 281932, 10806799, 14267105, 20036375, 15519212, 19411510, 11551794, 15819273, 23580915, 21534187, 1423490, 19127753, 14847382, 13188324, 22154888, 14738868, 8460997, 26780790, 6464563, 22787436, 11031639, 22819082, 9457109, 26455168, 17024257, 17520163, 2672980, 18042916, 11612825, 19308750, 15247367, 21596624, 16310709, 24782443, 6390969, 5937584, 10915300, 25670730, 10701078, 25900331, 24686258, 8544271, 9588230, 25452006, 23225729, 6657664, 13807911, 723437458009, 114791325698450304958138427558048878345] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item73 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 10, 46, 13⟩, verify_sound 26 ⟨1, 10, 46, 13⟩ [20519, 437960, 81430, 427086, 658731, 412393, 283089, 538216, 736358, 607854, 667908, 9896304, 18951553, 14821392, 13095648, 2378055, 13341270, 4200851, 638101, 3331888, 5587687, 7754806, 7776947, 25597388, 20727990, 22258403, 9784409, 17864427, 13845731, 21402001, 11812051, 18254474, 4739843, 20701529, 10173221, 1412439, 22789168, 9936408, 24587430, 7343691, 1676836, 8595907, 13943929, 15383880, 22814737, 23224401, 7134288, 25739062, 23775252, 16155403, 23094666, 5314616, 1316227, 22406733, 2253865, 25372239, 19113606, 24540341136990409730, 368459835998943346049801175337894600249] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item74 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨1, 10, 45, 18⟩, verify_sound 26 ⟨1, 10, 45, 18⟩ [20823, 491683, 539981, 409270, 302883, 460295, 692481, 335637, 180974, 206002, 402448, 18883203, 3380780, 4525673, 18663843, 25311907, 10183823, 12949127, 24543448, 7945281, 3295752, 14306662, 22093996, 11051608, 2471479, 8618445, 19239349, 21483041, 26304915, 12092213, 15064246, 20982038, 25898800, 11537000, 1484307, 24633657, 10098769, 24264786, 15340138, 10804428, 7420525, 24405171, 12081592, 20129848, 23092626, 7483446, 6404505, 2276548, 14141122, 21373394, 18309382, 11031749, 1878735, 3170960, 1656503, 10132833, 289894519313153185409061907, 1090443701699675272788677579610814734509] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item75 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 56, 0⟩, verify_sound 26 ⟨2, 0, 56, 0⟩ [22656, 2230, 19447497, 21694071, 25429583, 10093744, 5571686, 12127992, 25238870, 15866208, 10241203, 6862135, 8494457, 21486732, 19050688, 22269297, 3703254, 8536455, 11812460, 1596495, 12010725, 15117442, 20072984, 1741105, 20263395, 22139254, 14821383, 11643426, 12845689, 6726260, 26954382, 17601955, 9083376, 25372981, 7112137, 436729, 5023128, 7640813, 3284736, 9950594, 12061493, 15010071, 2766547, 3318316, 20367568, 24469543, 2141938, 17204608, 22799470, 23341713, 24679040, 15227080, 5924437, 6333442, 25828845, 25344402, 19353258, 26662407, 459314736419472211876113014021336670864] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item76 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 54, 10⟩, verify_sound 26 ⟨2, 0, 54, 10⟩ [14629, 10805, 24561735, 2494665, 23352434, 2893124, 3621233, 16887607, 151911, 2797901, 12133992, 3810552, 5364171, 21008870, 4623861, 15768176, 12900409, 18666052, 2445803, 3158391, 16376013, 23478452, 21370062, 9947405, 2857075, 13390337, 14363252, 25179681, 1697474, 569826, 17021736, 19640768, 22339173, 20156213, 20505110, 8165141, 14723672, 6693344, 13669881, 707370, 17381465, 6558315, 3301633, 18488722, 15390922, 5594370, 16292362, 11576853, 4428809, 15303304, 824011, 11689645, 16799981, 15131127, 24157733, 10765603, 184978002992918, 344793709212805300956090011368665731808] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item77 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 53, 15⟩, verify_sound 26 ⟨2, 0, 53, 15⟩ [7424, 5665, 16463589, 3707513, 12297807, 3617089, 2624713, 21110987, 24647025, 22614737, 1664152, 18965194, 14865472, 10577651, 26397782, 23469486, 2152715, 9191828, 25730188, 12232339, 10243280, 12653283, 12132685, 23175558, 19604814, 6365934, 494770, 20666095, 3759499, 20169057, 22295843, 10630656, 25838283, 13179535, 5557720, 1709269, 26786432, 5688992, 9456910, 15967633, 3573492, 7714947, 15992100, 22275119, 18136845, 13854226, 11313679, 7379490, 14294784, 14920345, 10686512, 24124170, 17838250, 12366500, 26708405, 24261527821067885501682, 112578296074514863873447380480307936471] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item78 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 0, 52, 20⟩, verify_sound 26 ⟨2, 0, 52, 20⟩ [14055, 22922, 5026894, 5317991, 21482849, 5589357, 22546154, 377420, 17959543, 19355237, 25533015, 24390288, 26239026, 17105357, 6719092, 8544941, 8391225, 23868142, 7458976, 15866040, 5818480, 18226712, 17287881, 23495413, 18884248, 13262137, 16855080, 1238353, 22297617, 22529671, 20744870, 20399224, 3521779, 20325590, 1515746, 7492010, 21353778, 8575782, 15094947, 20188585, 25253930, 17179286, 10635502, 25378953, 14978105, 220976, 23188619, 11999353, 16172389, 20487204, 3168748, 6628399, 4308055, 8475096, 480846643440791515389599454955, 430315871298175163634160850004699429395] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item79 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 54, 6⟩, verify_sound 26 ⟨2, 1, 54, 6⟩ [12999, 6866, 510252, 17470671, 11324887, 22063384, 22472425, 7116232, 14818834, 9102562, 6053096, 18429415, 12177458, 18012942, 14757382, 20322640, 21091885, 4937451, 537898, 18548343, 382092, 3494665, 25726413, 23735760, 3312260, 22660386, 24714598, 1845637, 5014797, 7386488, 3672679, 24249704, 16948684, 11845775, 21150728, 9917684, 3658123, 5574669, 24205793, 18036427, 4482761, 17531329, 5843552, 21538905, 789717, 26331537, 1363362, 26812512, 2902656, 20045208, 16503321, 16029288, 4839430, 3881293, 6612353, 22529292, 25365028, 606578912, 583754093508332369933326758456080236839] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item80 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 53, 11⟩, verify_sound 26 ⟨2, 1, 53, 11⟩ [1331, 12934, 577038, 21550855, 22057715, 13078037, 5688786, 5660021, 9781845, 9128088, 1640918, 4868502, 3398280, 18260128, 21802697, 8990474, 2897353, 7523817, 21399083, 18048482, 755014, 17938824, 5463536, 22131492, 23605541, 16469793, 24459056, 286115, 10263889, 24431380, 11319524, 21467530, 6892205, 16159243, 12952001, 13388871, 21454883, 20044203, 26233589, 802381, 15030283, 2924740, 17435303, 6771987, 11574757, 18648420, 18055244, 630185, 6052663, 3277253, 329935, 6654473, 2375223, 18983089, 25690790, 1215174, 18072230571400424, 923222486134995191551959921957945101647] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item81 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 52, 16⟩, verify_sound 26 ⟨2, 1, 52, 16⟩ [9670, 23075, 51605, 3494361, 16257586, 15293932, 6696630, 15992357, 24755434, 10895712, 16057771, 24138977, 22133773, 8801835, 16557378, 8562231, 19206368, 13833550, 2675126, 1193462, 19603042, 21150240, 5976171, 13978904, 15443464, 12192434, 2559160, 15764617, 139491, 25789643, 15418087, 24913572, 187816, 6306323, 1442309, 16994570, 18048680, 4401935, 15375083, 9459970, 26461879, 26796146, 3597331, 16884312, 7654546, 25319724, 2871878, 11776162, 2150553, 21390697, 17598215, 5474738, 23739608, 21615801, 14265392, 552177151149057588367000, 597221255500833603841471170467964737892] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item82 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 1, 51, 21⟩, verify_sound 26 ⟨2, 1, 51, 21⟩ [1199, 1794, 658922, 13685987, 2753198, 174160, 25177192, 6868706, 17281603, 4522179, 3843777, 3546862, 16397401, 21173537, 5522579, 10733654, 23357103, 6773139, 15078832, 11970864, 10277574, 732399, 1890724, 20721933, 2514517, 23208274, 23247219, 18618638, 6731780, 7978126, 20470313, 13250101, 14998849, 25839085, 16329890, 5853425, 11683880, 26664211, 7635749, 1806118, 11834101, 4999431, 7885272, 17548676, 7359001, 26567020, 19182086, 11587033, 22456069, 3495448, 17849546, 21750436, 2464232, 83059, 3300968777144643891554724666857, 204138168266166069576198127283355550946] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item83 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 53, 7⟩, verify_sound 26 ⟨2, 2, 53, 7⟩ [15488, 11917, 765427, 393523, 7744687, 17618967, 7917194, 5257000, 9025719, 20055626, 14688601, 1322217, 25224581, 20359329, 4265192, 12067507, 11551364, 14146225, 19443503, 10540785, 4889618, 3447154, 7809049, 14763395, 11840248, 21038536, 22229039, 25466570, 21154007, 17465993, 10135661, 4604067, 4669930, 6476915, 2606231, 21760690, 12913224, 3971345, 13296150, 25376334, 23269806, 19715511, 8905334, 10275916, 7406339, 3521158, 25597745, 9952721, 18488358, 20175440, 16833287, 2939947, 23497220, 19292297, 6379822, 13260911, 13897447, 17301554182, 554413467137858230265990865999345719632] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item84 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 52, 12⟩, verify_sound 26 ⟨2, 2, 52, 12⟩ [8748, 10691, 47912, 637195, 5472531, 5025492, 24785001, 19941423, 25219591, 2901013, 9901259, 20685572, 13117718, 3318806, 19248803, 14683623, 24562178, 26617395, 6791609, 19432648, 5791510, 8077028, 19291832, 15473165, 13712678, 4590221, 12833112, 2693572, 26559619, 21093743, 15213234, 5917805, 23106638, 23895085, 6062218, 25592203, 22258329, 1885644, 16915081, 19999318, 7984274, 5618304, 18005319, 19547567, 9874114, 26281328, 24686250, 4230927, 6308341, 22062704, 19177189, 6700598, 24128102, 22433545, 10279978, 6401250, 580122732880997526, 183045937036157956905959094441562419368] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item85 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 2, 51, 17⟩, verify_sound 26 ⟨2, 2, 51, 17⟩ [12596, 10850, 530850, 565689, 17276589, 12804339, 22220069, 14975235, 26454423, 1760803, 26728533, 18884737, 19160553, 26818792, 6671913, 11651636, 14750481, 26678822, 19567397, 2317637, 20987959, 8066059, 10957170, 7505698, 472390, 23385360, 24601001, 17155459, 1526786, 9481912, 14189317, 4497037, 20729957, 23442481, 3975443, 21700818, 4826647, 3289688, 21436591, 14826934, 24724267, 16077324, 15384715, 24191480, 16352981, 4468192, 25205218, 13308482, 7769424, 1712519, 7492215, 17425797, 25897000, 18055279, 727669, 21360160911795399521494658, 16012484623053259298037742126319226295] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item86 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 52, 8⟩, verify_sound 26 ⟨2, 3, 52, 8⟩ [4184, 24599, 145426, 696854, 369903, 19339777, 8638946, 12309209, 11259656, 23298437, 15879977, 13239864, 16957098, 4930598, 3655241, 12174614, 23384874, 13346346, 24662566, 13218983, 26346117, 6951481, 15054519, 19315472, 16341069, 89584, 22813001, 15516332, 15991897, 3198136, 4606153, 20003523, 24349956, 11579504, 7012771, 5814517, 15385993, 12339468, 21406066, 16076896, 11765024, 2657866, 6458688, 26806645, 13764345, 18268566, 26500640, 9032741, 6568587, 19114437, 15206611, 25474369, 26324103, 24283811, 8142448, 13880984, 10650276, 776619825569, 599669120664604036122660780417745400609] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item87 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 51, 13⟩, verify_sound 26 ⟨2, 3, 51, 13⟩ [23955, 15120, 281848, 312662, 629474, 16527469, 7744279, 12618918, 23254785, 660951, 26558196, 222573, 11831424, 11159622, 14386420, 21248012, 2332245, 7709113, 9867459, 15078486, 11689076, 11615446, 18221715, 22490320, 3521720, 9076836, 12845298, 2640430, 6078059, 1328144, 14329874, 9658997, 23674144, 22428801, 11077059, 22138278, 7620977, 11569975, 24438282, 4499896, 25906498, 17011407, 10729761, 23183733, 2364461, 5779601, 19645497, 4530707, 26953187, 15967764, 10097107, 4900272, 8069941, 6891281, 18487769, 1540275, 885072472081848729, 852295396165806508234781977254005354872] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item88 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 3, 50, 18⟩, verify_sound 26 ⟨2, 3, 50, 18⟩ [7810, 7213, 363184, 14470, 307403, 18245109, 7351800, 18064800, 21467238, 16862664, 804338, 15849047, 21255306, 4874433, 20976185, 26557606, 8107595, 22783136, 8718018, 6852339, 3420621, 14436665, 24483412, 18450199, 14914841, 6753584, 10139156, 4576296, 15410224, 23865423, 10075330, 13765352, 1131973, 3696295, 21386419, 15443977, 12964023, 23675616, 25309715, 2543673, 23258218, 14258891, 12324494, 18925254, 25577941, 4432592, 2114028, 20167683, 20760843, 842131, 5679697, 3888453, 25445710, 9784582, 1449771, 57180099216243775444822403, 183122340845766734084772698672563947257] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item89 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 51, 9⟩, verify_sound 26 ⟨2, 4, 51, 9⟩ [20269, 10425, 803284, 401657, 337554, 19587, 17107447, 2479827, 14099072, 12589646, 15010987, 497065, 24721098, 5776833, 2317068, 21037828, 7388805, 3981992, 20426513, 11948850, 23385647, 14320194, 25927142, 11188781, 2411009, 9953891, 10703992, 19274821, 9474259, 12895319, 11164232, 6010134, 8750649, 6860087, 4481184, 18986625, 23143137, 18423156, 13833903, 18240663, 23213838, 18550149, 12173700, 22059303, 1481738, 20266081, 16896228, 23452688, 1316313, 11548752, 12791606, 10636039, 4660751, 10245881, 6573712, 26231910, 3395031, 16926123299368, 815196832961222299774219624835016235671] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item90 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 50, 14⟩, verify_sound 26 ⟨2, 4, 50, 14⟩ [4329, 14967, 557828, 121611, 602441, 238040, 15419523, 1480057, 26684610, 6793957, 12672359, 1565808, 25431631, 1255554, 14716109, 23909988, 16147472, 17422629, 23518257, 13652423, 26460422, 1771786, 8020369, 6750710, 18031988, 2633869, 21283528, 16295362, 22419057, 16387319, 18579682, 21502553, 24431701, 4862209, 9224331, 17149962, 8555829, 9879148, 14235988, 5592207, 11281895, 10605779, 26511109, 11588309, 23485536, 5813876, 19136674, 703858, 10937010, 374020, 25282128, 22060613, 3593459, 21062386, 15246064, 5033734, 427783916650527678257, 470921337352841770127736088879609976054] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item91 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 4, 49, 19⟩, verify_sound 26 ⟨2, 4, 49, 19⟩ [25991, 3245, 297667, 246209, 137717, 829833, 12849902, 12740176, 20133091, 13295190, 18095183, 10151370, 4875634, 3520577, 22387160, 10565174, 17472035, 10931375, 20224708, 20291690, 7635375, 15770132, 77189, 7111178, 15845808, 678154, 3609112, 9224372, 21304866, 15318153, 18495154, 24567880, 25680934, 24303148, 26837233, 23375608, 16090806, 26301709, 15277844, 7055938, 23704128, 14929152, 23612961, 25761073, 20589589, 10191000, 5456246, 10116897, 6390540, 21365891, 8111242, 25494696, 1484274, 11974823, 12665571, 21499756014038667899638587872, 1022853366308429506238635571580624866035] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item92 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 52, 0⟩, verify_sound 26 ⟨2, 5, 52, 0⟩ [1813, 14049, 239393, 517313, 704839, 644431, 407895, 6600053, 2529068, 7831912, 5332652, 23355823, 15933541, 9552226, 4508322, 16300387, 7045684, 16519209, 22743843, 14811333, 25734181, 12135222, 21119424, 4694627, 11675959, 13178406, 8737509, 18571721, 7910030, 21015141, 5037174, 25771657, 14319792, 13380790, 21397747, 9818358, 624208, 8143570, 403112, 722040, 12687809, 13127434, 350825, 25379074, 20759622, 16277090, 15125224, 26460818, 11047141, 26920212, 9219282, 2558994, 16431723, 13218952, 6435053, 3803185, 4787447, 14212566, 10937858, 268645871669338089270878722113608082070] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item93 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 50, 10⟩, verify_sound 26 ⟨2, 5, 50, 10⟩ [16750, 8754, 157217, 35241, 310673, 317798, 827442, 6760677, 17039940, 5366039, 18005108, 4543714, 6963699, 11650724, 25213350, 696390, 25832855, 3903698, 26760237, 12797013, 19418254, 18274903, 13900119, 16484999, 17969927, 24363033, 3452654, 1248976, 10780803, 17837560, 773506, 23215173, 7749934, 7397000, 14683188, 26457740, 20259000, 175382, 13749807, 19290613, 10499672, 23282001, 19248463, 10279379, 1682506, 5690674, 21471625, 22809111, 1233241, 26845637, 14768793, 25608361, 20665447, 22645542, 16551296, 1430988, 8085641, 708338623550802, 937737545598157503084346689945108911498] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item94 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 49, 15⟩, verify_sound 26 ⟨2, 5, 49, 15⟩ [11031, 11684, 69836, 331825, 384050, 832739, 295026, 17413604, 26299634, 5624210, 16114889, 25573579, 7681742, 17371851, 23658758, 2899272, 17978679, 19961548, 22044911, 18650232, 6718789, 3342487, 20283929, 15323937, 1560748, 24812584, 11031830, 14238804, 14869066, 7480438, 22207971, 14999700, 12101415, 2445424, 15739577, 26960520, 22422582, 6800386, 9181708, 8985223, 1263224, 1129044, 24709486, 25592560, 20035720, 741095, 10116165, 4594995, 22585523, 1581493, 16467362, 26623594, 17433037, 17257833, 11951523, 3708392, 20334678126887922172718, 750601334871704094860684165995440809292] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item95 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 5, 48, 20⟩, verify_sound 26 ⟨2, 5, 48, 20⟩ [11332, 8825, 563329, 16431, 764963, 665863, 343826, 347784, 23515658, 4968556, 17896871, 7704280, 22523395, 7844516, 1360620, 23730649, 23093800, 2442736, 13194486, 3613930, 9450290, 74098, 20358316, 24561441, 14687315, 7097910, 11851853, 18225204, 14726663, 15852564, 171588, 14860488, 15820292, 6673842, 8487653, 25271077, 19060532, 18309536, 9937337, 15406122, 11556470, 10888292, 2137830, 6645221, 19355191, 22339344, 20079243, 4933745, 25544264, 22782360, 19977417, 20461999, 7968108, 2893143, 2576521, 756890085004947998005245565414, 662066791418060825088571220195559015031] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item96 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 50, 6⟩, verify_sound 26 ⟨2, 6, 50, 6⟩ [9002, 15529, 301153, 155180, 680342, 18481, 790199, 550199, 1280493, 525767, 10720337, 8982209, 19113421, 10073890, 11000482, 17064499, 17503426, 16536748, 3422772, 5003275, 5899019, 13113089, 25249998, 12958745, 15014553, 11588177, 13814164, 12289158, 19962631, 12669269, 22665288, 779816, 10652978, 20088614, 26591685, 21733035, 20319375, 6306504, 12866007, 14357161, 24184294, 16995928, 4859251, 3794608, 15852776, 18334133, 3492928, 23278705, 23675018, 10237248, 23436841, 13044135, 14786195, 4664753, 9575946, 24748402, 11244556, 16416921, 620470692, 142315996133730508129370289860594205111] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item97 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 49, 11⟩, verify_sound 26 ⟨2, 6, 49, 11⟩ [10949, 14649, 144592, 561970, 661656, 132171, 238156, 155011, 22517353, 9189995, 3445811, 24138242, 23564878, 25659730, 26429667, 11045559, 22227461, 7479637, 15023733, 19604724, 23110291, 13962441, 24581505, 11942951, 1628941, 7963127, 18593452, 20493328, 25169058, 9785455, 20760232, 152617, 17286264, 6569771, 14956132, 21007825, 8916544, 19587440, 25410188, 7083287, 10488516, 1423750, 2548742, 12212431, 18090432, 11656781, 23501836, 14178661, 19252421, 9229430, 6069952, 13230128, 12895458, 9819671, 26284340, 21143021, 11296556, 2981440435732786, 236282064389222823294810568601058836855] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item98 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 48, 16⟩, verify_sound 26 ⟨2, 6, 48, 16⟩ [24140, 20529, 436406, 146228, 458964, 110614, 704881, 791985, 11772105, 22055438, 10684434, 20009542, 3725701, 9086698, 20594467, 4635202, 7495114, 760180, 1679127, 25844993, 19568679, 16273154, 22821093, 692485, 15074801, 25592076, 8995106, 16961207, 15837577, 11295170, 13722804, 10635571, 11062681, 21299303, 10990224, 10232532, 5551154, 13997607, 9215281, 14985899, 26752480, 16781409, 16900694, 24754285, 16499926, 26269777, 561963, 251603, 2858389, 26435954, 6696080, 13897075, 1218665, 23314180, 11811969, 22862191, 318996997517333148895632, 178746687028120167210533823748213492268] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item99 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 6, 47, 21⟩, verify_sound 26 ⟨2, 6, 47, 21⟩ [10802, 6614, 58931, 754855, 174156, 117094, 19544, 287826, 12721814, 22142128, 7817728, 69960, 4201072, 17544694, 12964456, 22616139, 20665578, 22817241, 23374466, 3376463, 15392147, 26462342, 4967222, 23445984, 22241041, 10062991, 14463753, 2666703, 10003076, 18256660, 13079657, 5800235, 17014893, 21282937, 25443973, 2636065, 1201784, 22334157, 5526541, 12831922, 8434320, 2796232, 3520084, 6469729, 3884408, 16097729, 21181527, 16418503, 15253101, 11253772, 10919696, 1429233, 25683238, 21435168, 26598405, 13695684954124168416264060416096, 998998367649951512629382988022450071752] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item100 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 49, 7⟩, verify_sound 26 ⟨2, 7, 49, 7⟩ [12465, 25899, 543266, 327765, 119369, 273591, 493221, 500359, 373778, 9002294, 14468339, 22461136, 22855848, 17190177, 14923089, 4491766, 6915822, 6795917, 16440931, 18571383, 5693833, 21736504, 26551506, 19039363, 15211641, 21442594, 23730435, 16515481, 22580747, 23436885, 1518614, 4671895, 4594381, 9011946, 9947185, 8178850, 25858130, 7615178, 23302917, 10978082, 14850387, 18619432, 18336843, 12818059, 12935637, 18473152, 3573386, 14140130, 10521604, 20620804, 11647046, 25690370, 24346925, 8538841, 694373, 18027316, 15024552, 20588299, 7000440569, 226734020123482123586906388489174751289] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item101 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 48, 12⟩, verify_sound 26 ⟨2, 7, 48, 12⟩ [2859, 14585, 699778, 755504, 764621, 468556, 415047, 340998, 500485, 24290626, 15206612, 14231672, 11687378, 18290809, 12868852, 20406794, 22267032, 18622646, 4954644, 9930387, 248599, 14339234, 26477682, 11768077, 15808650, 17851817, 809097, 9131299, 20486528, 3160435, 5287636, 7623798, 6589199, 19406438, 24784428, 17294646, 7026795, 1193618, 20692684, 8925331, 16386645, 12699273, 26954227, 5937422, 17865847, 12340655, 73899, 7520365, 10543744, 1131852, 26877973, 25367049, 17161677, 9489479, 18015560, 3295791, 6456001, 18754822509212132, 452069141559884039933767084583221313582] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item102 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 7, 47, 17⟩, verify_sound 26 ⟨2, 7, 47, 17⟩ [22735, 25636, 563347, 413966, 593386, 597166, 308369, 630029, 700694, 2365799, 9934474, 3443304, 26644078, 18056920, 4956515, 14695568, 25827393, 19971312, 10702487, 4996684, 10262535, 18226952, 19146763, 1595179, 14731412, 2445003, 14980534, 3899946, 2530628, 1608074, 12222643, 22806625, 24494786, 15469069, 20617656, 20763127, 10227220, 12105048, 22362479, 5984503, 7481077, 24315314, 18592788, 26744498, 2287150, 6048291, 2932277, 6710533, 22151688, 9491030, 26447255, 725353, 22502921, 6599363, 17372568, 8896896, 12949931936482027925516325, 958596169505966587261818833486117867975] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item103 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 8, 48, 8⟩, verify_sound 26 ⟨2, 8, 48, 8⟩ [14710, 25922, 693900, 770699, 334433, 502450, 131701, 86473, 516727, 147145, 24558247, 1261197, 18205965, 13977816, 18910988, 4958443, 15487552, 9683008, 809553, 10276306, 4738290, 25211428, 14264587, 26752497, 18458360, 17163720, 3820623, 4625802, 22544621, 18486069, 11928201, 26807916, 23094504, 5484622, 19640624, 7025104, 1730023, 8142882, 22026019, 8797537, 6719628, 4301878, 6431278, 760111, 5750890, 6991426, 5317281, 24697633, 11046326, 13640457, 10002133, 3413542, 3379246, 25352267, 25255370, 23190707, 22520471, 6957573, 627910380901, 725077177045194856147725993695398945442] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item104 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 8, 47, 13⟩, verify_sound 26 ⟨2, 8, 47, 13⟩ [24844, 13473, 449008, 770059, 714313, 276999, 184073, 824659, 118993, 511521, 11319376, 6029717, 6804736, 15735988, 834709, 2592166, 18561033, 16490572, 14473856, 7916052, 24433415, 2857089, 3548502, 13066443, 10946184, 4809241, 14931063, 24740565, 23108203, 20231414, 4606025, 11078882, 11686705, 25736547, 12624678, 6603112, 13113450, 19242319, 17402568, 4546595, 2804363, 22072779, 6000658, 8967789, 19628136, 1819824, 9937046, 16539435, 2544160, 4829358, 10705677, 25867394, 26524204, 5982639, 21436578, 10525841, 15277859, 8777963541663755305, 452910370941799963511825663879320019104] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item105 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 8, 46, 18⟩, verify_sound 26 ⟨2, 8, 46, 18⟩ [20803, 20548, 679726, 633047, 296049, 533984, 692617, 14055, 263319, 301610, 15074027, 12950790, 13337682, 11296036, 21280080, 22644168, 21489164, 26875267, 25236691, 221451, 15980994, 2925745, 13809768, 25175115, 16471116, 20352144, 4810440, 11225326, 18989227, 13413479, 15917363, 26370090, 5505731, 11261320, 11090540, 7638649, 12099188, 22557767, 8881841, 605617, 17582263, 23443109, 147203, 1282604, 19157697, 1425652, 26398054, 343157, 17872022, 18333783, 21780038, 22239534, 23869459, 6349826, 23509200, 18658900, 825869965372726802189655210, 158937971004913324202930325404046080134] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item106 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 9, 47, 9⟩, verify_sound 26 ⟨2, 9, 47, 9⟩ [4652, 3424, 384048, 510136, 186375, 306752, 446915, 426161, 179733, 297281, 659545, 4908609, 12823094, 25703630, 6874352, 7112047, 18459890, 18590280, 16460576, 12006677, 26523331, 19935285, 9839317, 8077960, 8596235, 9198835, 23899224, 4461645, 4303243, 6302148, 7078337, 22816482, 1784113, 8007215, 2328040, 2641606, 20040079, 22453792, 20107298, 15381296, 18490613, 14245985, 21710991, 11192787, 3545680, 26988622, 25812372, 11980581, 8923577, 24584294, 25306732, 25737377, 21085862, 3903813, 2106098, 16915561, 2612396, 10162790, 16945280733513, 680763960664420482264912222705854193100] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item107 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 9, 46, 14⟩, verify_sound 26 ⟨2, 9, 46, 14⟩ [3686, 10818, 640120, 8940, 540019, 124576, 745806, 472305, 153891, 467063, 601382, 16466124, 11061261, 16291341, 9193940, 7031520, 143535, 15215212, 24437762, 14209192, 24158413, 17077856, 4710768, 5324102, 7351734, 9090695, 2924886, 26399788, 17050840, 15052901, 18226987, 18123383, 26554960, 18111268, 23726860, 22617271, 8988034, 21381367, 16422983, 22353270, 4576045, 19960597, 4830249, 7671241, 21010570, 659118, 1162992, 20200654, 25474151, 16844372, 2655477, 24454827, 20743668, 791606, 4874674, 26771634, 14835457, 241721964564279043577, 521226658569993220348143278998217625109] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item108 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 9, 45, 19⟩, verify_sound 26 ⟨2, 9, 45, 19⟩ [6592, 5744, 536214, 234819, 839757, 415808, 820772, 230504, 151943, 728749, 38308, 15024777, 7410282, 2936248, 19192431, 3872562, 20186455, 14145552, 15516887, 11183185, 13649586, 266991, 21577866, 19669057, 16265514, 19092999, 26577301, 24392928, 11555233, 3627680, 11811493, 6788204, 18004615, 9609857, 22122899, 5660866, 10202576, 25280559, 5003840, 9556185, 8966898, 10505416, 12028484, 20243185, 19999508, 18550985, 11938614, 20389163, 24814073, 12224984, 25211367, 3981515, 13164727, 18430095, 11207885, 15129713, 6201085319659969195287428198, 650185961815079106806168445745933666484] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item109 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 10, 48, 0⟩, verify_sound 26 ⟨2, 10, 48, 0⟩ [1506, 6201, 758539, 175778, 287443, 242197, 724578, 563367, 140889, 726354, 343057, 664257, 22134501, 25801417, 26696331, 9997909, 763248, 13707491, 13272242, 15302945, 23518278, 24924552, 4605738, 3363056, 181753, 11961604, 24349030, 12031080, 9682442, 1651928, 16814642, 13633680, 9830982, 20453172, 14473364, 14856247, 16327332, 12944930, 17498580, 16375112, 3973289, 8598311, 14212917, 17085710, 1396915, 23421393, 14129834, 379128, 123380, 24649812, 26512144, 10948614, 18624628, 23302773, 11778259, 20374193, 14111751, 15044338, 2559122, 20263401, 230131037802104905684527332893946860120] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item110 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 10, 46, 10⟩, verify_sound 26 ⟨2, 10, 46, 10⟩ [8597, 23207, 147736, 328081, 73108, 276838, 403662, 352677, 562755, 704951, 408624, 76036, 1806802, 2854022, 14733095, 15815827, 9601524, 22461568, 13362249, 19994069, 21014070, 8428308, 20457191, 19661910, 4915433, 3392650, 3656110, 3844632, 18113549, 12343721, 5473667, 23176776, 8765651, 640035, 19706208, 15031793, 9461007, 23248225, 13746344, 12666500, 806644, 544872, 16552358, 3508806, 24282928, 5949843, 19456080, 13686137, 21796615, 6872853, 21456179, 18655541, 15968976, 6306422, 23571019, 11154803, 11673175, 26420694, 519388924321186, 666986367091172485674379682616266086712] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item111 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 10, 45, 15⟩, verify_sound 26 ⟨2, 10, 45, 15⟩ [11761, 716, 115923, 411297, 746153, 352437, 365812, 756513, 284846, 741538, 415250, 131179, 17092141, 8468181, 26745515, 17045026, 24577266, 24919241, 8540611, 16830880, 3489159, 21052649, 8114585, 20635105, 11077767, 8722227, 2494886, 10958324, 25762187, 575957, 16002777, 25644052, 25314594, 6003407, 1631812, 9143047, 10277485, 3299952, 5655904, 23180624, 9445763, 7973262, 22100338, 24231428, 19998936, 8431188, 23650602, 14877865, 1496202, 14396613, 22251555, 3351092, 26411492, 23553458, 9192185, 16959495, 13383024, 18436728951666042779785, 737458660218359913167364550394489709975] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item112 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨2, 10, 44, 20⟩, verify_sound 26 ⟨2, 10, 44, 20⟩ [26060, 11907, 333220, 45833, 543927, 728819, 508293, 278861, 48712, 763010, 361112, 150984, 10606168, 13667936, 19064162, 836292, 231592, 16095693, 17089703, 25743523, 16881966, 24917524, 11323784, 19323566, 14754840, 4412110, 8466545, 7117928, 6837394, 12310061, 1888874, 23638250, 17583908, 19174849, 26336578, 17139346, 4315175, 8754390, 13730260, 2597101, 20287881, 10682961, 23084427, 18207746, 23254520, 10903086, 26922481, 1204503, 10998005, 22432961, 2810017, 2727414, 18064870, 26945160, 9887299, 24133702, 388061238251292359022203378101, 316501314455580124115052767050680389720] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item113 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 0, 54, 7⟩, verify_sound 26 ⟨3, 0, 54, 7⟩ [4704, 18817, 1591, 25177774, 24233032, 26587881, 9230659, 7950705, 2692521, 412919, 22242343, 3671529, 25550437, 10018894, 11307214, 446664, 330258, 7445099, 23276208, 13112655, 529198, 13162232, 26448981, 9059685, 3806229, 21276814, 3325165, 254580, 3290380, 4577768, 19694071, 24563238, 18104512, 12748426, 19446026, 20427969, 3886379, 7096613, 5999313, 11982081, 25303350, 4929929, 1360612, 23258728, 4793109, 26630384, 13263334, 19346991, 15059617, 21793794, 7802634, 23126450, 17439819, 10522224, 9671157, 21706065, 12716661, 15582969655, 770267839362494661748109159105770529126] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item114 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 0, 53, 12⟩, verify_sound 26 ⟨3, 0, 53, 12⟩ [5134, 19249, 23170, 10687120, 26237609, 19041793, 4796174, 5320943, 6862048, 17533611, 22854664, 18486895, 347339, 25239276, 23901487, 24797397, 21584915, 5460780, 143858, 9476900, 16528554, 25899681, 21291755, 24303816, 14361226, 3710401, 17077938, 17571172, 1329610, 16385256, 11586978, 11842179, 19612966, 2741768, 13742534, 23106090, 3492629, 26454416, 12018957, 17271603, 1564194, 7967427, 9688608, 17027074, 25742596, 20030934, 15873542, 8564270, 2410926, 25519208, 24764516, 15381507, 13145899, 2690790, 10760247, 539244, 365547336124905193, 412732757462308122252648302264110850419] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item115 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 0, 52, 17⟩, verify_sound 26 ⟨3, 0, 52, 17⟩ [8644, 5603, 1607, 15765229, 4548225, 2939337, 2708496, 24784953, 23072257, 14933249, 4446417, 19284719, 17903783, 14334310, 596652, 5984269, 7095589, 20206018, 7842376, 24693523, 8818320, 13675170, 11615841, 8400529, 2896106, 24329230, 8178091, 11024998, 8765123, 16044473, 4559878, 15471897, 23766762, 21565222, 19346948, 10770744, 6704686, 20034105, 7647379, 11842713, 23669860, 16299248, 9487462, 25925174, 15099050, 21603332, 17405014, 10510473, 12914447, 5789460, 22284935, 12227639, 1851586, 20637195, 4260597, 16560628561620219295612184, 864563767505795236736423740460120497295] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item116 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 53, 8⟩, verify_sound 26 ⟨3, 1, 53, 8⟩ [15456, 12310, 1586, 217327, 19334774, 14700272, 17408007, 25862566, 4267814, 305940, 12690519, 21376025, 16861551, 21160182, 1355503, 11637351, 26548813, 6606193, 20101208, 6666476, 13930986, 13108338, 6406582, 22044233, 17567797, 26255026, 12336761, 24238545, 10764416, 16995956, 6558114, 12228304, 6775489, 24828238, 4560370, 20332241, 11029121, 23442978, 10166935, 10272165, 1135080, 7620932, 14982580, 18155929, 9184645, 4609140, 24270375, 24390693, 3596840, 4751449, 13145322, 2606181, 3986515, 26981998, 5591344, 14093653, 19684544, 826125083808, 221454991939065119883698926131721538802] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item117 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 52, 13⟩, verify_sound 26 ⟨3, 1, 52, 13⟩ [18914, 20171, 23971, 188438, 1325487, 19084952, 21304535, 6695593, 2101958, 3714798, 3686059, 2362997, 10715721, 19046105, 23160425, 22758574, 18430560, 15984020, 25536142, 13898176, 11089465, 3330329, 24694537, 3648775, 1124882, 4243757, 1485993, 16290323, 1677635, 14893218, 13177488, 7494835, 8399955, 14719787, 12904067, 17546370, 26387152, 13362597, 1706540, 11001933, 6653732, 9164216, 4575946, 22075492, 22819175, 25704055, 24175314, 6947349, 21217745, 10526248, 3852038, 5743264, 9515727, 7932937, 24359530, 15008236, 10995551979301183236, 814013458255793023196045264958070992468] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item118 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 1, 51, 18⟩, verify_sound 26 ⟨3, 1, 51, 18⟩ [4328, 2646, 12345, 412104, 15095140, 8607041, 25280077, 11571718, 8571915, 6313706, 25575841, 1237363, 397805, 14897643, 3516008, 9994695, 3759594, 7870187, 9916421, 5971726, 10495655, 7930626, 25734960, 24549523, 7735505, 2624650, 836676, 10917673, 20268141, 8175104, 20484824, 2149128, 14212118, 21021387, 11219508, 5743413, 16439761, 26956050, 15024865, 13947001, 8009379, 19029780, 24224916, 19453392, 10662632, 15770840, 12701158, 26430996, 26301038, 5332419, 15807766, 17091240, 7032481, 12879887, 5485938, 201559569322546348181621809, 612971842044782065327655657357815693986] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item119 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 52, 9⟩, verify_sound 26 ⟨3, 2, 52, 9⟩ [19113, 21002, 1529, 379009, 773223, 6005520, 19095626, 16008868, 15108344, 18876716, 18666187, 10801363, 1835208, 3740683, 14869159, 19345497, 8773925, 3539414, 2678408, 2838000, 15906467, 17211489, 6326917, 7353398, 18127594, 25936337, 21771744, 576553, 24492661, 690358, 6622852, 16423351, 17044192, 25794095, 18494179, 3679360, 21434695, 22488505, 2596110, 25771414, 12621168, 19549607, 9088083, 12915812, 1828298, 18439238, 10184015, 12791079, 17508377, 7021347, 22071562, 7910992, 20157228, 25581252, 11963699, 6069612, 23630191, 21445228935385, 109927851075136960213648033380185670244] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item120 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 51, 14⟩, verify_sound 26 ⟨3, 2, 51, 14⟩ [13334, 5155, 16553, 595296, 113001, 5899822, 17458218, 26521700, 8014241, 20276448, 17830634, 20491304, 10935907, 6751917, 6424997, 21081325, 17376395, 20390658, 11181673, 13998415, 21322281, 17548429, 24414905, 276240, 26841135, 16923662, 5657738, 14833959, 8576657, 26812918, 4440114, 19434134, 5949504, 7922243, 15488370, 9462959, 24502927, 16998147, 13065286, 22125327, 8915178, 7024660, 3581623, 19112742, 3718216, 1368770, 17189363, 12622456, 9115174, 13161679, 8751436, 24121031, 22489856, 26285676, 13258443, 26655440, 64833109354261226163, 72672000119216692032114876086573083223] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item121 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 2, 50, 19⟩, verify_sound 26 ⟨3, 2, 50, 19⟩ [21578, 23624, 8534, 638187, 843200, 1576151, 8128825, 9939367, 19141318, 15912036, 5473922, 21767511, 9188015, 1316994, 12194209, 804518, 14716550, 24425039, 17931402, 16986565, 14200084, 18650831, 25306542, 5620524, 19620587, 12620290, 3920933, 11031008, 5853888, 8833493, 23310675, 16552291, 26828198, 18985665, 23500049, 12355042, 18137806, 640740, 20131600, 6866946, 25795907, 20221748, 26496042, 24368652, 25368237, 12004111, 413485, 19572162, 20988174, 7825090, 13717232, 17883316, 120169, 22037892, 21285383, 21217391548632702090461038917, 771758970956411818502545729952511256248] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item122 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 53, 0⟩, verify_sound 26 ⟨3, 3, 53, 0⟩ [599, 8216, 23987, 57942, 205617, 726697, 15282198, 7346259, 5265144, 20260313, 16169317, 7811158, 18986804, 13273839, 18289964, 16843204, 22515352, 24400359, 22157825, 5689393, 24959331, 21050921, 12910904, 11928729, 19076903, 11753872, 18536928, 22620435, 8487574, 8898914, 12691927, 1483314, 15229025, 20594860, 2599697, 25793163, 6591246, 3333427, 26285397, 17611987, 24315364, 19697328, 11766081, 19045506, 13848900, 8849712, 25411926, 24495600, 14433899, 21551527, 20402913, 6394229, 11050374, 14327936, 4931697, 26234017, 8759084, 10035425, 7681315, 194628069995125480655739035635632313996] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item123 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 51, 10⟩, verify_sound 26 ⟨3, 3, 51, 10⟩ [24134, 17518, 7435, 84627, 254996, 738689, 8061705, 14016675, 15781334, 22372982, 15976791, 24497269, 5474649, 1355236, 19306806, 1750026, 14882498, 21469304, 1409586, 12796643, 20144697, 25926696, 17443219, 5035176, 18880885, 8830770, 18587983, 15811715, 3491233, 20220296, 8864052, 24547540, 21406892, 22653376, 4967850, 22305284, 24939278, 15894288, 314127, 21070562, 26577155, 242372, 18526697, 12588587, 12006198, 23404301, 2272789, 14857461, 13698713, 7803171, 22327448, 21536357, 6341416, 16007570, 23276035, 19939908, 15339890, 51446969534673, 772709116997225367783366977131274522979] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item124 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 50, 15⟩, verify_sound 26 ⟨3, 3, 50, 15⟩ [16558, 23106, 10370, 711271, 340579, 774731, 12755094, 7098165, 6768968, 8786560, 9089613, 17110595, 7850125, 6438177, 6080193, 20392226, 6699562, 6391570, 24270606, 21023254, 4238048, 6672817, 1331308, 16082227, 24936513, 24223493, 22064677, 7421198, 24566536, 20296225, 14418222, 13418791, 15948035, 374257, 3627317, 26940907, 2523351, 26460514, 18457379, 15360513, 166151, 19194229, 2556245, 8979120, 3577067, 12666647, 14471393, 10103025, 20129168, 20594421, 4822382, 13981712, 21053585, 3301856, 22528753, 4494553, 23848892032591510933260, 581486683317225191091009114062128204521] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item125 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 3, 49, 20⟩, verify_sound 26 ⟨3, 3, 49, 20⟩ [11508, 15925, 22265, 104457, 79880, 86569, 26263047, 10052974, 18656023, 21314208, 4556017, 2928663, 19629614, 23743019, 15963670, 2282699, 13938278, 1685294, 24797228, 5846167, 12851798, 21007692, 23388273, 13883488, 3695275, 20165097, 5753920, 6960289, 6464760, 19274049, 15847560, 14399722, 25789238, 5527683, 10664708, 22299283, 22741522, 12701481, 26717460, 13140747, 11256213, 14881171, 3981447, 2602448, 19160682, 3911189, 592299, 21158223, 23696034, 9478576, 14945860, 4209865, 25347394, 1492162, 18095704, 221930337729518082358657761497, 662419472116220249995127453084844873943] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item126 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 51, 6⟩, verify_sound 26 ⟨3, 4, 51, 6⟩ [7184, 23829, 5393, 660263, 297391, 282068, 673189, 15243926, 9790092, 728152, 13222947, 13882898, 11804038, 13992675, 17602132, 7513842, 20231974, 4822530, 2703041, 11689036, 26622390, 13962931, 13184497, 25895984, 15474763, 17041069, 19030698, 20715001, 4302183, 17508971, 6478401, 15228448, 646521, 22161170, 2106069, 9447878, 1296043, 14785864, 2740271, 10569286, 26683018, 200741, 3878543, 1515244, 25414711, 12117669, 24776202, 13689216, 25596175, 17098479, 20990073, 14828850, 3784017, 504132, 6994083, 16976044, 8607833, 15882645, 282827523, 838151393540725974686156691111281963152] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item127 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 50, 11⟩, verify_sound 26 ⟨3, 4, 50, 11⟩ [10997, 8240, 5427, 767545, 838753, 463080, 729679, 18421254, 8735825, 23894067, 26716404, 1361525, 1710754, 25463531, 12656769, 787698, 16853543, 25500388, 13839957, 24120884, 18604741, 3346447, 22536657, 8110379, 9539986, 22170384, 23532651, 11590222, 5462408, 9866476, 17130510, 8829551, 249494, 10542564, 8513208, 13641509, 15512713, 13238831, 22750947, 10139855, 12193357, 25421315, 15780651, 8408469, 21496164, 19205840, 9681236, 2890349, 26497484, 21405349, 2579846, 17170500, 25734669, 21060015, 25564915, 5320074, 350437, 2785115721015506, 597376722438566911515394625084058191235] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item128 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 49, 16⟩, verify_sound 26 ⟨3, 4, 49, 16⟩ [11760, 6226, 22315, 805613, 757516, 667920, 826066, 8734468, 3973622, 24324546, 3857193, 19354700, 22230304, 7887001, 20198563, 6338960, 23871266, 20075757, 15950579, 23727498, 7913125, 1322096, 14829357, 762402, 9197088, 10015061, 24369588, 10626757, 5655627, 25471600, 380466, 11025145, 5312568, 18307437, 10202754, 1232067, 9068782, 483405, 16792676, 13076529, 8597554, 16164868, 9638127, 12115474, 19586100, 11731745, 7733960, 9493102, 5508431, 11937400, 6076625, 7394723, 16853733, 10112235, 660037, 8009842, 813183366119576532491283, 1020994691628784182530919618123202874410] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item129 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 4, 48, 21⟩, verify_sound 26 ⟨3, 4, 48, 21⟩ [21540, 16760, 24713, 645785, 41651, 347663, 514275, 18884725, 6850039, 11854976, 9687830, 24760409, 4608168, 7362643, 438069, 24467724, 22196823, 19608784, 13895737, 25217218, 25189522, 15384136, 7682149, 14224655, 20399503, 8597584, 26461824, 22549546, 15458918, 11736808, 13932561, 4278646, 1464067, 12892586, 22588173, 14857280, 3690980, 3708192, 25582376, 10560550, 15064372, 9996659, 10631764, 24773872, 8964275, 17178105, 3592409, 10661273, 18593016, 3900937, 20061539, 15204615, 17963791, 2578607, 23187829, 6426967247558010789922763484640, 354332360515686873980533689917137005716] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item130 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 50, 7⟩, verify_sound 26 ⟨3, 5, 50, 7⟩ [16793, 23640, 1448, 733517, 171666, 178806, 471735, 234160, 16384813, 3539237, 13816331, 18956725, 1649391, 6927660, 26807499, 21074411, 2785654, 2481415, 13378155, 23738410, 26465553, 1854594, 7460160, 13853012, 1578201, 14994485, 5811448, 16534240, 2754297, 1147350, 570520, 6799665, 17110088, 2304140, 15048850, 11656321, 9772740, 1621574, 10770947, 1223975, 3622678, 15852214, 26530421, 9228494, 25466896, 19239373, 13160722, 3710701, 20331857, 23907846, 19422518, 7965999, 13634008, 20436258, 15010297, 6066195, 24531089, 6002944, 6091775368, 1005908424272516933380359698217575769427] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item131 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 49, 12⟩, verify_sound 26 ⟨3, 5, 49, 12⟩ [5814, 1449, 3492, 494858, 251976, 89606, 383489, 52657, 13893748, 3879513, 4597551, 7884050, 13249639, 1180439, 15478834, 26222337, 6972972, 13815271, 4806993, 25679892, 404618, 22294282, 16797474, 4426040, 16178825, 11035235, 12755754, 7127477, 7056800, 19440107, 5313130, 15926449, 5464750, 14766583, 23728872, 15746421, 15089766, 5025294, 10693870, 14721238, 17095284, 3909857, 9451634, 9574963, 363186, 11149698, 14100022, 6037963, 19990158, 22429188, 11092649, 23123193, 17905411, 24761895, 5482208, 21575461, 25746610, 655956327389238754, 785628799945341530209232058856356613527] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item132 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 5, 48, 17⟩, verify_sound 26 ⟨3, 5, 48, 17⟩ [17614, 24816, 6218, 231223, 771467, 250387, 525610, 497216, 12339705, 8401553, 18636202, 4830656, 10257047, 5825921, 21486913, 7354063, 22257779, 13832520, 11569312, 20093512, 21454344, 12030595, 3334761, 10040366, 23249006, 21143704, 6802977, 22071630, 26325136, 2544236, 2884704, 4922158, 15097043, 26363189, 23090508, 3858001, 20273506, 14856715, 2802247, 9804556, 5595431, 809033, 20305025, 26456557, 17912143, 8477702, 15291896, 22450294, 13805264, 7457133, 25871779, 5939255, 15833392, 24405572, 18567527, 26294550, 10249483237155870391928971, 317021580770195844822433332313417594148] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item133 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 49, 8⟩, verify_sound 26 ⟨3, 6, 49, 8⟩ [15652, 8249, 14100, 613677, 67065, 713239, 42180, 701776, 55436, 3613037, 25893285, 16849632, 3751147, 1610343, 17910009, 8919670, 9771288, 26414828, 13770035, 21238447, 693844, 11609557, 4213507, 4967888, 19453164, 23540057, 21814638, 1155462, 20713825, 14683441, 25367840, 11721017, 14756343, 631030, 7900642, 17158221, 21187364, 243394, 10540616, 26842158, 8102442, 24188362, 504522, 22131466, 20256308, 22646412, 18333814, 26654933, 13112578, 17009849, 18198711, 5740896, 22110569, 1592877, 21022858, 25940206, 17376918, 16532493, 398038663571, 1063654192984263933011296303781046077763] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item134 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 48, 13⟩, verify_sound 26 ⟨3, 6, 48, 13⟩ [11497, 20586, 12008, 838323, 722722, 241970, 219629, 612645, 830598, 24201619, 12059405, 25454279, 17468982, 8915732, 17423110, 13697785, 20353281, 24267985, 116879, 3294614, 26347925, 2785857, 14765408, 18523237, 22249893, 16823640, 3525357, 3194424, 12736965, 18422062, 8408246, 18140426, 15946793, 20582735, 351724, 9771476, 11314919, 24662241, 3683880, 11944436, 7618309, 13863189, 6082630, 5320244, 1625190, 19530544, 15458890, 8598318, 15962578, 14310568, 23430304, 9878020, 14725909, 25318766, 17117639, 15850699, 22751407, 23105806959155340396, 756956786951470609827280597539084679271] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item135 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 6, 47, 18⟩, verify_sound 26 ⟨3, 6, 47, 18⟩ [10321, 5558, 4678, 179212, 9753, 22104, 148641, 773522, 678479, 10117377, 9779276, 23763392, 3679015, 3803652, 4545703, 8140242, 12142278, 1286892, 18593144, 1402530, 625137, 20390073, 15514929, 22522264, 18039243, 13143796, 10668467, 21572272, 6476009, 8544972, 22499543, 8412662, 6343864, 16944915, 13975942, 24954529, 4851059, 3987829, 107149, 23375010, 4601910, 10502887, 11604456, 8480045, 9510360, 17142066, 5250485, 18992680, 2875917, 1626930, 20232303, 8071827, 7726229, 15775532, 15935597, 2108518, 478406024183143573694987783, 626250113563042409658899700024700439845] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item136 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 48, 9⟩, verify_sound 26 ⟨3, 7, 48, 9⟩ [5801, 24626, 4594, 741528, 498309, 220520, 843403, 793642, 428168, 466054, 24529090, 3434029, 2470425, 20987596, 9874550, 26463250, 13059283, 3296913, 7933716, 6629157, 7868970, 19968497, 14784928, 14303574, 19050513, 26436205, 296739, 22579371, 5889450, 10051028, 23758180, 16888494, 3854127, 336656, 12065080, 2427956, 2516303, 23532552, 8030230, 14979762, 24395541, 19612258, 1267022, 6661750, 25610508, 4957578, 24348945, 7619311, 3375895, 21482952, 16955055, 5360983, 17465485, 1582309, 11560594, 4242798, 1482129, 23446818, 5774274661137, 154629848236099366233385829577081173481] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item137 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 47, 14⟩, verify_sound 26 ⟨3, 7, 47, 14⟩ [23777, 23179, 7187, 306286, 138360, 495958, 532522, 99540, 669040, 765128, 13361575, 25561102, 8754602, 19192268, 171572, 20125207, 7804491, 10697081, 18100385, 24190606, 1500652, 22843792, 19309890, 3844328, 9550937, 18635172, 24825225, 22239471, 23105888, 9101797, 26460769, 13908998, 17500836, 20063242, 4219218, 14263951, 17929835, 20033730, 2757921, 2249329, 22495721, 26972869, 18979630, 1729810, 3977232, 16848441, 24797777, 24139334, 25548488, 20199471, 19423439, 4457006, 24714917, 9516550, 10988948, 13753681, 23635731, 693702201147436120480, 996480567651720681013835925804041771567] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item138 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 7, 46, 19⟩, verify_sound 26 ⟨3, 7, 46, 19⟩ [16691, 2861, 22828, 263793, 630901, 88864, 267986, 460376, 638309, 463270, 24390251, 3363863, 23735053, 23210744, 24532772, 18891078, 22380935, 274889, 4501254, 738602, 1816909, 5758261, 22370824, 26582446, 8838724, 13998889, 21587113, 8064435, 12133420, 8110857, 13242609, 11002919, 2395279, 3623344, 22058769, 238388, 2872850, 17899150, 6709253, 5309987, 17433807, 19577356, 17022722, 24797798, 16962086, 25280200, 2293866, 3803489, 4767394, 26782823, 7945637, 7027060, 20065550, 16921209, 24293713, 20645344, 6578677591618606840942060658, 403603730315461803121726140180352862470] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item139 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 49, 0⟩, verify_sound 26 ⟨3, 8, 49, 0⟩ [5359, 17497, 2646, 22868, 139983, 344227, 671749, 382467, 768050, 564888, 579988, 26413445, 25920782, 10032545, 11601102, 14920849, 14362244, 17370126, 25600614, 15815093, 1234673, 6732835, 5620851, 14261841, 6664309, 9559472, 22044809, 15278594, 8491015, 17287521, 26487568, 23218187, 19715309, 4738734, 6793906, 23888481, 14111427, 10694791, 12292728, 20330612, 15752440, 26970337, 5034026, 9785030, 2425133, 10245250, 20754071, 24291785, 9099448, 11088151, 15995987, 16562793, 3392216, 26640775, 6309157, 6962536, 26521100, 25240108, 24331756, 1754444, 236077404206618624234712576317523795662] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item140 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 47, 10⟩, verify_sound 26 ⟨3, 8, 47, 10⟩ [20951, 1203, 7827, 742190, 445762, 238368, 10982, 117064, 89765, 416354, 331988, 23418661, 544887, 19042009, 8539654, 14127872, 15230497, 1810901, 17549773, 17278405, 22623503, 3784460, 11579409, 6391562, 25863410, 17973365, 20322057, 6735257, 19451240, 2119028, 12927268, 17509544, 13747435, 6851251, 24414483, 17368290, 13188279, 7019630, 15737398, 4318708, 13084712, 26993107, 463570, 25538851, 5578477, 25448749, 8170564, 26268418, 22254886, 9797785, 7865560, 23150136, 6891045, 13968406, 6667500, 4622037, 2708014, 15765879, 22459877538115, 915530452652879336927145330512557549256] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item141 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 46, 15⟩, verify_sound 26 ⟨3, 8, 46, 15⟩ [15670, 26344, 21592, 510201, 395989, 82058, 463667, 793317, 229459, 667855, 73262, 2524729, 15962731, 11207846, 9768439, 7024387, 12731489, 10749581, 5482155, 6294763, 17062546, 19443501, 2404933, 21316264, 20231669, 20660648, 16307938, 20363526, 25478898, 25494161, 14418629, 5914745, 593256, 13150832, 25923239, 15080985, 433803, 15373571, 8951320, 4306121, 24786995, 26272372, 10266798, 22862596, 4949064, 525797, 12009964, 152332, 19088452, 23215118, 4405473, 5644873, 12690967, 11097111, 3880499, 21277766, 15009138, 8651055489787257075063, 110043606628078953320456808601255253108] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item142 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 8, 45, 20⟩, verify_sound 26 ⟨3, 8, 45, 20⟩ [1829, 761, 374, 313016, 804178, 611663, 497808, 120070, 601289, 340040, 787527, 19967520, 14295095, 7832692, 23310820, 15305014, 15110898, 18654726, 21155049, 18996294, 26496514, 26326578, 7916650, 15242832, 16953812, 13271145, 13319328, 16015001, 16308269, 18960743, 4215403, 5004597, 25174370, 8106755, 8969383, 14690948, 12307960, 19320532, 13637961, 11983664, 17584170, 14343687, 18230946, 26847398, 14782856, 4796455, 14164742, 11995273, 1531369, 13804226, 11326946, 14847366, 5027603, 23266981, 546249, 11209988, 295045802649899408437556053568, 85708089574466097467204726352726641957] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item143 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 9, 47, 6⟩, verify_sound 26 ⟨3, 9, 47, 6⟩ [23148, 8647, 204, 765706, 567048, 221364, 283110, 565029, 382721, 667248, 378966, 146826, 17374499, 1621001, 23769444, 26254980, 10717330, 14242579, 24805460, 12042377, 18616364, 25778432, 16046093, 14323960, 3300626, 5644791, 3511303, 22354345, 605913, 20759311, 17113447, 9620268, 6761893, 15978137, 545827, 24432749, 17537061, 15852802, 3421272, 482692, 18550162, 14736013, 2658761, 22194617, 18024493, 26792322, 20402498, 23422246, 16423425, 14798562, 17061110, 18532407, 10526899, 10497550, 3924421, 20491460, 7748183, 2635461, 20145621, 638094665, 365605228860048874707499952912559414692] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item144 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 9, 46, 11⟩, verify_sound 26 ⟨3, 9, 46, 11⟩ [6249, 15045, 23043, 702048, 463380, 408305, 594183, 532600, 198312, 25128, 360737, 372849, 2332021, 740869, 15309301, 18877805, 22799460, 4580577, 14158553, 4215601, 1128756, 12192823, 9971890, 18562338, 23343413, 10881812, 11252526, 13207124, 22818256, 10062481, 13317863, 10707105, 23312006, 19339445, 14947975, 26488437, 11764034, 16492301, 6016269, 26545569, 12727858, 2382962, 8131171, 2273476, 17598487, 18077056, 7481034, 9869835, 25513441, 23879300, 16107714, 26519968, 15992259, 18285029, 13099600, 11044367, 5033199, 24335698, 28345144170855974, 475884687243641793275180115548449812534] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item145 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 9, 45, 16⟩, verify_sound 26 ⟨3, 9, 45, 16⟩ [24590, 13826, 18841, 267826, 263299, 416809, 244067, 839189, 525383, 833878, 329060, 20631, 23763496, 12302854, 14462616, 20663044, 5912880, 22036818, 12067605, 1847481, 4704038, 19115565, 1629861, 7013768, 9053863, 20600941, 13884998, 8733935, 15730965, 1474963, 20031045, 21367079, 11175488, 5760102, 10160785, 24773866, 7494124, 5723523, 3738100, 12963062, 25281314, 23626021, 26970730, 14140042, 19948792, 2569905, 4480530, 14832737, 24427896, 4500240, 13805769, 24748035, 11606674, 734565, 6808110, 15084019, 20484486, 227090706029900530301656, 620044892818602500828847460337079310696] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item146 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 9, 44, 21⟩, verify_sound 26 ⟨3, 9, 44, 21⟩ [19817, 4134, 20674, 569044, 824416, 655439, 499424, 626341, 500088, 708111, 237682, 734308, 17065188, 8076461, 2640024, 2726969, 2568360, 15510688, 23290373, 21604752, 10964181, 7351344, 19241527, 16324141, 9163532, 9864943, 24551470, 19612089, 19980854, 9111796, 5298282, 10035210, 24435093, 24248515, 18066937, 21082596, 17084654, 19219105, 20207008, 14869205, 25634611, 19444518, 24917356, 24324165, 11265127, 20490660, 3711297, 26949988, 12724710, 4672277, 12618100, 17905237, 3625001, 25514279, 6610960, 22037794, 22911805323930299691638532591028, 63279252866590380934969326388302263761] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item147 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 10, 46, 7⟩, verify_sound 26 ⟨3, 10, 46, 7⟩ [19992, 4334, 21549, 297548, 343412, 437440, 843094, 373522, 494184, 515472, 467299, 251953, 646801, 21104008, 26270994, 8838742, 1553987, 6052365, 70154, 757255, 18620066, 17368430, 3726570, 21472371, 20155798, 8598137, 9647175, 22203767, 22592291, 6891694, 6394230, 4830496, 10178990, 8913603, 21141582, 17989741, 23546161, 7934733, 8404362, 25477763, 26644687, 25846856, 15477043, 710827, 5024854, 12321237, 10274180, 16351879, 17838762, 10193685, 5768441, 4458255, 9096229, 6838058, 4524567, 19438309, 10539406, 16297189, 21577382, 9704353861, 695586131634913395289940091887061485593] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item148 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 10, 45, 12⟩, verify_sound 26 ⟨3, 10, 45, 12⟩ [25745, 18103, 17878, 147957, 597128, 375584, 222708, 337100, 688584, 516200, 631193, 78311, 803617, 15116867, 21269267, 7439880, 7651498, 23315480, 13127108, 26523222, 23614565, 13812836, 18026547, 12880914, 2776502, 5735015, 21452171, 5718260, 26808675, 18243074, 16115332, 23354603, 13638407, 23481546, 11600117, 20229866, 23379526, 22656662, 155909, 3791916, 26478071, 10498830, 8754218, 4268054, 24226456, 9908402, 11068089, 21509906, 11175631, 4538739, 1303634, 12111974, 15286466, 2592161, 6719669, 6333623, 10235313, 19432919, 93632740842298677, 734001556920997436697333788630050789999] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item149 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨3, 10, 44, 17⟩, verify_sound 26 ⟨3, 10, 44, 17⟩ [2343, 11524, 12993, 440710, 843300, 184679, 384577, 500361, 285490, 576525, 351907, 205409, 821965, 6456611, 1755348, 16864710, 5751544, 23862739, 19011884, 17027881, 11044340, 13389127, 14834181, 4689300, 17149955, 12043513, 12002061, 18294194, 15224919, 21070912, 24354979, 25236084, 252215, 3582422, 25279270, 286350, 19385780, 2530417, 10044192, 1577354, 22584005, 13277200, 16524610, 4981077, 26783445, 8820298, 6368439, 22537323, 5586641, 18959736, 7952708, 1822105, 25519733, 8945836, 2376462, 20469029, 132527, 28279065166310973761672612, 28229476661887350049055343463930545814] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item150 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 0, 53, 9⟩, verify_sound 26 ⟨4, 0, 53, 9⟩ [1803, 10752, 2352, 20857, 17027787, 24413892, 13194289, 5847411, 17207745, 21603474, 20405920, 13796439, 20656593, 23179477, 24656296, 23500912, 17578803, 19700353, 10241103, 6808240, 3781988, 22848748, 26725761, 5811594, 4731658, 10117329, 26548232, 18972906, 14229209, 20716710, 12715639, 4464181, 14796421, 2566823, 21077408, 18886827, 7021330, 15895172, 2303336, 504918, 17828452, 19454408, 25926786, 22384421, 10534440, 376517, 6559022, 13731093, 24240554, 16058967, 14921440, 26301740, 9056739, 22532419, 137977, 21514541, 26445553, 24509877305528, 475922739003473124120200310436228768130] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item151 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 0, 52, 14⟩, verify_sound 26 ⟨4, 0, 52, 14⟩ [14130, 17734, 11701, 23064, 14754176, 22252834, 19613161, 26337602, 24418947, 21055717, 17930700, 1818857, 147779, 1463827, 13894213, 16363620, 20141544, 8427285, 24635057, 13389159, 1134287, 19399284, 1517206, 18308449, 13197967, 17976434, 26452481, 23434633, 185814, 4622702, 1298083, 2830661, 11803156, 26501488, 15937098, 21456010, 78349, 1385197, 16955983, 24360133, 6889654, 10926713, 22774313, 20686857, 15832875, 689291, 4905769, 20260273, 7490296, 25375081, 6375200, 9113012, 14927107, 7856180, 2636548, 4876006, 448164715975123581972, 199675944693823376938375292440934001096] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item152 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 0, 51, 19⟩, verify_sound 26 ⟨4, 0, 51, 19⟩ [4106, 8960, 21874, 5462, 313493, 5701729, 9542284, 6439601, 2299443, 26861136, 19208610, 238732, 4761282, 14419338, 6774261, 26974985, 15123074, 502434, 21308909, 26295953, 5692050, 11287822, 4243053, 16287001, 679474, 12171415, 9101925, 7879051, 13176503, 11586573, 22328876, 5482617, 13305570, 8510706, 23898663, 24140365, 12271779, 6610440, 10576449, 6052468, 175622, 6801881, 7026803, 24293642, 26595553, 2679145, 26884452, 3654252, 20165380, 9033511, 1125652, 22496525, 7422723, 16819843, 15962390, 28056464771240021923057864817, 343175823260102753920212894804510659351] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item153 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 1, 54, 0⟩, verify_sound 26 ⟨4, 1, 54, 0⟩ [11720, 25260, 23177, 8533, 468345, 19063330, 12172517, 23757386, 15809142, 510757, 3657811, 9867765, 3743977, 2280683, 12323088, 6605155, 15024929, 3287672, 26716209, 21578928, 20137316, 8500758, 10898487, 4720648, 15483469, 1663247, 14686356, 747124, 9217812, 6732972, 22381783, 24429812, 11552023, 7350937, 1722072, 2139318, 10597062, 16815750, 10783409, 20681088, 13048599, 8065111, 13894757, 13635381, 16529137, 2920492, 6888773, 14867460, 22548206, 26422989, 13091570, 19022965, 25410048, 11967892, 16028326, 7453377, 12894824, 20351221, 18244941, 60650837350452108483034495917335191733] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item154 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 1, 52, 10⟩, verify_sound 26 ⟨4, 1, 52, 10⟩ [4673, 20809, 18127, 12880, 779893, 19672485, 23433685, 23680522, 12674389, 7083087, 3813158, 8804366, 2407562, 14228760, 16373901, 14254262, 24913583, 9636517, 20394537, 342541, 1581207, 8477925, 4612117, 19182058, 24297478, 20302036, 5603732, 2905362, 16557579, 9045318, 17523960, 18452202, 7033397, 14789865, 16850551, 8502935, 11853346, 18207789, 12764633, 10937859, 22839843, 1540846, 19440419, 17973880, 13864969, 26394196, 6704397, 1160646, 21780704, 14301783, 23533154, 11938049, 7460908, 17434663, 5444385, 3147913, 7898890, 293796302305519, 731760462220854481953255681365654110809] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item155 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 1, 51, 15⟩, verify_sound 26 ⟨4, 1, 51, 15⟩ [20650, 14672, 3562, 17716, 397684, 23636750, 14885923, 14753036, 24917029, 8900696, 15739588, 12929462, 16474265, 11622585, 11242084, 10795693, 25288230, 9869415, 14929394, 19127072, 24615060, 17569154, 3597824, 26480756, 2120333, 10076405, 577300, 711723, 3868307, 23437360, 22557240, 6659874, 2156113, 20185561, 16172393, 15907381, 8136416, 419492, 3525973, 1261841, 1694380, 9058455, 6575178, 2362770, 5554663, 12784659, 12050445, 13764051, 12001701, 6897845, 24645159, 19602021, 9587468, 21192071, 10028377, 12148144, 4982316825300182622001, 1023074249302908374964104703805643865483] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item156 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 1, 50, 20⟩, verify_sound 26 ⟨4, 1, 50, 20⟩ [9706, 4706, 116, 10822, 167379, 7453907, 5775993, 1226279, 9444097, 7415499, 25845261, 25242895, 24125188, 17999479, 10573977, 468662, 18027596, 3526353, 24577411, 22261904, 11034925, 16169783, 19552353, 450127, 805282, 16311664, 18175105, 2381217, 9186711, 23341509, 16557260, 23281742, 4568270, 24201927, 3422997, 16465971, 11232659, 21610890, 21468484, 531915, 5487701, 24820265, 19419701, 8835878, 3294829, 4203303, 11706770, 6039604, 13372629, 19181028, 7944840, 183093, 24498369, 3735945, 1870376, 170246999529477232479610483405, 640304435157184728908951116152515937653] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item157 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 2, 52, 6⟩, verify_sound 26 ⟨4, 2, 52, 6⟩ [482, 19112, 7832, 11725, 459491, 124449, 11848711, 833001, 17257633, 106667, 16996723, 20169804, 9134169, 23639303, 19543247, 17491348, 26416432, 8969636, 20721672, 14965989, 11067860, 9180961, 23567939, 601174, 10642665, 6763256, 21280840, 17579653, 2693473, 15839274, 25508461, 13284680, 10510471, 24959506, 22595744, 22777907, 21706240, 7060836, 16928407, 5596803, 6569090, 15419681, 18189728, 20654275, 21548770, 26515506, 7867534, 22517283, 24464139, 22096265, 3465898, 2348400, 9516214, 26843531, 1290390, 19301868, 20431237, 9589969, 575276782, 315430942206849406805656916651458332419] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item158 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 2, 51, 11⟩, verify_sound 26 ⟨4, 2, 51, 11⟩ [23759, 21522, 2062, 19705, 44471, 35463, 21519974, 5935671, 10666350, 25311650, 23585456, 9054421, 21607585, 11079300, 13294612, 7349829, 4220098, 6467840, 12334118, 10126446, 9842319, 5027315, 15827457, 16988963, 20260392, 2442021, 11552419, 16077895, 21144695, 10589544, 12699234, 18438452, 1886870, 15319617, 17878710, 4606192, 18303353, 4962561, 8531501, 20220395, 9223314, 13146262, 9637496, 7038024, 12596545, 24732057, 26549673, 11294999, 22464587, 16424336, 24200425, 25927365, 25375200, 8885720, 23540032, 4624135, 14363952, 9586255911835751, 54668726430118543890805358926951549464] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item159 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 2, 50, 16⟩, verify_sound 26 ⟨4, 2, 50, 16⟩ [16501, 12360, 14547, 25604, 302169, 237697, 19648872, 24470764, 6787792, 25336451, 567607, 5890786, 18113199, 25705782, 1706135, 26762415, 13945398, 9817333, 16128374, 21250294, 15224514, 18070862, 3925351, 9548112, 17977923, 3613419, 6438952, 20684564, 18890337, 17142546, 4834986, 13314276, 5249142, 1532098, 3589529, 16942400, 23673504, 25677826, 4506805, 15807496, 26941876, 625208, 24548719, 17868244, 5590316, 2798345, 26432947, 14469294, 11942613, 21161004, 14232656, 6892289, 8815731, 15772675, 13967527, 7825074, 17401336251257229578828, 216848967022296261276053250218134215689] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item160 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 2, 49, 21⟩, verify_sound 26 ⟨4, 2, 49, 21⟩ [816, 3306, 25845, 12041, 792269, 13571, 10267735, 1761741, 8970036, 21181191, 23417237, 1170710, 26715336, 19452213, 25498031, 247500, 6672837, 18168537, 3362159, 22588867, 12620450, 10028292, 9490176, 16927508, 17502296, 11986307, 6620240, 7867682, 17420367, 26378562, 16828168, 23283083, 19320133, 24629834, 1839495, 5781767, 24909972, 493206, 24358476, 18462724, 12932719, 3595474, 3288819, 9023663, 2308342, 14325041, 22530120, 7775955, 12855817, 24602176, 7485999, 11711680, 661090, 26412195, 19355376, 12162355104580110904521674536014, 868666642228549131877386256801945180931] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item161 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 3, 51, 7⟩, verify_sound 26 ⟨4, 3, 51, 7⟩ [14596, 24068, 4536, 1800, 640295, 285011, 600614, 10718944, 24159918, 3620953, 1644039, 2736545, 14133538, 8980813, 9223831, 24435317, 6076468, 12033296, 23277707, 11948497, 3195480, 104114, 15418023, 21292743, 20122968, 7897261, 384336, 17940236, 8971907, 21419792, 724121, 2675286, 21249112, 4201638, 19027661, 6304089, 26576429, 24301186, 13354664, 3696237, 15117920, 449748, 4860097, 6037067, 10083916, 15935057, 25902225, 8109348, 2308264, 16985324, 12670318, 11189637, 511081, 5976865, 19715119, 1774188, 8731398, 25528489, 10036609102, 700733831139363723434302185661172193705] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item162 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 3, 50, 12⟩, verify_sound 26 ⟨4, 3, 50, 12⟩ [22085, 8212, 6866, 1815, 741028, 678385, 787248, 6598984, 8578755, 10591670, 24119427, 12861190, 23639816, 11713283, 21433074, 14296805, 24387366, 26837218, 26252530, 5985624, 15132331, 18308906, 20697608, 8992889, 12632399, 6758442, 20382794, 3681365, 15937059, 22457072, 5747795, 25533750, 18649126, 5812672, 3578036, 16255172, 17830200, 22332017, 5771810, 7484783, 9491218, 6980851, 3342665, 25801410, 26885707, 19969775, 12699988, 4663540, 4837448, 22810984, 100048, 4785516, 9931161, 18587154, 435669, 7733749, 9614059, 396963844407729622, 383741583180663867243467505240527615554] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item163 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 3, 49, 17⟩, verify_sound 26 ⟨4, 3, 49, 17⟩ [19693, 4726, 6729, 11725, 558502, 798979, 843206, 6820938, 18224835, 6952693, 5518411, 17280128, 25614694, 24401679, 2332457, 22270288, 18899693, 12104995, 23082657, 2825554, 15305366, 3391940, 14761576, 15877376, 15948329, 22756901, 3851877, 12788291, 26623243, 20726563, 26790294, 10151543, 14124229, 19979664, 22022188, 16864577, 25634420, 14934194, 22400335, 24256080, 10607857, 4597261, 21023473, 24489994, 24207904, 7645999, 11291278, 26477860, 9602164, 19386646, 13249555, 17508500, 2917608, 6444480, 9186820, 15506435, 965899526510375308823988, 213079857317041812067357284048973348975] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item164 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 4, 50, 8⟩, verify_sound 26 ⟨4, 4, 50, 8⟩ [1130, 19076, 18133, 23015, 114829, 841847, 790066, 823343, 20487844, 12845833, 18212032, 10904229, 2144429, 24563978, 7481897, 17533209, 19222295, 26696337, 7385171, 23485576, 12753232, 1325840, 11147897, 11681109, 1484148, 10723821, 24749217, 19564745, 14685901, 5914983, 10133936, 6017273, 2610798, 3360789, 2450128, 7438706, 24143270, 6688849, 15392016, 9556576, 2117942, 4988369, 6763064, 11626053, 6675024, 24414987, 21472312, 3550821, 5767567, 13654065, 18093839, 2350548, 6572437, 17020495, 3521540, 22465593, 3736936, 23694794, 324411051417, 314561167999553578967421101900279457088] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item165 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 4, 49, 13⟩, verify_sound 26 ⟨4, 4, 49, 13⟩ [22128, 7592, 1160, 10403, 662697, 156259, 245168, 496995, 11208115, 6642965, 23077368, 12760199, 14921126, 21599800, 9692651, 70356, 16360657, 14715249, 10257943, 20170822, 24565280, 11165493, 11815054, 3750518, 11592212, 2866897, 9448591, 8126965, 18431169, 20004249, 23448588, 200490, 21479528, 443719, 23890566, 8467001, 19326100, 1162036, 22136556, 4953162, 14985997, 25625097, 12634886, 3453261, 13377744, 17124034, 18896240, 23247591, 13928918, 10127601, 20677800, 4760277, 1683914, 12353702, 25277015, 21151884, 19568395, 4311115967789277652, 813491713471312521031202197967896393361] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item166 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 4, 48, 18⟩, verify_sound 26 ⟨4, 4, 48, 18⟩ [21704, 4583, 16471, 26211, 87841, 222764, 547417, 537929, 1614403, 23276171, 2446624, 17965395, 14949961, 11736110, 1413203, 20583766, 24776712, 5727603, 10502297, 12738632, 1649840, 25594357, 23545208, 22550609, 13687908, 6039599, 17451403, 9945688, 24564844, 6895700, 24419513, 5525909, 8081464, 1326518, 23381199, 24349252, 20134288, 26608777, 14209031, 3321878, 20164341, 24304010, 18317490, 21806185, 6597901, 24317715, 20341389, 11001383, 20069024, 9208259, 3727860, 13649234, 17243242, 22275780, 112088, 5320105, 64780781562022394352610310, 730318717114078086435475323373423275702] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item167 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 5, 49, 9⟩, verify_sound 26 ⟨4, 5, 49, 9⟩ [23558, 19616, 10248, 22083, 265419, 373509, 567983, 451027, 635592, 8873135, 1296079, 2406081, 17902692, 12276751, 15454631, 12798114, 9848981, 23855687, 8171556, 3386966, 25371283, 23728526, 21315694, 7888293, 25938247, 20069890, 22565670, 14729809, 25827633, 20461013, 5706448, 8789296, 21087906, 6624301, 3160429, 19669236, 5908081, 2534184, 9767159, 4462274, 18229867, 6013964, 8819041, 16081420, 24633717, 21530191, 1883747, 10225379, 13643569, 23377990, 26356176, 4515520, 9453775, 1694854, 20125351, 25880130, 3640042, 21368608, 12912200799273, 69597739900094476118168687654434819786] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item168 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 5, 48, 14⟩, verify_sound 26 ⟨4, 5, 48, 14⟩ [25193, 21905, 15568, 2804, 724204, 529857, 692325, 307396, 346861, 20613686, 25511371, 18325650, 9917765, 12245650, 10492161, 13775464, 5259719, 12650024, 22848880, 14114144, 3751667, 12772500, 9999075, 1874372, 16459349, 15010866, 1835718, 613175, 12161548, 2346313, 5525715, 11688354, 9160288, 10097734, 26319594, 8512240, 15511027, 14770848, 16875922, 5966413, 10577543, 25821676, 22136233, 5624225, 1544532, 10771206, 15981955, 19063240, 7473688, 578055, 12117411, 26622611, 13845679, 23123147, 7382550, 7791097, 25763176, 801338341945810649383, 990924034293000260062650260788708427973] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item169 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 5, 47, 19⟩, verify_sound 26 ⟨4, 5, 47, 19⟩ [10953, 11886, 1653, 9771, 623174, 211188, 790632, 468656, 559381, 713898, 20452630, 671289, 13707908, 9962242, 23758905, 26457650, 7921008, 21350577, 10768676, 11264492, 20102500, 3885327, 3508429, 24270147, 2777132, 769707, 20198871, 15241285, 1781172, 17578071, 10966607, 12815366, 20337848, 15872717, 3612825, 23307668, 17124468, 20153677, 13159513, 21430455, 5963910, 12846672, 26476791, 9439737, 24812001, 12951107, 19208503, 11748697, 23570008, 1225745, 23597646, 8139812, 8916135, 6333560, 9882008, 26741446, 6625798700709424861377201612, 820368059750593857258836993082866209241] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item170 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 50, 0⟩, verify_sound 26 ⟨4, 6, 50, 0⟩ [12404, 7505, 21250, 25687, 407622, 742759, 647887, 515117, 184360, 479972, 12306832, 1692175, 3466384, 22288748, 9644854, 25677831, 6958800, 19075744, 3612695, 26458864, 23398950, 16960778, 19446384, 16146852, 14091442, 25378345, 3715405, 16822402, 20685321, 12035129, 26713745, 25449027, 6018254, 15915592, 18947332, 22817511, 10038400, 5636457, 10541204, 3774888, 1849639, 19343489, 13407913, 19948075, 17870272, 23548962, 22130099, 22455631, 5589474, 222861, 2528616, 23630067, 181686, 24414833, 24908902, 19564569, 26919149, 10591635, 23192844, 4997123, 20064583163284785934377393416011269802] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item171 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 48, 10⟩, verify_sound 26 ⟨4, 6, 48, 10⟩ [14934, 2377, 11684, 11744, 302894, 331361, 179310, 342257, 241835, 243382, 19320376, 24661352, 1804807, 11259368, 13840884, 16832070, 1527013, 13412110, 10168948, 23637075, 15121620, 18523506, 8961102, 20744388, 26914199, 21771442, 17287572, 15262982, 20611372, 22143590, 4674960, 16074905, 26576173, 16521959, 3529351, 18597890, 3162550, 21006769, 10683661, 1544982, 9984401, 19107912, 17236117, 24912559, 24816384, 4495368, 18014244, 24271109, 25693228, 726323, 6403819, 26224806, 17877283, 26937578, 26869936, 22187586, 10637580, 6065908, 409113050090768, 694691853076982442308367183454946101042] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item172 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 47, 15⟩, verify_sound 26 ⟨4, 6, 47, 15⟩ [22763, 17537, 1795, 20528, 242340, 503235, 278868, 740773, 572035, 614146, 20987064, 24754316, 808455, 8796505, 17598788, 24192772, 24330312, 20145155, 8021347, 19573302, 20258264, 18994989, 8437298, 2557556, 11100867, 3297829, 14885289, 18583059, 26259052, 9083985, 24664327, 15271117, 5298624, 17577199, 7657681, 10065290, 12707520, 21471341, 26785125, 8535726, 9594359, 369250, 18225801, 26813479, 16079917, 19011877, 11601300, 24283861, 22588704, 16377132, 10934758, 11752752, 19270048, 5782260, 25494028, 8574328, 142918, 27176271879654677502093, 323171772631261659764834503201902559800] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item173 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 6, 46, 20⟩, verify_sound 26 ⟨4, 6, 46, 20⟩ [22734, 1177, 11376, 10649, 442983, 467991, 730147, 804099, 198032, 742483, 17900757, 18962797, 13828554, 21571041, 1327287, 22033895, 25367242, 20621613, 19017943, 26849543, 5900298, 278180, 9111076, 15080805, 9053431, 13808355, 15286279, 25761012, 13329682, 2432769, 23748368, 21814352, 20595912, 5286467, 20974918, 12904011, 22778305, 4427219, 10628403, 4734697, 21382957, 16340134, 19106294, 24663409, 20439057, 12038163, 11626152, 20718694, 23084837, 17944301, 2285934, 18300967, 18161839, 2545412, 2898344, 11756660, 54218300781558427952333755410, 628740067300983848514973607345925468936] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item174 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 7, 48, 6⟩, verify_sound 26 ⟨4, 7, 48, 6⟩ [18533, 17108, 2193, 19243, 385233, 305287, 623685, 464120, 482472, 667873, 298480, 10048596, 18255573, 11999524, 7920995, 23580679, 23246474, 26626112, 5592880, 17924371, 16855342, 181647, 22781289, 19112138, 25441738, 19642161, 16814695, 20036262, 20727435, 15303201, 26337449, 10559607, 22031792, 17146179, 4729333, 19612984, 11051065, 5442356, 7421109, 2827307, 19309582, 1749610, 24787336, 24908047, 1553618, 16985472, 12051733, 8182154, 1783885, 2860531, 12734657, 24337152, 13769208, 4967954, 13875328, 3292756, 3858956, 20371732, 741158, 785122489, 628920006172639314644078905592415657457] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item175 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 7, 47, 11⟩, verify_sound 26 ⟨4, 7, 47, 11⟩ [2730, 1554, 11426, 10027, 318608, 287344, 182816, 571147, 4203, 167400, 275809, 80038, 3692339, 12295797, 13830944, 12735178, 7083241, 9579724, 12845827, 19072739, 7134762, 15946992, 20398481, 23651497, 22170048, 3612916, 2152847, 4825297, 25461877, 2769704, 5807156, 15085208, 13385889, 14896298, 24619028, 15970386, 1760333, 8141827, 13417203, 18894536, 9882306, 16288278, 10593785, 10915012, 10798739, 26878322, 15412725, 23872771, 13817863, 10107950, 21421574, 22461576, 14255908, 19652743, 11252312, 14098230, 5943319, 21447722, 2416979435148595, 286129594276033126527416965649549870774] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item176 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 7, 46, 16⟩, verify_sound 26 ⟨4, 7, 46, 16⟩ [10408, 110, 10476, 23968, 134688, 353890, 308018, 86628, 73867, 664332, 83661, 15499669, 25931826, 2347190, 10532015, 6928720, 6866965, 8167538, 4969590, 14096871, 5292631, 7616105, 16140429, 21519114, 26424657, 25257685, 9589168, 16300769, 23315115, 4770927, 9152161, 20273208, 6554251, 15210087, 8144513, 16462455, 8850160, 22621585, 21465298, 2102380, 10687779, 26893869, 7031273, 16881715, 11554280, 3183415, 22158707, 15410948, 12335747, 306992, 9525025, 11964176, 5652981, 11584686, 10801348, 251158, 5327288, 360396862962535899508217, 838276167361905361862702030949643194760] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item177 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 7, 45, 21⟩, verify_sound 26 ⟨4, 7, 45, 21⟩ [10959, 3438, 20582, 5866, 5196, 838121, 251449, 528774, 577989, 547456, 771296, 9570743, 17246903, 9034022, 19603700, 21283987, 15739467, 15302765, 18109835, 20319969, 8751748, 25168686, 23551203, 12333760, 11981079, 14454089, 6366673, 7014195, 4236919, 16858873, 12280484, 11310384, 6448397, 17444517, 1468070, 16298573, 16431340, 5360140, 8978638, 4801962, 25678578, 2141720, 26871222, 2362899, 313517, 5750824, 25311624, 4302605, 8078340, 7674355, 1756945, 3185749, 8136786, 9804373, 25209477, 3773679, 6606552726990421538899648316086, 728111094660100687802782939898099940618] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item178 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 8, 47, 7⟩, verify_sound 26 ⟨4, 8, 47, 7⟩ [240, 8240, 4139, 452, 798184, 496929, 330993, 692754, 167537, 212739, 726272, 56906, 22131990, 6337868, 19667641, 298703, 19180143, 13846983, 15373974, 10708116, 4435026, 2632808, 1789735, 24261221, 19279521, 8530631, 13407700, 11810912, 8140405, 6050060, 21088048, 804524, 18031202, 20724148, 23857497, 10961656, 2107897, 10141807, 19244246, 9222890, 7749042, 4828899, 7969410, 17981492, 24687993, 23443757, 607511, 5488274, 10212793, 25856044, 2573604, 5260770, 7647988, 12093236, 6381166, 14166688, 2415116, 7060997, 20234432, 3647091873, 409434819412783108380320696525278727704] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item179 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 8, 46, 12⟩, verify_sound 26 ⟨4, 8, 46, 12⟩ [13816, 21554, 14691, 4856, 319573, 769607, 838935, 23048, 663661, 205173, 233033, 39577, 15209681, 5488753, 18562432, 25868323, 26648656, 4796108, 14395603, 7775253, 21734483, 7978337, 3642457, 15076052, 16835204, 25700934, 23280233, 20698240, 20978185, 1478863, 16293256, 18125258, 15509634, 11618694, 20462616, 754759, 8638841, 4773494, 10783749, 18239810, 7705880, 5943412, 26906348, 3324326, 26391314, 10912199, 8064143, 8866230, 19973484, 9619713, 10895958, 22565416, 11113248, 5690689, 72427, 20110097, 12331497, 24586033, 741669430070306274, 103080094125876477099952906074512122039] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item180 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 8, 45, 17⟩, verify_sound 26 ⟨4, 8, 45, 17⟩ [15670, 26025, 22617, 23649, 707045, 312427, 268935, 49875, 657814, 278904, 463881, 117305, 22135242, 13075251, 1256886, 20422104, 9840722, 18617780, 8902080, 2278635, 2548448, 4798669, 15248994, 4699177, 17571621, 9002467, 18516008, 18219703, 17600525, 7360961, 22389062, 24749736, 2364728, 17128012, 13249593, 5868759, 12621511, 7865106, 26590741, 3580553, 21738148, 26480687, 11251395, 24260718, 11719470, 9033494, 10657453, 4269264, 637059, 15079990, 24551024, 19247882, 19318260, 10641615, 23206982, 567910, 26562610, 7427731096943446770123333, 30117037567135544060426149291724194955] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item181 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 9, 46, 8⟩, verify_sound 26 ⟨4, 9, 46, 8⟩ [5377, 5538, 5671, 9890, 81004, 484951, 694361, 756328, 2099, 646155, 426453, 212363, 669382, 9934471, 20614190, 24563092, 21616792, 24633382, 4621620, 2839691, 15010019, 10216035, 9804854, 22424368, 15271476, 20987307, 15958293, 21804290, 15116871, 18270615, 20232601, 22817962, 4770999, 1425429, 16060801, 9184780, 6734163, 8970755, 4317190, 12769382, 24350777, 26465830, 9996740, 19683332, 7671368, 11822627, 12124502, 22616581, 8591118, 16112968, 8935908, 25248394, 8079859, 571561, 23888273, 4742265, 12010065, 21488803, 19182292, 345216136486, 287621325259953737051376536676933968590] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item182 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 9, 45, 13⟩, verify_sound 26 ⟨4, 9, 45, 13⟩ [23954, 15148, 2712, 26114, 268664, 691845, 547401, 623383, 277749, 244084, 377863, 741996, 305798, 25790691, 15016321, 10165573, 15204501, 23144653, 11573430, 16388685, 7978024, 23081478, 179502, 4987336, 3431937, 15252631, 824885, 22847245, 3791185, 5507634, 21022961, 22549286, 26594449, 17108429, 17039730, 19530037, 24554982, 431215, 23344750, 10631833, 1877617, 22799951, 11642519, 12813745, 6358700, 4411181, 1183306, 14867746, 2611986, 23634276, 3695097, 17444933, 9671064, 11124973, 12704843, 6040289, 13697219, 9819841, 845926606705970450, 654395708258677547744258615807376070000] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item183 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 9, 44, 18⟩, verify_sound 26 ⟨4, 9, 44, 18⟩ [25999, 181, 2521, 15670, 275946, 249604, 144835, 771712, 513346, 658689, 65643, 241440, 470496, 10133876, 17289358, 2678832, 3377775, 20288580, 11740493, 26511940, 17946390, 9622125, 2844204, 10537457, 17024196, 10499116, 1294053, 19603480, 18986679, 22240921, 8020040, 17406359, 4901408, 10662258, 8800677, 19073672, 22753569, 8044855, 11589744, 6570785, 24465857, 6821336, 26425111, 16797386, 4546679, 18196078, 8168201, 20104483, 20690472, 8871268, 10720462, 5741206, 13121230, 12333206, 3546693, 10682969, 4247217, 789529376027630322473523730, 115994788144795981219350484762156682785] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item184 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 10, 45, 9⟩, verify_sound 26 ⟨4, 10, 45, 9⟩ [791, 19241, 10400, 3564, 173204, 657815, 465172, 52772, 11565, 240896, 18130, 798854, 755878, 412006, 19447216, 17288280, 22381681, 14325558, 26650836, 6837330, 13886024, 9511697, 10800144, 6785027, 23236327, 20751030, 3525956, 7659065, 3965064, 19052693, 12758483, 11607652, 5476769, 26918018, 9635632, 10558252, 7879242, 11221265, 21485577, 15959424, 19390516, 17875595, 16038649, 15510168, 9163990, 22371507, 12833483, 11980528, 700966, 4986390, 24164461, 15094193, 20455768, 23135532, 3818741, 10600526, 10159683, 15111431, 1761647, 5031289528823, 415637180851798842992682411214675509717] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item185 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 10, 44, 14⟩, verify_sound 26 ⟨4, 10, 44, 14⟩ [25891, 25091, 2697, 1481, 797139, 215522, 46536, 397845, 594595, 39075, 532151, 310285, 796269, 842965, 14683861, 17262121, 7848119, 284197, 9833223, 24629044, 768650, 17387752, 5941996, 9801158, 2155186, 17838563, 20189686, 24167874, 25733512, 3393580, 12962599, 18190950, 20175412, 13048966, 23257291, 10995297, 205400, 5574663, 13227028, 21125933, 10577255, 6836591, 8473716, 17400522, 22537218, 13740613, 9593910, 13148882, 4765432, 16526373, 20260011, 23595245, 10685709, 26740357, 16406733, 19192973, 5713640, 16788557, 937062235848182912360, 568261440272435733044755815537271439669] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item186 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨4, 10, 43, 19⟩, verify_sound 26 ⟨4, 10, 43, 19⟩ [26116, 15522, 17891, 24757, 145780, 123916, 742892, 344088, 480393, 498795, 66039, 449681, 549100, 413444, 24449032, 6344325, 14163686, 2418001, 22846059, 13361354, 5523040, 6610478, 20269826, 25601078, 19087479, 22099425, 13916483, 8597299, 3155508, 7604757, 5691523, 2147334, 12066934, 18245031, 21365901, 21237838, 20651337, 23286351, 22229453, 9560528, 22335987, 8906485, 8167826, 24130881, 15500822, 18189093, 1493076, 21737046, 3735905, 1647783, 18621845, 5610643, 19333461, 6807908, 14930696, 10964709, 19716272, 27914412841402902890570394240, 771588620672323533085411130930706800069] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item187 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 0, 53, 6⟩, verify_sound 26 ⟨5, 0, 53, 6⟩ [3780, 22800, 21611, 11720, 18199, 16527379, 708114, 9947299, 24524840, 23631220, 10009652, 6668789, 20580680, 17211593, 22284823, 15255687, 20069617, 12936757, 3423641, 23093029, 26728755, 25500117, 222350, 1673508, 11848365, 15308857, 26742324, 7868421, 13871617, 11208951, 6783218, 22753826, 25615556, 23548679, 12888740, 3384755, 24497857, 7094917, 19144353, 5789481, 25448642, 3813454, 11784790, 20982191, 26642471, 12961190, 12850515, 14975063, 4525064, 10963380, 26827906, 26576662, 13753518, 1611884, 16492299, 25265331, 5327183, 431504, 25767057, 1040129604236592980524905131389822740133] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item188 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 0, 52, 11⟩, verify_sound 26 ⟨5, 0, 52, 11⟩ [18649, 4437, 23873, 19503, 19170, 14014543, 14735084, 22328339, 5956686, 2626025, 6082689, 22045036, 18429395, 22590599, 660870, 11842306, 5815531, 3289110, 13189174, 15489841, 11552462, 21349478, 21733425, 10763668, 20688066, 6858817, 7670828, 10176867, 3398132, 12069077, 14790916, 2253319, 12666643, 17504869, 4213527, 26354691, 2376160, 21259728, 9625870, 19211496, 26712331, 16987395, 23773491, 13806292, 14335559, 10227378, 13717747, 17181495, 1887576, 17963319, 26664391, 22812840, 14156001, 14705972, 25681005, 11585711, 5360790, 5894777805940759, 91728025623204524052712218511101630933] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item189 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 0, 51, 16⟩, verify_sound 26 ⟨5, 0, 51, 16⟩ [19638, 10645, 5513, 21623, 2317, 23600909, 6379299, 11712807, 23532098, 1151600, 6624527, 7121012, 3649033, 15060458, 8111491, 12208288, 24333326, 21288996, 20355758, 1500776, 19257901, 2264848, 21616055, 13189856, 24925746, 9175191, 3791953, 22077936, 15751970, 13206996, 10766528, 7525401, 8537902, 15868980, 4556021, 6006831, 18891402, 14765362, 6468932, 18288199, 2115178, 15099174, 25235694, 10727638, 6859841, 9936597, 3683016, 26403211, 25757476, 2403604, 16162060, 17057542, 25539882, 112263, 12633591, 4744854, 666750335900365797471749, 799822934351839349420526378307558777519] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item190 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 0, 50, 21⟩, verify_sound 26 ⟨5, 0, 50, 21⟩ [26035, 3232, 3892, 6178, 24325, 11032952, 1873613, 5516335, 12729142, 17052889, 13375822, 13296933, 26564623, 8950450, 24207961, 18293781, 10173172, 3675784, 20678326, 22810903, 25832579, 1348108, 6659664, 21027378, 10989805, 16856088, 18990816, 5946634, 17244244, 23669039, 6786293, 3590310, 12603817, 2428945, 6775062, 16364324, 16785165, 19172011, 6939124, 9657479, 20403463, 2725319, 13802833, 18140166, 18918020, 24627275, 18078835, 17032747, 10497141, 15807216, 12007145, 14721652, 9219462, 19973514, 2821156, 24539981213017101403642037592112, 485814188172241336155621005739711732773] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item191 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 1, 52, 7⟩, verify_sound 26 ⟨5, 1, 52, 7⟩ [23796, 10784, 2272, 15692, 6418, 329317, 16963649, 795115, 5498561, 1872471, 24939141, 18104907, 15295650, 14290259, 6369828, 12867033, 24249041, 3744983, 643413, 8491687, 5609961, 15076388, 18079957, 5261717, 14096777, 9478570, 13647462, 4828393, 15024203, 15417961, 9535960, 200393, 19531525, 22517200, 8566263, 17585199, 9114240, 21705227, 9028921, 24447605, 26752787, 1432999, 18921738, 26549837, 17531268, 3573903, 7857516, 14358852, 10148610, 15348343, 20043350, 18440581, 2609973, 3392152, 25736548, 17865507, 17915663, 14932323, 6989128337, 910579237577715351766251351737030617867] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item192 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 1, 51, 12⟩, verify_sound 26 ⟨5, 1, 51, 12⟩ [2069, 2538, 13443, 5638, 1465, 678567, 17968931, 13324039, 8110098, 5328331, 25630816, 8980726, 20323050, 16394806, 12618372, 25202764, 11082152, 20284885, 6932207, 2298605, 13357362, 10700451, 3642923, 14786093, 19021910, 6964629, 23613856, 10237252, 9770081, 826132, 20040377, 7669006, 9161058, 6064917, 321102, 20583855, 23188037, 8596720, 25934216, 16300747, 1592614, 17474947, 10899824, 13413135, 17866208, 11542647, 20698472, 178487, 7652132, 26714295, 1795315, 4884056, 16336132, 2410286, 6046185, 11970264, 17210380, 808018589569264068, 666387410841065305245937030576755739361] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item193 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 1, 50, 17⟩, verify_sound 26 ⟨5, 1, 50, 17⟩ [25834, 4177, 16803, 2453, 18169, 167712, 12106892, 14788071, 17565216, 23247129, 3952972, 7028448, 2735686, 21181593, 5560561, 12902823, 23741112, 10530413, 15250496, 16819447, 4500984, 13246894, 11666128, 1255138, 20124408, 6652537, 3815114, 21437157, 504327, 20174000, 8603329, 8901782, 19598080, 20658997, 8539250, 344341, 21337519, 20235656, 2369714, 12747895, 5505433, 4873255, 24727597, 4540880, 18489096, 19695212, 17271161, 2280905, 7447275, 10978775, 22325873, 19300469, 1650133, 12333269, 11289702, 10034260, 25781852386739382879653238, 13004535413574917621882470306909183604] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item194 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 2, 51, 8⟩, verify_sound 26 ⟨5, 2, 51, 8⟩ [17043, 16461, 10311, 21923, 6952, 808161, 821546, 7800532, 1563939, 463920, 14279237, 4728935, 2888051, 22101714, 16259476, 24154726, 3540593, 12133845, 17161004, 11814569, 12342051, 24236293, 6381080, 6436625, 19346764, 21282986, 342550, 7840940, 26677585, 20198959, 10275155, 23529635, 12666016, 21568806, 4969657, 14361748, 24958680, 6885633, 21055905, 16057645, 6783726, 8635746, 24372243, 118225, 22296676, 3945136, 252245, 13053747, 6628077, 10231136, 18559329, 6029462, 21743168, 24498732, 20650151, 3424847, 22517094, 25440399, 70406104480, 653200712117908740790965813028229104940] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item195 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 2, 50, 13⟩, verify_sound 26 ⟨5, 2, 50, 13⟩ [1417, 21906, 15760, 261, 16993, 248628, 120889, 19445965, 11152790, 23781428, 1380849, 23313126, 1229606, 22472034, 15820109, 22357584, 12685544, 4198006, 6306378, 4250626, 17110318, 26913838, 13772480, 25308751, 25349932, 1743143, 11739703, 18008184, 12750247, 515143, 25823757, 14946026, 6808756, 6005558, 25398790, 22172046, 15044261, 9035787, 16920662, 19609184, 21563843, 20122027, 26525335, 7983129, 533937, 23447208, 20404770, 18494724, 6906213, 6442289, 2893448, 15836839, 15765034, 14829848, 9813687, 10739208, 417386, 6327043250806579719, 490005376756517924132501070312086070823] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item196 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 2, 49, 18⟩, verify_sound 26 ⟨5, 2, 49, 18⟩ [16788, 3850, 22631, 8439, 2484, 417240, 501142, 4692640, 10497089, 1161427, 4278992, 14960832, 12804325, 9555654, 18028321, 13081969, 24315184, 18261717, 6653380, 20989255, 8899971, 14109363, 19237913, 8479980, 22057258, 513331, 4442445, 26532977, 22798853, 21020750, 6720674, 26658998, 7864497, 8950336, 9068083, 14321671, 4989367, 21705898, 14999596, 12370405, 21779971, 13413056, 1781189, 21573993, 16343223, 26334446, 5889064, 16567953, 1486578, 25732322, 4819444, 12658948, 20723210, 23211534, 22176968, 12036308, 329559512014916311647075001, 981695365964839690981624974227311728281] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item197 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 3, 50, 9⟩, verify_sound 26 ⟨5, 3, 50, 9⟩ [3722, 364, 20194, 11822, 6640, 14578, 42485, 666664, 13289953, 16851136, 9887954, 16110934, 22798663, 18470594, 13141584, 26218094, 10098832, 8111531, 9686040, 12255890, 20340532, 11131095, 21017750, 3684621, 1125168, 4832522, 4964786, 3883617, 15347875, 80552, 23630181, 26456534, 2319860, 19672168, 12673177, 21403687, 7521955, 4205001, 19648654, 5557454, 2531026, 10003222, 1879242, 3952815, 5583352, 18170631, 9814197, 23514892, 18613999, 13638745, 24486501, 26904744, 8791140, 18985157, 18441376, 9507494, 24233769, 15121537, 15032629559786, 303586225957234049551686548675173657679] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item198 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 3, 49, 14⟩, verify_sound 26 ⟨5, 3, 49, 14⟩ [7341, 4106, 24051, 18830, 3783, 218553, 569455, 693735, 17062661, 2575479, 25404616, 6640086, 10570254, 17129775, 16560852, 19662095, 18627605, 15125777, 26549705, 6884403, 21269762, 26296373, 8008896, 4643298, 16915097, 24545640, 12855876, 5331310, 22503794, 6358456, 26317281, 9801964, 9225970, 18262772, 19617396, 12038229, 19948261, 12167284, 12585249, 269901, 1507909, 9100581, 23238769, 24654468, 17090598, 10539017, 5020721, 17911019, 5593113, 12750278, 20753833, 13336696, 25701493, 18046309, 17403958, 546187, 9591409, 278238557109756377911, 319156559148091339940115892309745618690] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item199 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 3, 48, 19⟩, verify_sound 26 ⟨5, 3, 48, 19⟩ [16070, 21043, 4692, 9318, 21672, 698167, 234986, 6764, 7940817, 4635257, 21041424, 12662502, 14901891, 1428268, 17467891, 1788207, 15250480, 4298177, 755509, 15980082, 21371946, 1662469, 19271334, 14165368, 6441986, 10595753, 16311480, 829839, 25461873, 23089960, 6838925, 14754347, 20005464, 18126530, 25397288, 8904000, 11624070, 24584803, 433508, 7439118, 1611187, 13328708, 14221849, 12848939, 21443247, 3933874, 21153865, 23434249, 5465331, 24420036, 17015151, 25314640, 4676021, 20232886, 24750763, 9154730, 19539593586189213766554689955, 823461562305900618087013570091459851029] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item200 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 4, 51, 0⟩, verify_sound 26 ⟨5, 4, 51, 0⟩ [10624, 20931, 7185, 15746, 4205, 407993, 841779, 253017, 299509, 15206615, 5744684, 4925171, 4215216, 26386624, 745896, 21135990, 1526521, 16455033, 25508455, 16901414, 24449069, 21211737, 1229926, 21250063, 23356981, 14131314, 12226287, 8443307, 20587755, 18550374, 20011608, 8983978, 19410310, 17175178, 24484661, 5365774, 22285061, 18242612, 17912343, 7527684, 19180996, 19570145, 25663637, 15477799, 12831384, 13175158, 19441775, 4267545, 4765912, 10656162, 3456620, 11213491, 25712072, 3527392, 1614217, 20349221, 14985890, 17085686, 75307, 16835123, 24389182139359912974256026477209538965] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item201 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 4, 49, 10⟩, verify_sound 26 ⟨5, 4, 49, 10⟩ [3785, 13808, 17676, 5688, 13475, 46635, 702603, 832588, 809226, 17161861, 1265074, 26512083, 8585785, 4997441, 20265025, 21420707, 3630227, 6659084, 8169493, 5487232, 4303247, 23448241, 16500021, 20170176, 25920198, 8015631, 6717807, 25475783, 25583265, 21124866, 21258347, 4725079, 5328422, 1155212, 3164966, 12836660, 1607830, 3677241, 4787697, 14854376, 6886882, 13227346, 17448552, 1807753, 11846099, 5616777, 16462336, 22841928, 24721795, 11607640, 14418215, 4537600, 11159853, 2792168, 1316655, 17479127, 10787478, 14730027, 714376024873553, 34166062891617293863887993406682678594] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item202 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 4, 48, 15⟩, verify_sound 26 ⟨5, 4, 48, 15⟩ [19641, 18569, 5527, 17577, 20746, 580051, 731810, 515686, 700136, 24653113, 6038606, 21455951, 15108747, 18189825, 14738962, 12033800, 23335437, 5948008, 13221635, 22780195, 14988440, 17838439, 14703719, 8881456, 26809588, 3203424, 1280338, 10670592, 25232784, 10523311, 237999, 25501105, 24201865, 25868403, 11258630, 14290741, 1754262, 14837004, 23867604, 2377291, 10961996, 6407501, 1311341, 15831282, 5265103, 9851495, 19139750, 6316782, 26778122, 20255457, 6344708, 16848246, 11684934, 14225088, 20669845, 18241839, 26460333, 10646526571134804252917, 242694699644125745828124166495253351777] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item203 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 4, 47, 20⟩, verify_sound 26 ⟨5, 4, 47, 20⟩ [13522, 22225, 16598, 6197, 20996, 111176, 278868, 262850, 658949, 6561539, 9975878, 11969264, 25642244, 24712760, 19709223, 17570337, 23109805, 801844, 18463031, 18146671, 13383273, 26947021, 20677794, 9788899, 6961829, 9526625, 12814117, 25844161, 19371616, 26459575, 9575794, 25483861, 20253158, 9087020, 11045894, 14844323, 2119275, 14307015, 13282850, 12790966, 18910338, 10718840, 25536146, 496330, 4642592, 12606707, 10636780, 26301166, 11683636, 9224879, 8742286, 7527541, 4653618, 13107444, 1136356, 17213554, 413709890085491498442094813903, 479313155383463935834976833541563897120] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item204 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 5, 49, 6⟩, verify_sound 26 ⟨5, 5, 49, 6⟩ [15767, 9382, 5133, 2776, 12368, 635208, 613931, 591089, 603183, 233026, 16993719, 4759641, 18233952, 3285357, 23667140, 1791785, 21170860, 8009028, 21509430, 1425699, 5723508, 10741376, 20283777, 4688905, 11649636, 20481191, 1259060, 8887768, 11717399, 26590926, 15909965, 6804057, 24369544, 16268000, 16931961, 10131247, 2253450, 14474293, 19405838, 12766918, 22531872, 23635008, 22171763, 15252545, 11210517, 25496838, 9902648, 9067856, 20715234, 5588656, 5972643, 3360908, 7725458, 15053098, 25224455, 17524033, 10706227, 25172109, 21277774, 604255477, 310471434037544825438599707351312353068] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item205 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 5, 48, 11⟩, verify_sound 26 ⟨5, 5, 48, 11⟩ [10946, 20514, 16888, 7856, 3541, 704113, 742568, 210056, 603207, 436879, 11310389, 23532579, 14369031, 11577926, 9686534, 2114283, 10649904, 19402469, 21247014, 4787817, 14896487, 10504983, 10718575, 10597928, 19929569, 14451851, 2229000, 21391019, 9920150, 10884664, 25812022, 2696560, 25641613, 5891627, 114261, 2596663, 9508353, 10195562, 14268469, 21759369, 16136996, 12012086, 13279734, 12333672, 6374423, 23693990, 3289638, 7365740, 11050756, 18592783, 25350946, 26812816, 12943639, 21443889, 7477430, 4906580, 9230478, 20986403, 7651836531279436, 781307107461880354870538183844407881750] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item206 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 5, 47, 16⟩, verify_sound 26 ⟨5, 5, 47, 16⟩ [7276, 19171, 18072, 4110, 2519, 723977, 239824, 88275, 212498, 450610, 19189511, 15093921, 24938863, 22484074, 9787793, 3841496, 20649450, 20424456, 4922729, 13976361, 26347535, 13703723, 16867349, 21433782, 1560683, 17261784, 22794572, 23900779, 8996161, 2613938, 4597496, 2753649, 564268, 5472601, 14386735, 19227342, 6743680, 15861251, 26920672, 7415991, 23120904, 8491431, 26581457, 13195269, 16949995, 11673205, 1257993, 15012392, 26453170, 14164469, 24334867, 21608818, 21402824, 13915315, 10097314, 19378436, 8460043, 631078162634991114891616, 354550968696399844618551131343327463481] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item207 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 5, 46, 21⟩, verify_sound 26 ⟨5, 5, 46, 21⟩ [9858, 25198, 25770, 1318, 12975, 51862, 706784, 729122, 730566, 218405, 2543973, 9777856, 5915894, 12162791, 12361905, 543882, 20035060, 8858935, 6892564, 14421047, 7421473, 14322248, 14368910, 12242733, 6031747, 17838665, 20691751, 12864582, 10727873, 18562583, 5675143, 113229, 16823046, 3389041, 11221554, 8639202, 26323492, 22298798, 21318664, 16884053, 26618994, 17571986, 23906069, 24479492, 6936687, 2660619, 10224355, 17191690, 16569522, 4199471, 10986626, 22162935, 24922118, 21800324, 475375, 26260994, 27309711342919297845446729652353, 1003183361082545096980241297277845781676] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item208 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 6, 48, 7⟩, verify_sound 26 ⟨5, 6, 48, 7⟩ [18756, 8431, 11916, 3762, 7841, 241827, 623405, 216855, 640308, 172586, 73033, 17470216, 2632966, 24719508, 26861226, 3466515, 24527623, 15250738, 25888949, 5441152, 17032393, 13882052, 18027317, 21763545, 402571, 3352624, 23242508, 8507460, 15812849, 19375333, 545271, 6310542, 14435973, 16372740, 9159690, 10990254, 11216339, 22282671, 1151502, 3886445, 26805526, 22466774, 1871589, 26782807, 25507074, 15402295, 12798498, 25532946, 23509266, 2437665, 1687723, 13688144, 15939312, 13213038, 466639, 16515371, 14802980, 26611173, 23450688, 4868924499, 408303667559366154398537299038273233109] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item209 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 6, 47, 12⟩, verify_sound 26 ⟨5, 6, 47, 12⟩ [12468, 781, 21728, 9927, 16136, 115476, 445092, 698487, 112129, 464649, 724212, 10016210, 9089617, 15863178, 20449974, 504043, 23211630, 23604015, 20433164, 20759014, 23126161, 5670217, 22824591, 25532003, 26429547, 12065879, 11745333, 1118726, 19064363, 6577802, 17174862, 14345962, 21290514, 24255649, 2117679, 8861314, 12049576, 9119904, 16943488, 2744557, 4492979, 9889427, 11075688, 18258021, 18220166, 1345863, 16035271, 19716119, 17870222, 13315161, 6955529, 8447219, 19675222, 20480471, 6471202, 26221225, 7059160, 139699, 624606965859498787, 148099417639512212373006895231920268430] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item210 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 6, 46, 17⟩, verify_sound 26 ⟨5, 6, 46, 17⟩ [23339, 24622, 7340, 3411, 12426, 638073, 712136, 337137, 184521, 314777, 640366, 15359559, 2410880, 25419237, 9143488, 25795083, 11944211, 23254307, 18996248, 5283142, 22023702, 13770088, 21345321, 16932617, 10555954, 26489522, 18036812, 24201707, 15928076, 25708977, 312786, 6578276, 16452388, 23641332, 1456305, 19948706, 9134209, 4207944, 3194673, 22368527, 11613701, 26916055, 7012856, 8553105, 15413892, 24468069, 20175159, 26741389, 7421593, 1580148, 9804356, 22488487, 20615885, 13751822, 26269450, 17451360, 14789674, 396110450745293239749297, 217174932407275300784765572621351312906] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item211 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 7, 47, 8⟩, verify_sound 26 ⟨5, 7, 47, 8⟩ [9011, 21224, 22680, 12005, 21081, 105223, 301636, 186568, 805201, 189862, 528074, 151726, 1827082, 7750835, 15122796, 10620553, 24129749, 17831432, 14734708, 2744672, 23346196, 1480163, 21194061, 280871, 18556692, 20243952, 22565251, 2566325, 23519404, 20388341, 9919717, 13126351, 2244345, 12736057, 19276913, 25866851, 24746061, 24191012, 1255832, 11183471, 22851168, 7911018, 19383649, 4444480, 2264647, 2710913, 2466217, 19249429, 25699810, 26761825, 23118272, 7056128, 14014930, 8487719, 17970862, 526889, 26351971, 20422148, 23299714, 128347256046, 521238118140947655997108799883593551170] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item212 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 7, 46, 13⟩, verify_sound 26 ⟨5, 7, 46, 13⟩ [21776, 24166, 4835, 18456, 5525, 825735, 735020, 483540, 175697, 53027, 627340, 576518, 15124169, 25352548, 11575437, 2509094, 19020294, 23077106, 4936719, 25563350, 2839013, 5779105, 22658482, 17409665, 16552272, 9975431, 9022929, 18156308, 2934539, 7890210, 3156369, 18209839, 549169, 23578734, 6022858, 10794162, 26483009, 12969134, 19989752, 10739157, 10606008, 21322777, 25860207, 184935, 9570752, 18066933, 22158775, 19341697, 1347076, 15509926, 17387778, 1477990, 20984919, 20259587, 2795247, 8077711, 11547368, 8889507, 6073932120067606227, 564510907330397629023127265409749199315] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item213 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 7, 45, 18⟩, verify_sound 26 ⟨5, 7, 45, 18⟩ [23149, 17537, 12048, 6315, 12085, 302724, 568969, 48663, 173543, 604547, 362674, 666224, 12599717, 4469554, 3944807, 8618538, 12655191, 6719510, 20220678, 19433940, 15742219, 138291, 5823841, 9549849, 17093667, 14439889, 11976302, 9096835, 14885456, 2791730, 14729303, 10238092, 17473124, 26791297, 24461703, 26893614, 19274488, 11839894, 26361477, 14222659, 9062048, 9127415, 17056869, 22620335, 20732153, 2345684, 23135428, 21380288, 18612551, 14293092, 15996643, 10708248, 14404682, 22184054, 2599641, 16561622, 1839789, 548558974743884275837931178, 957315968786330240094615200288115633765] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item214 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 8, 46, 9⟩, verify_sound 26 ⟨5, 8, 46, 9⟩ [22873, 21827, 676, 23109, 4490, 56562, 334176, 251301, 71439, 799364, 112401, 495105, 580044, 5287214, 22627049, 25814278, 19437748, 12798425, 12046454, 17914894, 10953460, 19314912, 7020644, 3158283, 2370052, 22511873, 24469731, 11673143, 12900963, 11047666, 2802727, 6339170, 9864976, 17257861, 25552424, 26466818, 20296709, 5610999, 21692494, 3615832, 17404495, 10799205, 13979121, 13707748, 9954496, 22848744, 1135027, 17019641, 14168665, 6788371, 6726164, 1156884, 16141960, 10013940, 20634825, 1464473, 17158944, 19661355, 22193238, 15050788263703, 730788787797574910164123353183326817300] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item215 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 8, 45, 14⟩, verify_sound 26 ⟨5, 8, 45, 14⟩ [8832, 20882, 10664, 10840, 4288, 789678, 238956, 235088, 280683, 17546, 47525, 277625, 373817, 20108522, 1584337, 5328425, 25434166, 20042505, 8109490, 8521744, 3429840, 16147540, 19563279, 7120407, 17294982, 5519735, 9584334, 23504362, 24729984, 25599793, 25398732, 9445015, 24259598, 25700993, 12276263, 15020660, 5983380, 20459607, 11571635, 19968166, 17615158, 22068778, 7002380, 22437668, 3572534, 9011778, 24818753, 1381746, 2788650, 6588662, 7816772, 4673200, 1286691, 16858484, 7083822, 18538571, 3357856, 13830711, 719037262591767678712, 144269932608642262679029143171277434628] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item216 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 8, 44, 19⟩, verify_sound 26 ⟨5, 8, 44, 19⟩ [23667, 20256, 16398, 18807, 11729, 546187, 218223, 5155, 841766, 178936, 770373, 42807, 237989, 3286085, 24314633, 25274604, 17566049, 4937209, 18071316, 14321041, 16060497, 13943956, 22825504, 11197569, 10143439, 19030275, 9688144, 16097730, 20654357, 11538825, 26261000, 21812393, 5912683, 5787001, 12846169, 19411156, 2776486, 347926, 15110662, 21707151, 24675978, 3983689, 19989224, 19577452, 7486905, 18962629, 6586762, 25631846, 12269156, 23299557, 25495975, 13746418, 18623688, 23335378, 2858632, 21611692, 19189216, 23792164984424171054277420481, 74990327571625666976180101603089866226] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item217 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 9, 47, 0⟩, verify_sound 26 ⟨5, 9, 47, 0⟩ [15433, 25288, 2765, 11817, 22275, 397863, 467169, 726292, 778626, 442695, 713939, 444421, 142953, 243833, 17077832, 9688662, 6768389, 17874070, 23773219, 6397527, 17255212, 2728048, 26578312, 22034817, 26510605, 20021580, 21075695, 7869816, 24273524, 2359700, 23094919, 25367168, 16271697, 13981124, 22460783, 1815558, 12966406, 4480016, 22399621, 6357613, 1238539, 20757671, 24498233, 7406927, 9546350, 9094219, 9656727, 24666197, 240847, 16172662, 1199608, 21456216, 8731377, 18920559, 20680229, 4895008, 23552298, 14293577, 19272772, 18417990, 4543033, 739684496264659859305273433096641590624] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item218 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 9, 45, 10⟩, verify_sound 26 ⟨5, 9, 45, 10⟩ [21100, 23303, 12804, 3781, 18214, 443567, 13668, 640002, 448802, 268071, 309251, 310279, 558258, 205347, 23106320, 26268930, 2891879, 12105783, 4923747, 4396706, 6610082, 26902734, 8052046, 13848050, 22232620, 9054638, 1841904, 10694930, 2513505, 15361419, 3609332, 23564934, 17025805, 7752151, 23540448, 16081249, 26745419, 18900247, 20353589, 11774031, 21059952, 5689705, 8931626, 22758475, 4898825, 11119776, 25939215, 18497208, 9477296, 8538753, 3644853, 20230256, 10532593, 2631854, 3581747, 26953834, 20112007, 12915503, 20719232, 13232519075288, 240188728182875301394852161306341707532] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item219 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 9, 44, 15⟩, verify_sound 26 ⟨5, 9, 44, 15⟩ [13103, 7562, 17484, 4309, 2661, 148779, 415927, 571157, 143673, 774855, 450080, 427637, 754306, 233521, 11625585, 17376886, 9449572, 6807153, 16967331, 23636041, 16073443, 12289235, 4267506, 24267880, 14944774, 26780180, 18879522, 25663123, 7655829, 8009171, 1335474, 23780941, 13951737, 12946776, 12864526, 9786895, 17210540, 11123986, 9635843, 13731496, 7027756, 1417456, 16310784, 9494743, 332903, 4462026, 26416811, 23404568, 2904662, 11749496, 22501519, 21476523, 14935747, 17087051, 1708054, 15230552, 12013760, 4678989, 13488930886958612305479, 536349671083135126247511232625727804978] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item220 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 9, 43, 20⟩, verify_sound 26 ⟨5, 9, 43, 20⟩ [8641, 13432, 4521, 7914, 3206, 266565, 532489, 725743, 583049, 300594, 349427, 472809, 827092, 153009, 26936517, 14899564, 403569, 16077572, 19700111, 24696024, 10800401, 11279826, 23867171, 18948896, 21482572, 11691504, 22297664, 26855063, 25220258, 199365, 7377536, 19541624, 7454123, 25856366, 16297269, 1482993, 1224820, 2766448, 5721135, 19005537, 530742, 20666085, 15218261, 24131724, 11642336, 10968269, 11033689, 21245619, 12833080, 11750501, 22415152, 7636498, 5771335, 17905356, 24229953, 10771014, 9191538, 24005193461132830147079879370, 138761756729766712093589569732840859445] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item221 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 10, 45, 6⟩, verify_sound 26 ⟨5, 10, 45, 6⟩ [14584, 13827, 17416, 14536, 24101, 494372, 214512, 124070, 362152, 693319, 393873, 145123, 710800, 173741, 792650, 8494649, 1474873, 20326865, 5746951, 9833656, 25213515, 14803541, 9035058, 18533810, 24367509, 2734381, 8437322, 23138765, 25248879, 10788197, 25831552, 9160909, 23659657, 1682949, 26233367, 14762646, 12947073, 6699187, 13340933, 16402537, 5922240, 20219631, 21109448, 20660504, 22365912, 6645204, 537290, 26434579, 23308323, 12116117, 12361225, 15925485, 20071850, 17618035, 13994292, 4424907, 23453007, 12650008, 13180409, 18940633, 707406863, 585818640902792549400414633776352841369] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item222 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 10, 44, 11⟩, verify_sound 26 ⟨5, 10, 44, 11⟩ [13482, 20130, 24965, 8354, 22982, 112872, 276246, 836948, 710904, 702160, 231569, 691969, 21881, 230612, 353525, 7768649, 7945616, 11829336, 25442953, 15501952, 4538871, 21250134, 6924336, 13153396, 19142721, 12051841, 3327713, 10883671, 19289910, 4689302, 3747440, 272984, 4739113, 207639, 19083545, 14221431, 20432089, 26985029, 22154598, 24749620, 21595563, 22489399, 16519590, 5948775, 24482437, 20483296, 26256041, 20030680, 15806698, 5444033, 20398884, 25731822, 3473782, 21468173, 16800237, 23699937, 12959913, 15043308, 23640489, 6305837137086030, 586322892196365913032114623378357780883] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item223 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 10, 43, 16⟩, verify_sound 26 ⟨5, 10, 43, 16⟩ [12567, 19788, 14755, 4875, 5236, 89398, 10036, 432648, 283128, 833572, 6197, 231449, 144434, 17860, 514496, 24583270, 3645680, 21561666, 18136870, 1856035, 12716646, 11028584, 15310376, 22567723, 5720448, 17257548, 5584364, 21334602, 9231585, 25613802, 20744459, 25248357, 12639598, 3784248, 10246372, 17445433, 25635570, 18425153, 24923429, 120592, 26925093, 643223, 6887112, 15807846, 9685428, 11831510, 10135683, 26614797, 12111280, 9842160, 3914923, 9081029, 9035300, 21705383, 19373237, 6588046, 23216179, 23500330, 831563983877119998172483, 92412020743496760414924319687829599534] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item224 : {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  ⟨⟨5, 10, 42, 21⟩, verify_sound 26 ⟨5, 10, 42, 21⟩ [14599, 20961, 19491, 13846, 9735, 761603, 778927, 76842, 568806, 54743, 772563, 579982, 740903, 113444, 842210, 7707137, 3320018, 18648562, 6992377, 13705874, 19159111, 21155627, 1324325, 25781588, 3366528, 2778406, 10891027, 3539765, 24482562, 8918033, 12126000, 19051232, 14827928, 20208976, 1608996, 20629634, 26387213, 18634903, 3670154, 10718638, 18162153, 5944935, 4595731, 16521361, 20134196, 12792980, 3867947, 8009804, 5626545, 2142517, 9450834, 14687728, 16361216, 24806085, 21498029, 14190603, 11182294, 17402598623279693811234535715623, 190621496856416942770822901831494643367] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 26 (shape 26 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11, item12, item13, item14, item15, item16, item17, item18, item19, item20, item21, item22, item23, item24, item25, item26, item27, item28, item29, item30, item31, item32, item33, item34, item35, item36, item37, item38, item39, item40, item41, item42, item43, item44, item45, item46, item47, item48, item49, item50, item51, item52, item53, item54, item55, item56, item57, item58, item59, item60, item61, item62, item63, item64, item65, item66, item67, item68, item69, item70, item71, item72, item73, item74, item75, item76, item77, item78, item79, item80, item81, item82, item83, item84, item85, item86, item87, item88, item89, item90, item91, item92, item93, item94, item95, item96, item97, item98, item99, item100, item101, item102, item103, item104, item105, item106, item107, item108, item109, item110, item111, item112, item113, item114, item115, item116, item117, item118, item119, item120, item121, item122, item123, item124, item125, item126, item127, item128, item129, item130, item131, item132, item133, item134, item135, item136, item137, item138, item139, item140, item141, item142, item143, item144, item145, item146, item147, item148, item149, item150, item151, item152, item153, item154, item155, item156, item157, item158, item159, item160, item161, item162, item163, item164, item165, item166, item167, item168, item169, item170, item171, item172, item173, item174, item175, item176, item177, item178, item179, item180, item181, item182, item183, item184, item185, item186, item187, item188, item189, item190, item191, item192, item193, item194, item195, item196, item197, item198, item199, item200, item201, item202, item203, item204, item205, item206, item207, item208, item209, item210, item211, item212, item213, item214, item215, item216, item217, item218, item219, item220, item221, item222, item223, item224]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 26 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 26) : Realizes 26 (shape 26 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order26

open BHP SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1.H2]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩
  have ha : IsAncestorList n a := ⟨hb,ht,u,v,w,x,y,z⟩
  obtain ⟨key, mem, e⟩ := SmallishVerifier.smallish_key hn ha hh hs
  have allowed := hs.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e]
    exact SmallishVerifier.Order15.realize mem
  · rw [e]
    exact SmallishVerifier.Order16.realize mem
  · rw [e]
    exact SmallishVerifier.Order17.realize mem
  · rw [e]
    exact SmallishVerifier.Order18.realize mem
  · rw [e]
    exact SmallishVerifier.Order19.realize mem
  · rw [e]
    exact SmallishVerifier.Order20.realize mem
  · rw [e]
    exact SmallishVerifier.Order22.realize mem
  · rw [e]
    exact SmallishVerifier.Order24.realize mem
  · rw [e]
    exact SmallishVerifier.Order26.realize mem
