import OMAStatements.S_oeis_a387171
import Mathlib.Data.Finset.Sort

namespace A387171

open OMA.S_oeis_a387171

def left {n : ℕ} (p : Placement n) : ℕ := p.1.1.val
def bottom {n : ℕ} (p : Placement n) : ℕ := p.1.2.val
def right {n : ℕ} (p : Placement n) : ℕ := left p + p.2.1.val+1
def top {n : ℕ} (p : Placement n) : ℕ := bottom p + p.2.2.val+1

def ExactCover {n : ℕ} (p : Fin 4 → Placement n) : Prop :=
  ∀ c : Fin n × Fin n, ∃! i, covers (p i) c

theorem right_is_left_or_boundary {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    right (p i) = n ∨ ∃ j, left (p j) = right (p i) := by
  have bound : right (p i) ≤ n := by simpa [right, left, Nat.add_assoc] using (hf i).1
  by_cases eq : right (p i) = n
  · exact Or.inl eq
  have inside : right (p i) < n := lt_of_le_of_ne bound eq
  let c : Fin n × Fin n := (⟨right (p i), inside⟩, (p i).1.2)
  obtain ⟨j, cj, unique⟩ := hc c
  have lj : left (p j) ≤ right (p i) := cj.1
  apply Or.inr
  refine ⟨j, le_antisymm lj ?_⟩
  by_contra! earlier
  have previous : right (p i)-1 < n := by omega
  let d : Fin n × Fin n := (⟨right (p i)-1, previous⟩, (p i).1.2)
  have coversI : covers (p i) d := by
    unfold covers
    change left (p i) ≤ right (p i)-1 ∧ right (p i)-1 < left (p i)+(p i).2.1.val+1 ∧
      bottom (p i) ≤ bottom (p i) ∧ bottom (p i) < bottom (p i)+((p i).2.2.val+1)
    unfold right
    omega
  have coversJ : covers (p j) d := by
    obtain ⟨_, cr, cb, ct⟩ := cj
    change right (p i) < left (p j)+((p j).2.1.val+1) at cr
    refine ⟨?_, ?_, cb, ct⟩
    · change left (p j) ≤ right (p i)-1
      omega
    · change right (p i)-1 < left (p j)+((p j).2.1.val+1)
      omega
  obtain ⟨k, _, same⟩ := hc d
  have ident : j = i := (same j coversJ).trans (same i coversI).symm
  subst j
  have impossible : right (p i) < left (p i)+((p i).2.1.val+1) := cj.2.1
  unfold right at impossible
  omega

theorem exactCover_iff_card {n : ℕ} (p : Fin 4 → Placement n) :
    ExactCover p ↔ ∀ c : Fin n × Fin n,
      letI := Classical.propDecidable
      (Finset.univ.filter fun i => covers (p i) c).card = 1 := by
  classical
  constructor
  · intro hc c
    obtain ⟨i, hi, unique⟩ := hc c
    suffices (Finset.univ.filter fun j => covers (p j) c) = {i} by
      rw [this, Finset.card_singleton]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨unique j, fun eq => eq ▸ hi⟩
  · intro hc c
    obtain ⟨i, eq⟩ := Finset.card_eq_one.mp (hc c)
    have mem (j : Fin 4) : covers (p j) c ↔ j = i := by
      calc
        covers (p j) c ↔ j ∈ Finset.univ.filter (fun k => covers (p k) c) := by simp
        _ ↔ j = i := by rw [eq, Finset.mem_singleton]
    exact ⟨i, (mem i).mpr rfl, fun j hj => (mem j).mp hj⟩

def transpose {n : ℕ} (p : Placement n) : Placement n :=
  ((p.1.2, p.1.1), (p.2.2, p.2.1))

theorem top_is_bottom_or_boundary {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    top (p i) = n ∨ ∃ j, bottom (p j) = top (p i) := by
  apply right_is_left_or_boundary (p := fun k => transpose (p k))
  · intro k
    exact ⟨(hf k).2, (hf k).1⟩
  · intro c
    have same (j : Fin 4) : covers (transpose (p j)) c ↔ covers (p j) (c.2, c.1) := by
      simp only [covers, transpose]
      tauto
    obtain ⟨k, hk, unique⟩ := hc (c.2, c.1)
    exact ⟨k, (same k).mpr hk, fun j hj => unique j ((same j).mp hj)⟩

def xEdges {n : ℕ} (p : Fin 4 → Placement n) : Finset ℕ :=
  insert n (Finset.univ.image fun i => left (p i))

def yEdges {n : ℕ} (p : Fin 4 → Placement n) : Finset ℕ :=
  insert n (Finset.univ.image fun i => bottom (p i))

theorem xEdges_card {n : ℕ} (p : Fin 4 → Placement n) : (xEdges p).card ≤ 5 := by
  unfold xEdges
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin 4)))
    (f := fun i => left (p i))
  calc
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ 5 := by simpa using Nat.succ_le_succ h

theorem yEdges_card {n : ℕ} (p : Fin 4 → Placement n) : (yEdges p).card ≤ 5 :=
  xEdges_card (fun k => transpose (p k))

theorem right_mem_xEdges {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    right (p i) ∈ xEdges p := by
  simp only [xEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact right_is_left_or_boundary hf hc i

theorem top_mem_yEdges {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    top (p i) ∈ yEdges p := by
  simp only [yEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact top_is_bottom_or_boundary hf hc i

theorem left_mem_xEdges {n : ℕ} (p : Fin 4 → Placement n) (i : Fin 4) :
    left (p i) ∈ xEdges p :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem bottom_mem_yEdges {n : ℕ} (p : Fin 4 → Placement n) (i : Fin 4) :
    bottom (p i) ∈ yEdges p :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem xEdges_le {n : ℕ} {p : Fin 4 → Placement n} {x : ℕ} (hx : x ∈ xEdges p) :
    x ≤ n := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact le_rfl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (p i).1.1.isLt.le

theorem yEdges_le {n : ℕ} {p : Fin 4 → Placement n} {y : ℕ} (hy : y ∈ yEdges p) :
    y ≤ n :=
  xEdges_le (p := fun i => transpose (p i)) hy

theorem xEdges_zero {n : ℕ} {p : Fin 4 → Placement n} (hc : ExactCover p) :
    0 ∈ xEdges p := by
  have pos := (p 0).1.1.isLt
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨i, hi, _⟩ := hc (z, z)
  have zero : left (p i) = 0 := Nat.eq_zero_of_le_zero hi.1
  rw [← zero]
  exact left_mem_xEdges p i

theorem yEdges_zero {n : ℕ} {p : Fin 4 → Placement n} (hc : ExactCover p) :
    0 ∈ yEdges p := by
  have pos := (p 0).1.2.isLt
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨i, hi, _⟩ := hc (z, z)
  have zero : bottom (p i) = 0 := Nat.eq_zero_of_le_zero hi.2.2.1
  rw [← zero]
  exact bottom_mem_yEdges p i

def rank (s : Finset ℕ) : s ≃o Fin s.card :=
  (s.orderIsoOfFin rfl).symm

theorem covers_iff_rank {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) (c : Fin n × Fin n)
    (hx : c.1.val ∈ xEdges p) (hy : c.2.val ∈ yEdges p) :
    covers (p i) c ↔
      rank (xEdges p) ⟨left (p i), left_mem_xEdges p i⟩ ≤ rank (xEdges p) ⟨c.1.val, hx⟩ ∧
      rank (xEdges p) ⟨c.1.val, hx⟩ < rank (xEdges p) ⟨right (p i), right_mem_xEdges hf hc i⟩ ∧
      rank (yEdges p) ⟨bottom (p i), bottom_mem_yEdges p i⟩ ≤ rank (yEdges p) ⟨c.2.val, hy⟩ ∧
      rank (yEdges p) ⟨c.2.val, hy⟩ < rank (yEdges p) ⟨top (p i), top_mem_yEdges hf hc i⟩ := by
  simp only [OrderIso.le_iff_le, OrderIso.lt_iff_lt]
  rfl

theorem before_last_edge {s : Finset ℕ} {n : ℕ}
    (bound : ∀ x ∈ s, x ≤ n) (k : Fin s.card) (hk : k.val+1 < s.card) :
    ((rank s).symm k).val < n := by
  let next : Fin s.card := ⟨k.val+1, hk⟩
  have lt : k < next := by
    change k.val < k.val+1
    omega
  have step := (rank s).symm.strictMono lt
  exact lt_of_lt_of_le step (bound _ ((rank s).symm next).property)

def rankCovers {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4)
    (x : Fin (xEdges p).card) (y : Fin (yEdges p).card) : Prop :=
  rank (xEdges p) ⟨left (p i), left_mem_xEdges p i⟩ ≤ x ∧
  x < rank (xEdges p) ⟨right (p i), right_mem_xEdges hf hc i⟩ ∧
  rank (yEdges p) ⟨bottom (p i), bottom_mem_yEdges p i⟩ ≤ y ∧
  y < rank (yEdges p) ⟨top (p i), top_mem_yEdges hf hc i⟩

theorem rank_exactCover {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p)
    (x : Fin (xEdges p).card) (y : Fin (yEdges p).card)
    (hx : x.val+1 < (xEdges p).card) (hy : y.val+1 < (yEdges p).card) :
    ∃! i, rankCovers hf hc i x y := by
  let a := (rank (xEdges p)).symm x
  let b := (rank (yEdges p)).symm y
  let cell : Fin n × Fin n :=
    (⟨a.val, before_last_edge (fun _ => xEdges_le) x hx⟩,
      ⟨b.val, before_last_edge (fun _ => yEdges_le) y hy⟩)
  have equivalent (i : Fin 4) : covers (p i) cell ↔ rankCovers hf hc i x y := by
    have h := covers_iff_rank hf hc i cell a.property b.property
    simpa [cell, a, b, rankCovers] using h
  obtain ⟨i, good, unique⟩ := hc cell
  exact ⟨i, (equivalent i).mp good, fun j hj => unique j ((equivalent j).mpr hj)⟩

#print axioms exactCover_iff_card
#print axioms right_mem_xEdges
#print axioms top_mem_yEdges
#print axioms xEdges_card
#print axioms rank_exactCover

end A387171
