import OMAStatements.S_oeis_a389392
import Mathlib.Tactic

open OMA.S_oeis_a389392

namespace A389392

private theorem cover_zero {h k l : ℕ} (hk : 0 < k) (hl : 0 < l) (p : Point) :
    covers (k + l, k) 0 (h, 0) p ↔
      3 * (h : ℤ) ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 * (k : ℤ) ∧
        p.1 + p.2 ≤ 3 * ((h : ℤ) + k + l) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, leftOf]
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem cover_four_shift {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (a : ℤ) (p : Point) :
    covers (b + c, b) 4 (a, (b : ℤ) + c) p ↔
      3 * a ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 3 * (a + b) ∧
        p.1 + p.2 ≤ 3 * (a + b + c) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, rotate, leftOf, Function.iterate_succ_apply']
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem cover_four {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (p : Point) :
    covers (h + k, h) 4 (0, (h : ℤ) + k) p ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 3 * (h : ℤ) ∧ p.1 + p.2 ≤ 3 * ((h : ℤ) + k) := by
  simpa using cover_four_shift hh hk 0 p

private theorem cover_two {h k l : ℕ} (hh : 0 < h) (hl : 0 < l) (p : Point) :
    covers (l + h, l) 2 ((l : ℤ) + h, k) p ↔
      0 ≤ p.1 ∧ 3 * (k : ℤ) ≤ p.2 ∧
        3 * ((h : ℤ) + k) ≤ p.1 + p.2 ∧
        p.1 + p.2 ≤ 3 * ((h : ℤ) + k + l) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, rotate, leftOf, Function.iterate_succ_apply']
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- All vertices of the three placements lie inside the board. -/
theorem three_tiles_inBoard (h k l : ℕ) (i : Fin 4) :
    inBoard (h + k + l) (place 4 (0, (h : ℤ) + k) (corners (h + k, h) i)) ∧
    inBoard (h + k + l) (place 0 (h, 0) (corners (k + l, k) i)) ∧
    inBoard (h + k + l) (place 2 ((l : ℤ) + h, k) (corners (l + h, l) i)) := by
  fin_cases i <;>
    norm_num [inBoard, place, corners, rotate, Function.iterate_succ_apply'] <;> omega

/-- The three placements cover every board face exactly once. -/
theorem three_tiles {h k l : ℕ} (hh : 0 < h) (hk : 0 < k) (hl : 0 < l)
    (p : Point) (hp : BoardFace (h + k + l) p) :
    let A := covers (h + k, h) 4 (0, (h : ℤ) + k) p
    let B := covers (k + l, k) 0 (h, 0) p
    let C := covers (l + h, l) 2 ((l : ℤ) + h, k) p
    (A ∧ ¬ B ∧ ¬ C) ∨ (B ∧ ¬ A ∧ ¬ C) ∨ (C ∧ ¬ A ∧ ¬ B) := by
  dsimp only
  rw [cover_four hh hk, cover_zero hk hl, cover_two hh hl]
  obtain ⟨x, y, d, rfl, hx, hy, hsum⟩ := hp
  fin_cases d <;> norm_num at hx hy hsum ⊢ <;> omega

/-- After a split, all four placements still lie inside the board. -/
theorem split_tiles_inBoard (a b c d : ℕ) (i : Fin 4) :
    inBoard (a + b + c + d)
      (place 4 (0, (a : ℤ) + b + c) (corners (a + b + c, a) i)) ∧
    inBoard (a + b + c + d)
      (place 4 (a, (b : ℤ) + c) (corners (b + c, b) i)) ∧
    inBoard (a + b + c + d)
      (place 0 ((a : ℤ) + b, 0) (corners (c + d, c) i)) ∧
    inBoard (a + b + c + d)
      (place 2 ((d : ℤ) + (a + b), c) (corners (d + (a + b), d) i)) := by
  fin_cases i <;>
    norm_num [inBoard, place, corners, rotate, Function.iterate_succ_apply'] <;> omega

/-- Splitting the first tile divides its face set into two parts
while preserving the coverage of the other two placements. -/
theorem split_tiles {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (p : Point) (hp : BoardFace (a + b + c + d) p) :
    let A := covers (a + b + c, a) 4 (0, (a : ℤ) + b + c) p
    let B := covers (b + c, b) 4 (a, (b : ℤ) + c) p
    let C := covers (c + d, c) 0 ((a : ℤ) + b, 0) p
    let D := covers (d + (a + b), d) 2 ((d : ℤ) + (a + b), c) p
    (A ∧ ¬ B ∧ ¬ C ∧ ¬ D) ∨ (B ∧ ¬ A ∧ ¬ C ∧ ¬ D) ∨
      (C ∧ ¬ A ∧ ¬ B ∧ ¬ D) ∨ (D ∧ ¬ A ∧ ¬ B ∧ ¬ C) := by
  dsimp only
  have hab : 0 < a + b := by omega
  have hbc : 0 < b + c := by omega
  rw [show a + b + c = a + (b + c) by omega,
    show (a : ℤ) + b + c = (a : ℤ) + ((b + c : ℕ) : ℤ) by push_cast; ring,
    show (a : ℤ) + b = ((a + b : ℕ) : ℤ) by push_cast; rfl,
    cover_four ha hbc, cover_four_shift hb hc, cover_zero hc hd, cover_two hab hd]
  obtain ⟨x, y, e, rfl, hx, hy, hsum⟩ := hp
  fin_cases e <;> norm_num at hx hy hsum ⊢ <;> omega

private theorem tiles_of_indexed {n count : ℕ} (shape : Fin count → Shape)
    (turn : Fin count → Fin 6) (shift : Fin count → Point)
    (hinj : Function.Injective shape)
    (hboard : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p) :
    tiles n (Finset.univ.image shape) := by
  classical
  let index (s : Finset.univ.image shape) := Classical.choose (Finset.mem_image.mp s.property)
  have hindex (s : Finset.univ.image shape) : shape (index s) = s.val :=
    (Classical.choose_spec (Finset.mem_image.mp s.property)).2
  refine ⟨fun s => turn (index s), fun s => shift (index s), ?_, ?_⟩
  · intro s i
    rw [← hindex s]
    exact hboard (index s) i
  · intro p hp
    obtain ⟨j, hj, hunique⟩ := hcover p hp
    let s : Finset.univ.image shape := ⟨shape j, Finset.mem_image.mpr ⟨j, by simp, rfl⟩⟩
    have hs : index s = j := hinj (hindex s)
    refine ⟨s, ?_, ?_⟩
    · simpa only [hs] using hj
    · intro t ht
      have h' : covers (shape (index t)) (turn (index t)) (shift (index t)) p := by
        simpa only [hindex t] using ht
      apply Subtype.ext
      exact (hindex t).symm.trans (congrArg shape (hunique _ h'))

/-- The split family gives a tiling in the exact shape-set definition. -/
theorem split_family_tiles {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcard : ({(a + b + c, a), (b + c, b), (c + d, c), (d + (a + b), d)} :
      Finset Shape).card = 4) :
    tiles (a + b + c + d) {(a + b + c, a), (b + c, b), (c + d, c), (d + (a + b), d)} := by
  let shape : Fin 4 → Shape := ![(a + b + c, a), (b + c, b), (c + d, c), (d + (a + b), d)]
  let turn : Fin 4 → Fin 6 := ![4, 4, 0, 2]
  let shift : Fin 4 → Point := ![(0, (a : ℤ) + b + c), (a, (b : ℤ) + c),
    ((a : ℤ) + b, 0), ((d : ℤ) + (a + b), c)]
  have himage : Finset.univ.image shape =
      {(a + b + c, a), (b + c, b), (c + d, c), (d + (a + b), d)} := by
    ext s
    simp [shape, Fin.exists_fin_succ, eq_comm]
  have hinj : Function.Injective shape := by
    have h : (Finset.univ.image shape).card = (Finset.univ : Finset (Fin 4)).card := by
      simpa only [himage, Finset.card_univ, Fintype.card_fin] using hcard
    intro i j hij
    exact (Finset.card_image_iff.mp h) (by simp) (by simp) hij
  rw [← himage]
  apply tiles_of_indexed shape turn shift hinj
  · intro j i
    have h := split_tiles_inBoard a b c d i
    fin_cases j <;> norm_num [shape, turn, shift] <;> tauto
  · intro p hp
    have h := split_tiles ha hb hc hd p hp
    dsimp only at h
    simp [shape, turn, shift, ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ]
    tauto

private theorem covers_translate_up (shape : Shape) (turn : Fin 6)
    (x y t : ℤ) (p : Point) :
    covers shape turn (x, y + t) p ↔ covers shape turn (x, y) (p.1, p.2 - 3 * t) := by
  unfold covers
  apply forall_congr'
  intro i
  simp only [place, leftOf]
  ring_nf

/-- Adding a bottom trapezoid and translating the three inner tiles
covers the larger board exactly once. -/
theorem full_side_tiles {h k l t : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (p : Point) (hp : BoardFace (t + (h + k + l)) p) :
    let A := covers (h + k, h) 4 (0, (h : ℤ) + k + t) p
    let B := covers (k + l, k) 0 (h, t) p
    let C := covers (l + h, l) 2 ((l : ℤ) + h, (k : ℤ) + t) p
    let D := covers (t + (h + k + l), t) 0 (0, 0) p
    (A ∧ ¬ B ∧ ¬ C ∧ ¬ D) ∨ (B ∧ ¬ A ∧ ¬ C ∧ ¬ D) ∨
      (C ∧ ¬ A ∧ ¬ B ∧ ¬ D) ∨ (D ∧ ¬ A ∧ ¬ B ∧ ¬ C) := by
  dsimp only
  have hm : 0 < h + k + l := by omega
  have hbase := cover_zero (h := 0) ht hm p
  simp only [Nat.cast_zero] at hbase
  have hbottom := covers_translate_up (k + l, k) 0 h 0 t p
  simp only [zero_add] at hbottom
  rw [covers_translate_up (h + k, h) 4 0 ((h : ℤ) + k) t p, hbottom,
    covers_translate_up (l + h, l) 2 ((l : ℤ) + h) k t p,
    cover_four hh hk, cover_zero hk hl, cover_two hh hl, hbase]
  obtain ⟨x, y, e, rfl, hx, hy, hsum⟩ := hp
  fin_cases e <;> norm_num at hx hy hsum ⊢ <;> omega

private theorem full_side_inBoard (h k l t : ℕ) (i : Fin 4) :
    inBoard (t + (h + k + l))
      (place 4 (0, (h : ℤ) + k + t) (corners (h + k, h) i)) ∧
    inBoard (t + (h + k + l))
      (place 0 (h, t) (corners (k + l, k) i)) ∧
    inBoard (t + (h + k + l))
      (place 2 ((l : ℤ) + h, (k : ℤ) + t) (corners (l + h, l) i)) ∧
    inBoard (t + (h + k + l))
      (place 0 (0, 0) (corners (t + (h + k + l), t) i)) := by
  fin_cases i <;>
    norm_num [inBoard, place, corners, rotate, Function.iterate_succ_apply'] <;> omega

/-- The full-side family gives a tiling in the exact shape-set definition. -/
theorem full_side_family_tiles {h k l t : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hcard : ({(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)} :
      Finset Shape).card = 4) :
    tiles (t + (h + k + l)) {(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)} := by
  let shape : Fin 4 → Shape := ![(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)]
  let turn : Fin 4 → Fin 6 := ![4, 0, 2, 0]
  let shift : Fin 4 → Point := ![(0, (h : ℤ) + k + t), (h, t),
    ((l : ℤ) + h, (k : ℤ) + t), (0, 0)]
  have himage : Finset.univ.image shape =
      {(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)} := by
    ext s
    simp [shape, Fin.exists_fin_succ, eq_comm]
  have hinj : Function.Injective shape := by
    have h : (Finset.univ.image shape).card = (Finset.univ : Finset (Fin 4)).card := by
      simpa only [himage, Finset.card_univ, Fintype.card_fin] using hcard
    intro i j hij
    exact (Finset.card_image_iff.mp h) (by simp) (by simp) hij
  rw [← himage]
  apply tiles_of_indexed shape turn shift hinj
  · intro j i
    have h := full_side_inBoard h k l t i
    fin_cases j <;> norm_num [shape, turn, shift] <;> tauto
  · intro p hp
    have h := full_side_tiles hh hk hl ht p hp
    dsimp only at h
    simp [shape, turn, shift, ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ]
    tauto

end A389392
