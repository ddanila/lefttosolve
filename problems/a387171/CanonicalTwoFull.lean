import CanonicalSplit

namespace A387171

def twoFullShapes (n b c p : ℕ) : Finset (ℕ × ℕ) :=
  fourShapes (normalized (n-b-c) p) (normalized (n-b-c) (n-p))
    (normalized b n) (normalized c n)

structure TwoFullParameters (n : ℕ) where
  smallWidth : ℕ
  largeWidth : ℕ
  height : ℕ
  width_pos : 0 < smallWidth
  ordered : smallWidth < largeWidth
  width_sum : smallWidth + largeWidth < n
  height_pos : 0 < height
  height_less : height < n-height

def TwoFullParameters.shapes {n : ℕ} (p : TwoFullParameters n) : Finset (ℕ × ℕ) :=
  twoFullShapes n p.smallWidth p.largeWidth p.height

theorem TwoFullParameters.card {n : ℕ} (p : TwoFullParameters n) : p.shapes.card = 4 := by
  rcases p with ⟨b, c, p, bp, bc, widths, pp, ps⟩
  change (twoFullShapes n b c p).card = 4
  simp only [twoFullShapes, fourShapes_card, ne_eq, normalized_eq_iff]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem TwoFullParameters.shapes_injective (n : ℕ) :
    Function.Injective (TwoFullParameters.shapes (n := n)) := by
  intro x y eq
  rcases x with ⟨b, c, p, bp, bc, widths, pp, ps⟩
  rcases y with ⟨d, e, q, dp, de, widths', qp, qs⟩
  change twoFullShapes n b c p = twoFullShapes n d e q at eq
  have matchesFull (u : ℕ) (hu : u < n) (mem : normalized u n ∈ twoFullShapes n b c p) :
      u = d ∨ u = e := by
    rw [eq] at mem
    simp only [twoFullShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false, normalized_eq_iff] at mem
    rcases mem with h | h | h | h <;> omega
  have bb := matchesFull b (by omega) (by simp [twoFullShapes, fourShapes])
  have cc := matchesFull c (by omega) (by simp [twoFullShapes, fourShapes])
  have bs : b = d := by omega
  have cs : c = e := by omega
  subst d
  subst e
  have height : normalized (n-b-c) p ∈ twoFullShapes n b c q := by
    rw [← eq]
    simp [twoFullShapes, fourShapes]
  simp only [twoFullShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at height
  have same : p = q := by rcases height with h | h | h | h <;> omega
  subst q
  rfl

set_option maxHeartbeats 1000000 in
theorem twoFull_canonical {n a b p : ℕ}
    (apos : 0 < a) (ab : a < b) (bn : b < n) (pp : 0 < p) (pn : p < n)
    (distinct : (fourShapes (normalized a p) (normalized a (n-p))
      (normalized (b-a) n) (normalized (n-b) n)).card = 4) :
    ∃ t : TwoFullParameters n, t.shapes =
      fourShapes (normalized a p) (normalized a (n-p))
        (normalized (b-a) n) (normalized (n-b) n) := by
  have all := (fourShapes_card _ _ _ _).mp distinct
  have ph : p ≠ n-p := fun eq => all.1 (congrArg (normalized a) eq)
  have widths : b-a ≠ n-b := fun eq => all.2.2.2.2.2 (congrArg (fun x => normalized x n) eq)
  let u := min (b-a) (n-b)
  let v := max (b-a) (n-b)
  let q := min p (n-p)
  have uv : u < v := min_lt_max.mpr widths
  have qsmall : q < n-q := by
    rcases le_total p (n-p) with le | le
    · simp [q, min_eq_left le]; omega
    · simp [q, min_eq_right le]; omega
  have total : u+v = n-a := by
    dsimp [u, v]
    rw [min_add_max]
    omega
  let t : TwoFullParameters n :=
    ⟨u, v, q, by simp [u]; omega, uv, by omega, by simp [q]; omega, qsmall⟩
  refine ⟨t, ?_⟩
  have widthBack : n-u-v = a := by omega
  change twoFullShapes n u v q = _
  rw [twoFullShapes, widthBack]
  rcases le_total (b-a) (n-b) with left | right <;>
    rcases le_total p (n-p) with small | large
  all_goals
    have pp' : n-(n-p) = p := by omega
    ext shape
    simp [u, v, q, fourShapes, *] <;> tauto

def fullWidthPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioo 0 n) ×ˢ (Finset.Ioo 0 n)).filter fun (b, c) => b < c ∧ b+c < n

theorem mem_fullWidthPairs (n b c : ℕ) :
    (b, c) ∈ fullWidthPairs n ↔ 0 < b ∧ b < c ∧ b+c < n := by
  simp only [fullWidthPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
  omega

def twoFullIndices (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (fullWidthPairs n) ×ˢ (splitHeights n)

def twoFullFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (twoFullIndices n).image fun ((b, c), p) => twoFullShapes n b c p

def twoFullParam {n b c p : ℕ} (mem : ((b, c), p) ∈ twoFullIndices n) :
    TwoFullParameters n := by
  have product := Finset.mem_product.mp mem
  have widths := (mem_fullWidthPairs n b c).mp product.1
  have heights := (mem_splitHeights n p).mp product.2
  exact ⟨b, c, p, widths.1, widths.2.1, widths.2.2, heights.1, heights.2⟩

theorem mem_twoFullFamily {n : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ twoFullFamily n ↔ ∃ p : TwoFullParameters n, p.shapes = s := by
  rw [twoFullFamily, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨b, c⟩, p⟩, mem, rfl⟩
    exact ⟨twoFullParam mem, rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨((p.smallWidth, p.largeWidth), p.height), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (mem_fullWidthPairs _ _ _).mpr ⟨p.width_pos, p.ordered, p.width_sum⟩
    · exact (mem_splitHeights _ _).mpr ⟨p.height_pos, p.height_less⟩

theorem card_twoFullFamily (n : ℕ) :
    (twoFullFamily n).card = (fullWidthPairs n).card * ((n-1)/2) := by
  have inj : Set.InjOn (fun (t : (ℕ × ℕ) × ℕ) => twoFullShapes n t.1.1 t.1.2 t.2)
      (twoFullIndices n : Set ((ℕ × ℕ) × ℕ)) := by
    rintro ⟨⟨b,c⟩,p⟩ mem ⟨⟨d,e⟩,q⟩ mem' equal
    have same := TwoFullParameters.shapes_injective n
      (show (twoFullParam mem).shapes = (twoFullParam mem').shapes from equal)
    exact Prod.ext (Prod.ext (congrArg TwoFullParameters.smallWidth same)
      (congrArg TwoFullParameters.largeWidth same)) (congrArg TwoFullParameters.height same)
  unfold twoFullFamily
  rw [Finset.card_image_iff.mpr inj, twoFullIndices, Finset.card_product, card_splitHeights]

theorem twoFullFamily_subset (n : ℕ) : twoFullFamily n ⊆ tilingShapeSets n := by
  intro s mem
  obtain ⟨p, rfl⟩ := mem_twoFullFamily.mp mem
  rw [mem_tilingShapeSets_raw]
  let a := n-p.smallWidth-p.largeWidth
  let b := a+p.smallWidth
  have bounds := p.width_sum
  have pos := p.width_pos
  have order := p.ordered
  have split := p.height_less
  refine ⟨p.card, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  refine ⟨a, b, p.height, by dsimp [a]; omega, by dsimp [b]; omega,
    by dsimp [b, a]; omega, p.height_pos, by omega, ?_⟩
  change twoFullShapes n p.smallWidth p.largeWidth p.height =
    fourShapes (normalized a p.height) (normalized a (n-p.height))
      (normalized (b-a) n) (normalized (n-b) n)
  have hb : b-a = p.smallWidth := by dsimp [b]; omega
  have hn : n-b = p.largeWidth := by dsimp [b, a]; omega
  rw [hb, hn]
  rfl

theorem card_fullWidthPairs_step (n : ℕ) :
    (fullWidthPairs (n+2)).card = (fullWidthPairs n).card + (n-1) := by
  let first : ℕ → ℕ × ℕ := fun c => (1, c)
  let shift : ℕ × ℕ → ℕ × ℕ := fun (b,c) => (b+1, c+1)
  have firstInj : Function.Injective first := fun _ _ eq => congrArg Prod.snd eq
  have shiftInj : Function.Injective shift := by
    intro x y eq
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    have f := congrArg Prod.fst eq
    have s := congrArg Prod.snd eq
    change a+1 = c+1 at f
    change b+1 = d+1 at s
    exact Prod.ext (by omega) (by omega)
  have low : ((fullWidthPairs (n+2)).filter fun x => x.1 = 1) =
      (Finset.Icc 2 n).image first := by
    ext x
    obtain ⟨b, c⟩ := x
    simp only [Finset.mem_filter, mem_fullWidthPairs, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, bc, sum⟩, eq⟩
      change b = 1 at eq
      subst b
      exact ⟨c, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨d, hd, eq⟩
      change (1,d) = (b,c) at eq
      cases eq
      exact ⟨⟨by omega, by omega, by omega⟩, rfl⟩
  have high : ((fullWidthPairs (n+2)).filter fun x => x.1 ≠ 1) =
      (fullWidthPairs n).image shift := by
    ext x
    obtain ⟨b,c⟩ := x
    simp only [Finset.mem_filter, mem_fullWidthPairs, Finset.mem_image]
    constructor
    · rintro ⟨⟨bp, bc, sum⟩, ne⟩
      change b ≠ 1 at ne
      refine ⟨(b-1, c-1), (mem_fullWidthPairs _ _ _).mpr ⟨by omega, by omega, by omega⟩, ?_⟩
      exact Prod.ext (by change b-1+1=b; omega) (by change c-1+1=c; omega)
    · rintro ⟨⟨d,e⟩, hde, eq⟩
      obtain ⟨dp, order, sum⟩ := (mem_fullWidthPairs _ _ _).mp hde
      change (d+1,e+1) = (b,c) at eq
      cases eq
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  rw [← Finset.card_filter_add_card_filter_not (s := fullWidthPairs (n+2)) (fun x => x.1 = 1),
    low, high, Finset.card_image_of_injective _ firstInj, Finset.card_image_of_injective _ shiftInj,
    Nat.card_Icc]
  omega

theorem card_fullWidthPairs_parity (t : ℕ) :
    (fullWidthPairs (2*t+1)).card = t*(t-1) ∧ (fullWidthPairs (2*t+2)).card = t^2 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have oddStep := card_fullWidthPairs_step (2*t+1)
    have evenStep := card_fullWidthPairs_step (2*t+2)
    rw [ih.1] at oddStep
    rw [ih.2] at evenStep
    constructor
    · have source : 2*(t+1)+1 = 2*t+1+2 := by omega
      rw [source, oddStep, Nat.add_sub_cancel]
      cases t <;> simp [Nat.add_sub_cancel] <;> ring
    · have source : 2*(t+1)+2 = 2*t+2+2 := by omega
      rw [source, evenStep]
      have h : 2*t+2-1 = 2*t+1 := by omega
      rw [h]
      ring

def fullSideCount (n : ℕ) (s : Finset (ℕ × ℕ)) : ℕ :=
  (s.filter fun r => r.2 = n).card

theorem TwoFullParameters.fullSideCount {n : ℕ} (p : TwoFullParameters n) :
    A387171.fullSideCount n p.shapes = 2 := by
  rcases p with ⟨b, c, p, bp, bc, widths, pp, ps⟩
  change ((twoFullShapes n b c p).filter (fun r => r.2 = n)).card = 2
  have u : n-b-c < n := by omega
  have small : p < n := by omega
  have large : n-p < n := by omega
  have bN : b ≤ n := by omega
  have cN : c ≤ n := by omega
  have f : (twoFullShapes n b c p).filter (fun r => r.2 = n) =
      {normalized b n, normalized c n} := by
    ext r
    simp only [twoFullShapes, fourShapes, Finset.mem_filter, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    have low : (normalized (n-b-c) p).2 ≠ n := by
      unfold normalized
      exact (max_lt u small).ne
    have high : (normalized (n-b-c) (n-p)).2 ≠ n := by
      unfold normalized
      exact (max_lt u large).ne
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, eq⟩
      · exact (low eq).elim
      · exact (high eq).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), max_eq_right bN⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), max_eq_right cN⟩
  rw [f]
  have unequal : normalized b n ≠ normalized c n := by
    rw [ne_eq, normalized_eq_iff]
    omega
  simp [unequal]

theorem card_twoFullFamily_parity (t : ℕ) :
    (twoFullFamily (2*t+1)).card = t^2*(t-1) ∧
      (twoFullFamily (2*t+2)).card = t^3 := by
  have i : (2*t+1-1)/2 = t := by omega
  have j : (2*t+2-1)/2 = t := by omega
  constructor
  · rw [card_twoFullFamily, (card_fullWidthPairs_parity t).1, i]
    ring
  · rw [card_twoFullFamily, (card_fullWidthPairs_parity t).2, j]
    ring

#print axioms TwoFullParameters.shapes_injective
#print axioms twoFull_canonical
#print axioms card_twoFullFamily
#print axioms card_twoFullFamily_parity

end A387171
