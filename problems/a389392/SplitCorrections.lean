import SplitCount
import FullCount

namespace A389392

/-- Positive pairs of a fixed weighted sum. -/
def weightedPairs (u v n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun (a, b) =>
    0 < a ∧ 0 < b ∧ u * a + v * b = n

theorem mem_weightedPairs {u v n a b : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (a, b) ∈ weightedPairs u v n ↔ 0 < a ∧ 0 < b ∧ u * a + v * b = n := by
  simp only [weightedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    have ha := Nat.le_mul_of_pos_left a hu
    have hb := Nat.le_mul_of_pos_left b hv
    exact ⟨⟨by omega, by omega⟩, h⟩

private theorem count_weighted_image (n u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (f : ℕ × ℕ → FourLengths) (hf : Function.Injective f) (P : FourLengths → Prop)
    [DecidablePred P]
    (h : ∀ p, p ∈ (positiveLengths n).filter P ↔
      ∃ a b, 0 < a ∧ 0 < b ∧ u * a + v * b = n ∧ f (a, b) = p) :
    ((positiveLengths n).filter P).card = (weightedPairs u v n).card := by
  have he : (positiveLengths n).filter P = (weightedPairs u v n).image f := by
    ext p
    rw [h, Finset.mem_image]
    constructor
    · rintro ⟨a, b, ha, hb, hn, rfl⟩
      exact ⟨(a, b), (mem_weightedPairs hu hv).mpr ⟨ha, hb, hn⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      obtain ⟨ha, hb, hn⟩ := (mem_weightedPairs hu hv).mp hp
      exact ⟨a, b, ha, hb, hn, rfl⟩
  rw [he, Finset.card_image_of_injective _ hf]

private theorem injective_first_two (f : ℕ × ℕ → FourLengths)
    (h : ∀ p, ((f p).1, (f p).2.1) = p) : Function.Injective f := by
  intro p q he
  simpa only [h] using congrArg (fun x : FourLengths => (x.1, x.2.1)) he

theorem count_first_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => a = c ∧ d = a + b).card =
      (weightedPairs 3 2 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, a, a + b)
  apply count_weighted_image n 3 2 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hac, hdab⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hac, hdab.symm⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hc, hd.symm⟩

theorem count_second_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (a, _, c, d) => a = d ∧ a = c).card =
      (weightedPairs 3 1 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, a, a)
  apply count_weighted_image n 3 1 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, had, hac⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hac, had⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hd, hc⟩

theorem count_third_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (_, b, c, d) => b = c ∧ b = d).card =
      (weightedPairs 1 3 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, b, b)
  apply count_weighted_image n 1 3 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hbc, hbd⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hbc, hbd⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hc, hd⟩

theorem count_fourth_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => b = d ∧ c = a + b).card =
      (weightedPairs 2 3 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, a + b, b)
  apply count_weighted_image n 2 3 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hbd, hcab⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hcab.symm, hbd⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hd, hc.symm⟩

theorem count_fifth_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => c = d ∧ c = a + b).card =
      (weightedPairs 3 3 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, a + b, a + b)
  apply count_weighted_image n 3 3 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hcd, hcab⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hcab.symm, hcab.symm.trans hcd⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hc.symm.trans hd, hc.symm⟩

theorem count_alternating_duplicates (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => a = c ∧ b = d ∧ b < a).card =
      (weightedPairs 4 2 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (b, t) => (b + t, b, b + t, b)
  have hf : Function.Injective f := by
    rintro ⟨b, t⟩ ⟨c, u⟩ h
    simp only [f, Prod.mk.injEq] at h ⊢
    omega
  apply count_weighted_image n 4 2 (by decide) (by decide) f hf
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hac, hbd, hba⟩
    exact ⟨b, a - b, hb, by omega, by omega, by omega, rfl, by omega, hbd⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨by omega, hx, by omega, by omega, by omega⟩, hc, hd, by omega⟩

def equalSplitLengths (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun a => 0 < a ∧ 4 * a = n

private theorem count_repeat_intersection (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => a = b ∧ b = c ∧ c = d).card =
      (equalSplitLengths n).card := by
  let f (a : ℕ) : FourLengths := (a, a, a, a)
  have he : ((positiveLengths n).filter fun (a, b, c, d) => a = b ∧ b = c ∧ c = d) =
      (equalSplitLengths n).image f := by
    ext ⟨a, b, c, d⟩
    simp only [Finset.mem_filter, mem_positiveLengths, Finset.mem_image, equalSplitLengths,
      Finset.mem_range, f, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hab, hbc, hcd⟩
      exact ⟨a, ⟨by omega, ha, by omega⟩, rfl, hab, hab.trans hbc, hab.trans (hbc.trans hcd)⟩
    · rintro ⟨x, ⟨_, hx, hn⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨hx, hx, hx, hx, by omega⟩, rfl, rfl, rfl⟩
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

set_option maxHeartbeats 1200000 in
/-- Inclusion-exclusion for the five ways split shapes can repeat, followed
by removal of the second description of each alternating shape set. -/
theorem split_lengths_count (n : ℕ) :
    (positiveLengths n).card + (equalSplitLengths n).card =
      (splitShapeSets n).card + (weightedPairs 3 2 n).card + (weightedPairs 3 1 n).card +
      (weightedPairs 1 3 n).card + (weightedPairs 2 3 n).card + (weightedPairs 3 3 n).card +
      (weightedPairs 4 2 n).card := by
  classical
  let A := (positiveLengths n).filter fun (a, b, c, d) => a = c ∧ d = a + b
  let B := (positiveLengths n).filter fun (a, _, c, d) => a = d ∧ a = c
  let C := (positiveLengths n).filter fun (_, b, c, d) => b = c ∧ b = d
  let D := (positiveLengths n).filter fun (a, b, c, d) => b = d ∧ c = a + b
  let E := (positiveLengths n).filter fun (a, b, c, d) => c = d ∧ c = a + b
  let F := (positiveLengths n).filter fun (a, b, c, d) => a = c ∧ b = d ∧ b < a
  have hpart : positiveLengths n = (((((B ∪ C) ∪ A) ∪ D) ∪ E) ∪ F) ∪ splitLengths n := by
    ext ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, E, F, Finset.mem_filter, mem_positiveLengths,
      mem_splitLengths, degenerate, CanonicalSplit]
    omega
  have hdA : Disjoint (B ∪ C) A := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, Finset.mem_filter, mem_positiveLengths]
    omega
  have hdD : Disjoint ((B ∪ C) ∪ A) D := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, Finset.mem_filter, mem_positiveLengths]
    omega
  have hdE : Disjoint (((B ∪ C) ∪ A) ∪ D) E := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, E, Finset.mem_filter, mem_positiveLengths]
    omega
  have hdF : Disjoint ((((B ∪ C) ∪ A) ∪ D) ∪ E) F := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, E, F, Finset.mem_filter, mem_positiveLengths]
    omega
  have hdS : Disjoint (((((B ∪ C) ∪ A) ∪ D) ∪ E) ∪ F) (splitLengths n) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, E, F, Finset.mem_filter, mem_positiveLengths,
      mem_splitLengths, degenerate, CanonicalSplit]
    omega
  have hi : B ∩ C = (positiveLengths n).filter fun (a, b, c, d) => a = b ∧ b = c ∧ c = d := by
    ext ⟨a, b, c, d⟩
    simp only [Finset.mem_inter, B, C, Finset.mem_filter, mem_positiveLengths]
    omega
  have hbc := Finset.card_union_add_card_inter B C
  rw [hi, count_repeat_intersection] at hbc
  have hp := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdS, Finset.card_union_of_disjoint hdF,
    Finset.card_union_of_disjoint hdE, Finset.card_union_of_disjoint hdD,
    Finset.card_union_of_disjoint hdA] at hp
  have hA : A.card = _ := count_first_repeat n
  have hB : B.card = _ := count_second_repeat n
  have hC : C.card = _ := count_third_repeat n
  have hD : D.card = _ := count_fourth_repeat n
  have hE : E.card = _ := count_fifth_repeat n
  have hF : F.card = _ := count_alternating_duplicates n
  have hs := split_shape_count n
  omega

end A389392
