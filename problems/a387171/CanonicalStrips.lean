import CanonicalSplit
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

namespace A387171

def distinctParts (n k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powersetCard k).filter fun parts => ∑ p ∈ parts, p = n

theorem mem_distinctParts (n k : ℕ) (parts : Finset ℕ) :
    parts ∈ distinctParts n k ↔
      (∀ p ∈ parts, 1 ≤ p ∧ p ≤ n) ∧ parts.card = k ∧ ∑ p ∈ parts, p = n := by
  simp [distinctParts, Finset.subset_iff, and_assoc]

def stripFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (distinctParts n 4).image fun parts => parts.image (normalized n)

theorem normalized_fixed_injective (n : ℕ) : Function.Injective (normalized n) := by
  intro a b eq
  rw [normalized_eq_iff] at eq
  omega

theorem shapeImage_injective (n : ℕ) :
    Function.Injective (fun parts : Finset ℕ => parts.image (normalized n)) := by
  intro a b eq
  ext x
  have member (s : Finset ℕ) : normalized n x ∈ s.image (normalized n) ↔ x ∈ s := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨y, h, e⟩ => normalized_fixed_injective n e ▸ h, fun h => ⟨x, h, rfl⟩⟩
  change a.image (normalized n) = b.image (normalized n) at eq
  rw [← member a, ← member b, eq]

theorem card_stripFamily (n : ℕ) :
    (stripFamily n).card = (distinctParts n 4).card :=
  Finset.card_image_of_injective _ (shapeImage_injective n)

theorem four_strips_raw {n a b c : ℕ}
    (ap : 0 < a) (ab : a < b) (bc : b < c) (cn : c < n)
    (card : (fourShapes (normalized n a) (normalized n (b-a))
      (normalized n (c-b)) (normalized n (n-c))).card = 4) :
    fourShapes (normalized n a) (normalized n (b-a)) (normalized n (c-b))
      (normalized n (n-c)) ∈ stripFamily n := by
  let parts : Finset ℕ := {a, b-a, c-b, n-c}
  have imageEq : parts.image (normalized n) =
      fourShapes (normalized n a) (normalized n (b-a)) (normalized n (c-b))
        (normalized n (n-c)) := by simp [parts, fourShapes]
  have distinct := (fourShapes_card _ _ _ _).mp card
  have hne (x y : ℕ) (h : normalized n x ≠ normalized n y) : x ≠ y := fun e => h (e ▸ rfl)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := distinct
  have no1 := hne _ _ d1
  have no2 := hne _ _ d2
  have no3 := hne _ _ d3
  have no4 := hne _ _ d4
  have no5 := hne _ _ d5
  have no6 := hne _ _ d6
  apply Finset.mem_image.mpr
  refine ⟨parts, (mem_distinctParts n 4 parts).mpr ⟨?_, ?_, ?_⟩, imageEq⟩
  · intro p hp
    simp [parts] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  · rw [← Finset.card_image_of_injective parts (normalized_fixed_injective n), imageEq]
    exact card
  · simp [parts, Finset.sum_insert, no1, no2, no3, no4, no5, no6]
    omega

theorem stripFamily_subset (n : ℕ) : stripFamily n ⊆ tilingShapeSets n := by
  intro s mem
  obtain ⟨parts, inParts, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨positive, card, sum⟩ := (mem_distinctParts n 4 parts).mp inParts
  obtain ⟨a,b,c,d, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_four.mp card
  have ap : 1 ≤ a := (positive a (by simp)).1
  have bp : 1 ≤ b := (positive b (by simp)).1
  have cp : 1 ≤ c := (positive c (by simp)).1
  have dp : 1 ≤ d := (positive d (by simp)).1
  have total : a+b+c+d = n := by
    simp [Finset.sum_insert, ab, ac, ad, bc, bd, cd] at sum
    omega
  apply mem_tilingShapeSets_raw.mpr
  refine ⟨by rw [Finset.card_image_of_injective _ (normalized_fixed_injective n)]; exact card,
    Or.inl ⟨a, a+b, a+b+c, by omega, by omega, by omega, by omega, ?_⟩⟩
  have last : n-(a+b+c) = d := by omega
  simp [last, fourShapes]

theorem distinctParts_lt {n k : ℕ} (many : 2 ≤ k) (parts : Finset ℕ)
    (mem : parts ∈ distinctParts n k) {p : ℕ} (hp : p ∈ parts) : p < n := by
  obtain ⟨positive, card, sum⟩ := (mem_distinctParts n k parts).mp mem
  have diff := Finset.card_erase_add_one hp
  have nonempty : 0 < (parts.erase p).card := by omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp nonempty
  have qp := (positive q (Finset.mem_of_mem_erase hq)).1
  have below : q ≤ ∑ x ∈ parts.erase p, x :=
    Finset.single_le_sum (fun x _ => Nat.zero_le x) hq
  have eq := Finset.sum_erase_add (f := id) parts hp
  change (∑ x ∈ parts.erase p, x)+p = ∑ x ∈ parts, x at eq
  omega

def parallelFromParts (n h : ℕ) (parts : Finset ℕ) : Finset (ℕ × ℕ) :=
  insert (normalized n (n-h)) (parts.image (normalized h))

def parallelFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((Finset.Ioo 0 n) ×ˢ distinctParts n 3).image fun (h, parts) => parallelFromParts n h parts

theorem full_not_in_partsImage {n h : ℕ} (hn : h < n) {parts : Finset ℕ}
    (mem : parts ∈ distinctParts n 3) (x : ℕ) :
    normalized n x ∉ parts.image (normalized h) := by
  intro yes
  obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp yes
  have pn := distinctParts_lt (by decide) parts mem hp
  rw [normalized_eq_iff] at eq
  omega

theorem card_parallelFamily (n : ℕ) :
    (parallelFamily n).card = (n-1)*(distinctParts n 3).card := by
  have inj : Set.InjOn (fun x : ℕ × Finset ℕ => parallelFromParts n x.1 x.2)
      (((Finset.Ioo 0 n) ×ˢ distinctParts n 3 : Finset (ℕ × Finset ℕ)) : Set (ℕ × Finset ℕ)) := by
    rintro ⟨h, a⟩ ha ⟨j, b⟩ hb eq
    change parallelFromParts n h a = parallelFromParts n j b at eq
    obtain ⟨hm, am⟩ : h ∈ Finset.Ioo 0 n ∧ a ∈ distinctParts n 3 := Finset.mem_product.mp ha
    obtain ⟨jm, bm⟩ : j ∈ Finset.Ioo 0 n ∧ b ∈ distinctParts n 3 := Finset.mem_product.mp hb
    have hn := (Finset.mem_Ioo.mp hm).2
    have jn := (Finset.mem_Ioo.mp jm).2
    have full : normalized n (n-h) ∈ parallelFromParts n j b := by
      rw [← eq]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp full with same | impossible
    · have height : h = j := by have := normalized_fixed_injective n same; omega
      subst j
      have tails := congrArg (fun s : Finset (ℕ × ℕ) => s.erase (normalized n (n-h))) eq
      change (insert (normalized n (n-h)) (a.image (normalized h))).erase (normalized n (n-h)) =
        (insert (normalized n (n-h)) (b.image (normalized h))).erase (normalized n (n-h)) at tails
      rw [Finset.erase_insert (full_not_in_partsImage hn am _),
        Finset.erase_insert (full_not_in_partsImage hn bm _)] at tails
      exact Prod.ext rfl (shapeImage_injective h tails)
    · exact (full_not_in_partsImage jn bm _ impossible).elim
  unfold parallelFamily
  rw [Finset.card_image_iff.mpr inj, Finset.card_product, Nat.card_Ioo]
  simp

theorem parallel_three (n h a b c : ℕ) :
    parallelFromParts n h {a,b,c} = parallelShapes n h a b c := by
  ext shape
  simp [parallelFromParts, parallelShapes, fourShapes]
  tauto

theorem parallel_raw {n h p q : ℕ}
    (hp : 0 < h) (hn : h < n) (pp : 0 < p) (pq : p < q) (qn : q < n)
    (card : (parallelShapes n h p (q-p) (n-q)).card = 4) :
    parallelShapes n h p (q-p) (n-q) ∈ parallelFamily n := by
  let parts : Finset ℕ := {p, q-p, n-q}
  have distinct : p ≠ q-p ∧ p ≠ n-q ∧ q-p ≠ n-q := by
    obtain ⟨a,b,_,c,_,_⟩ := (fourShapes_card _ _ _ _).mp card
    exact ⟨fun eq => a (congrArg (normalized h) eq),
      fun eq => b (congrArg (normalized h) eq), fun eq => c (congrArg (normalized h) eq)⟩
  obtain ⟨ab, ac, bc⟩ := distinct
  apply Finset.mem_image.mpr
  refine ⟨(h, parts), Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨hp, hn⟩, ?_⟩,
    parallel_three n h p (q-p) (n-q)⟩
  apply (mem_distinctParts n 3 parts).mpr
  refine ⟨?_, Finset.card_eq_three.mpr ⟨_, _, _, ab, ac, bc, rfl⟩, ?_⟩
  · intro a ha
    simp [parts] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  · simp [parts, Finset.sum_insert, ab, ac, bc]
    omega

theorem parallelFamily_subset (n : ℕ) : parallelFamily n ⊆ tilingShapeSets n := by
  intro shapes mem
  obtain ⟨⟨h, parts⟩, domain, eq⟩ := Finset.mem_image.mp mem
  obtain ⟨hm, pm⟩ : h ∈ Finset.Ioo 0 n ∧ parts ∈ distinctParts n 3 := Finset.mem_product.mp domain
  obtain ⟨hp, hn⟩ := Finset.mem_Ioo.mp hm
  obtain ⟨positive, size, sum⟩ := (mem_distinctParts n 3 parts).mp pm
  have cardinal : (parallelFromParts n h parts).card = 4 := by
    unfold parallelFromParts
    rw [Finset.card_insert_of_notMem (full_not_in_partsImage hn pm _),
      Finset.card_image_of_injective _ (normalized_fixed_injective h), size]
  obtain ⟨a,b,c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.mp size
  have ap : 1 ≤ a := (positive a (by simp)).1
  have bp : 1 ≤ b := (positive b (by simp)).1
  have cp : 1 ≤ c := (positive c (by simp)).1
  have total : a+b+c = n := by
    simp [Finset.sum_insert, ab, ac, bc] at sum
    omega
  change parallelFromParts n h {a,b,c} = shapes at eq
  rw [← eq, mem_tilingShapeSets_raw]
  refine ⟨cardinal, Or.inr (Or.inl ⟨h, a, a+b, hp, hn, by omega, by omega, by omega, ?_⟩)⟩
  have last : n-(a+b) = c := by omega
  rw [parallel_three, normalized_comm (n-h) n, last, Nat.add_sub_cancel_left]
  rfl

theorem splitParallel_disjoint (n : ℕ) : Disjoint (splitFamily n) (parallelFamily n) := by
  rw [Finset.disjoint_left]
  intro s split parallel
  obtain ⟨t, ht⟩ := mem_splitFamily.mp split
  obtain ⟨⟨h, parts⟩, domain, eq⟩ := Finset.mem_image.mp parallel
  obtain ⟨hm, pm⟩ : h ∈ Finset.Ioo 0 n ∧ parts ∈ distinctParts n 3 := Finset.mem_product.mp domain
  have hn := (Finset.mem_Ioo.mp hm).2
  have card := ((mem_distinctParts _ _ _).mp pm).2.1
  obtain ⟨a,b,c, _, _, _, rfl⟩ := Finset.card_eq_three.mp card
  change parallelFromParts n h {a,b,c} = s at eq
  rw [parallel_three] at eq
  exact t.ne_parallel h a b c hn
    (distinctParts_lt (by decide) _ pm (by simp))
    (distinctParts_lt (by decide) _ pm (by simp))
    (distinctParts_lt (by decide) _ pm (by simp)) (ht.trans eq.symm)

#print axioms card_stripFamily
#print axioms four_strips_raw
#print axioms stripFamily_subset
#print axioms card_parallelFamily
#print axioms splitParallel_disjoint

end A387171
