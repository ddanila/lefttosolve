import Classification

open OMA.S_oeis_a389392

namespace A389392

/-- A full-side description contains four different shapes precisely
when the three inner legs are not all equal. -/
theorem full_card_four_iff {n h k l t : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hn : n = t + (h + k + l)) :
    (fullShapes n h k l t).card = 4 ↔ ¬ (h = k ∧ k = l) := by
  let entries : List Shape := [(n, t), (h + k, h), (k + l, k), (l + h, l)]
  have he : fullShapes n h k l t = (entries : Multiset Shape).toFinset := by
    ext p
    simp [fullShapes, entries]
  rw [he]
  change ((entries : Multiset Shape).toFinset.card = (entries : Multiset Shape).card) ↔ _
  rw [Multiset.toFinset_card_eq_card_iff_nodup]
  change entries.Nodup ↔ _
  simp [entries, List.nodup_cons]
  omega

/-- The only changes of full-side parameters that preserve the set are
cyclic rotations of its three inner legs. -/
theorem full_shape_collision {n h k l t H K L T : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hH : 0 < H) (_hK : 0 < K) (_hL : 0 < L) (hT : 0 < T)
    (hn : n = t + (h + k + l)) (hN : n = T + (H + K + L))
    (he : fullShapes n h k l t = fullShapes n H K L T) :
    t = T ∧ ((h = H ∧ k = K ∧ l = L) ∨ (h = K ∧ k = L ∧ l = H) ∨
      (h = L ∧ k = H ∧ l = K)) := by
  have hm (p : Shape) (hp : p ∈ fullShapes n h k l t) :
      p = (n, T) ∨ p = (H + K, H) ∨ p = (K + L, K) ∨ p = (L + H, L) := by
    rw [he] at hp
    simpa [fullShapes] using hp
  have ht' := hm (n, t) (by simp [fullShapes])
  have hh' := hm (h + k, h) (by simp [fullShapes])
  simp only [Prod.mk.injEq, true_and] at ht' hh'
  have htT : t = T := by omega
  exact ⟨htT, by omega⟩

theorem full_cyclic (n h k l t : ℕ) :
    fullShapes n h k l t = fullShapes n k l h t := by
  ext p
  simp only [fullShapes, Finset.mem_insert, Finset.mem_singleton]
  tauto

abbrev FourLengths := ℕ × ℕ × ℕ × ℕ

/-- Ordered positive compositions of the board side into four lengths. -/
def positiveLengths (n : ℕ) : Finset FourLengths :=
  let r := Finset.range (n + 1)
  (r ×ˢ r ×ˢ r ×ˢ r).filter fun (h, k, l, t) =>
    0 < h ∧ 0 < k ∧ 0 < l ∧ 0 < t ∧ n = t + (h + k + l)

theorem mem_positiveLengths {n h k l t : ℕ} :
    (h, k, l, t) ∈ positiveLengths n ↔
      0 < h ∧ 0 < k ∧ 0 < l ∧ 0 < t ∧ n = t + (h + k + l) := by
  simp only [positiveLengths, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro hp
    have hn := hp.2.2.2.2
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hp⟩

def fullLengths (n : ℕ) : Finset FourLengths :=
  (positiveLengths n).filter fun (h, k, l, _) => ¬ (h = k ∧ k = l)

theorem mem_fullLengths {n h k l t : ℕ} :
    (h, k, l, t) ∈ fullLengths n ↔
      (0 < h ∧ 0 < k ∧ 0 < l ∧ 0 < t ∧ n = t + (h + k + l)) ∧ ¬ (h = k ∧ k = l) := by
  simp only [fullLengths, Finset.mem_filter, mem_positiveLengths]

def fullLengthShapes (n : ℕ) (p : FourLengths) : Finset Shape :=
  fullShapes n p.1 p.2.1 p.2.2.1 p.2.2.2

theorem fullShapeSets_eq_image (n : ℕ) :
    fullShapeSets n = (fullLengths n).image (fullLengthShapes n) := by
  classical
  ext s
  rw [Finset.mem_image]
  change s ∈ (((shapesUpTo n).powersetCard 4).filter (FullFamily n)) ↔ _
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, h, k, l, t, hh, hk, hl, ht, hn, rfl⟩
    exact ⟨(h, k, l, t), mem_fullLengths.mpr
      ⟨⟨hh, hk, hl, ht, hn⟩, (full_card_four_iff hh hk hl ht hn).mp hc⟩, rfl⟩
  · rintro ⟨⟨h, k, l, t⟩, hp, rfl⟩
    obtain ⟨⟨hh, hk, hl, ht, hn⟩, hv⟩ := mem_fullLengths.mp hp
    have hcard := (full_card_four_iff hh hk hl ht hn).mpr hv
    have hf : FullFamily n (fullLengthShapes n (h, k, l, t)) :=
      ⟨h, k, l, t, hh, hk, hl, ht, hn, rfl⟩
    have hmem := (mem_tiling_shapes_iff (n := n)).mpr ⟨hcard, Or.inr hf⟩
    exact ⟨Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1, hf⟩

set_option maxHeartbeats 1000000 in
private theorem full_fiber_three {n : ℕ} {s : Finset Shape}
    (hs : s ∈ (fullLengths n).image (fullLengthShapes n)) :
    ((fullLengths n).filter fun p => fullLengthShapes n p = s).card = 3 := by
  classical
  obtain ⟨⟨h, k, l, t⟩, hp, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨⟨hh, hk, hl, ht, hn⟩, hv⟩ := mem_fullLengths.mp hp
  have he₁ := full_cyclic n h k l t
  have he₂ := full_cyclic n k l h t
  have hf : ((fullLengths n).filter fun p => fullLengthShapes n p =
        fullLengthShapes n (h, k, l, t)) =
      {(h, k, l, t), (k, l, h, t), (l, h, k, t)} := by
    ext ⟨H, K, L, T⟩
    simp only [Finset.mem_filter, mem_fullLengths, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hH, hK, hL, hT, hN⟩, _⟩, he⟩
      have hc := full_shape_collision hh hk hl ht hH hK hL hT hn hN he.symm
      simp only [Prod.mk.injEq]
      obtain ⟨htT, hrot'⟩ := hc
      rcases hrot' with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · exact Or.inl ⟨h₁.symm, h₂.symm, h₃.symm, htT.symm⟩
      · exact Or.inr (Or.inr ⟨h₃.symm, h₁.symm, h₂.symm, htT.symm⟩)
      · exact Or.inr (Or.inl ⟨h₂.symm, h₃.symm, h₁.symm, htT.symm⟩)
    · rintro (he | he | he)
      all_goals cases he
      · exact ⟨mem_fullLengths.mp hp, rfl⟩
      · exact ⟨⟨⟨hk, hl, hh, ht, by omega⟩, by omega⟩, he₁.symm⟩
      · exact ⟨⟨⟨hl, hh, hk, ht, by omega⟩, by omega⟩, (he₁.trans he₂).symm⟩
  rw [hf]
  have h₁ : (h, k, l, t) ≠ (k, l, h, t) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h₂ : (h, k, l, t) ≠ (l, h, k, t) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h₃ : (k, l, h, t) ≠ (l, h, k, t) := by simp only [ne_eq, Prod.mk.injEq]; omega
  simp [Finset.card_insert_of_notMem, h₁, h₂, h₃]

/-- Each valid full-side shape set has exactly three ordered descriptions. -/
theorem full_shape_count (n : ℕ) :
    (fullLengths n).card = 3 * (fullShapeSets n).card := by
  classical
  rw [fullShapeSets_eq_image, Finset.card_eq_sum_card_image (f := fullLengthShapes n)]
  rw [Finset.sum_congr rfl (fun _ hs => full_fiber_three hs)]
  simp [Nat.mul_comm]

/-- The excluded descriptions have three copies of a positive inner leg. -/
def equalInnerLengths (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun (h, t) =>
    0 < h ∧ 0 < t ∧ 3 * h + t = n

theorem full_lengths_count (n : ℕ) :
    (positiveLengths n).card = 3 * (fullShapeSets n).card + (equalInnerLengths n).card := by
  classical
  let expand (p : ℕ × ℕ) : FourLengths := (p.1, p.1, p.1, p.2)
  have he : ((positiveLengths n).filter fun (h, k, l, _) => h = k ∧ k = l) =
      (equalInnerLengths n).image expand := by
    ext ⟨h, k, l, t⟩
    simp only [Finset.mem_filter, mem_positiveLengths, Finset.mem_image]
    constructor
    · intro hp
      obtain ⟨⟨hh, hk, hl, ht, hn⟩, hhk, hkl⟩ := hp
      refine ⟨(h, t), ?_, ?_⟩
      · simp only [equalInnerLengths, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hh, ht, by omega⟩
      · simp [expand, ← hhk, ← hkl]
    · rintro ⟨⟨h', t'⟩, hp, he⟩
      simp only [expand, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      simp only [equalInnerLengths, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨_, hh, ht, hn⟩ := hp
      exact ⟨⟨hh, hh, hh, ht, by omega⟩, rfl, rfl⟩
  have hinj : Function.Injective expand := by
    rintro ⟨h, t⟩ ⟨k, u⟩ he
    simp only [expand, Prod.mk.injEq] at he ⊢
    exact ⟨he.1, he.2.2.2⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := positiveLengths n) (p := fun (h, k, l, _) => h = k ∧ k = l)
  change _ + (fullLengths n).card = _ at hpartition
  rw [he, Finset.card_image_of_injective _ hinj, full_shape_count] at hpartition
  omega

theorem equal_inner_count (n : ℕ) :
    (equalInnerLengths n).card = (n - 1) / 3 := by
  let lengths (i : ℕ) : ℕ × ℕ := (i + 1, n - 3 * (i + 1))
  have he : equalInnerLengths n = (Finset.range ((n - 1) / 3)).image lengths := by
    ext ⟨h, t⟩
    simp only [equalInnerLengths, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨_, hh, ht, hn⟩
      exact ⟨h - 1, by omega, by dsimp [lengths]; congr 1 <;> omega⟩
    · rintro ⟨i, hi, he⟩
      simp only [lengths, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  have hinj : Function.Injective lengths := fun i j h => by
    have he := congrArg Prod.fst h
    dsimp [lengths] at he
    omega
  rw [he, Finset.card_image_of_injective _ hinj, Finset.card_range]

end A389392
