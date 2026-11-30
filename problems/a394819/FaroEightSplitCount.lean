import FaroPairedRoots
import FaroPairedRotation
import FaroSmallCounts

namespace A394819

def eightBlockRotationImage : Set (List ℕ) :=
  (fun body => canonical (rotationWord 6 5 6 7 body false)) '' canonicalFullWords 5 6

theorem eightBlockRotationImage_encard : eightBlockRotationImage.encard = 86 := by
  unfold eightBlockRotationImage
  have hinj : Set.InjOn (fun body => canonical (rotationWord 6 5 6 7 body false))
      (canonicalFullWords 5 6) := rotation_injOn_canonicalFullWords (by decide) 5 6 7
  rw [hinj.encard_image]
  exact split_parameters_encard

/-- Right uniqueness, two-neighbor bounds, and exhaustion of the rotation family
suffice to recover the exact difference, without computing either full row size. -/
theorem eightBlock_count_difference_of_splits
    (hr : PairedRightUnique 6 7 8)
    (hcap : ∀ a, (pairedNeighbors 6 7 8 a).length ≤ 2)
    (hexhaust : ∀ a b c, b ≠ c → PairedPatterns 6 7 8 (a,b) →
      PairedPatterns 6 7 8 (a,c) → a ∈ eightBlockRotationImage) :
    patternCount 8 7 = patternCount 8 6 + 86 := by
  classical
  let left := ((patternTable 6 8)[8]!).toFinset
  let right := ((patternTable 7 8)[8]!).toFinset
  let edge (a b : List ℕ) := PairedPatterns 6 7 8 (a,b)
  have leftMem (a : List ℕ) : a ∈ left ↔ a ∈ canonicalFullWords 8 6 := by
    exact List.mem_toFinset.trans (mem_patternTable (by decide) 8 (by decide) a)
  have rightMem (b : List ℕ) : b ∈ right ↔ b ∈ canonicalFullWords 8 7 := by
    exact List.mem_toFinset.trans (mem_patternTable (by decide) 8 (by decide) b)
  have hneighbor (a : List ℕ) :
      right.filter (edge a) = (pairedNeighbors 6 7 8 a).toFinset := by
    ext b
    rw [Finset.mem_filter, rightMem, List.mem_toFinset, mem_pairedNeighbors]
    exact ⟨fun h => h.2, fun h => ⟨(h.full (by decide) (by decide)).2, h⟩⟩
  have hleft (a : List ℕ) (ha : a ∈ left) :
      (right.filter (edge a)).card = 1 ∨ (right.filter (edge a)).card = 2 := by
    have hle : (right.filter (edge a)).card ≤ 2 := by
      rw [hneighbor, List.toFinset_card_of_nodup (pairedNeighbors_nodup 6 7 8 a)]
      exact hcap a
    have hpos : 0 < (right.filter (edge a)).card := by
      obtain ⟨b, hb⟩ := (pairedPatterns_left (by decide : 0 < 6) (by decide : 0 < 7) a).mpr ((leftMem a).mp ha)
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr
        ⟨(rightMem b).mpr (hb.full (by decide) (by decide)).2, hb⟩⟩
    omega
  have hright (b : List ℕ) (hb : b ∈ right) : (left.filter fun a => edge a b).card = 1 := by
    have hle : (left.filter fun a => edge a b).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha c hc
      exact hr a c b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2
    obtain ⟨a, ha⟩ := (pairedPatterns_right (by decide : 0 < 6) (by decide : 0 < 7) b).mpr ((rightMem b).mp hb)
    have hpos : 0 < (left.filter fun a => edge a b).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr
        ⟨(leftMem a).mpr (ha.full (by decide) (by decide)).1, ha⟩⟩
    omega
  let doubles := left.filter fun a => (right.filter (edge a)).card = 2
  have hdoubles : (↑doubles : Set (List ℕ)) = eightBlockRotationImage := by
    ext a
    change a ∈ doubles ↔ _
    simp only [doubles, Finset.mem_filter]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨b,hb,c,hc,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (right.filter (edge a)).card)
      exact hexhaust a b c hne (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
    · rintro ⟨body,hbody,rfl⟩
      obtain ⟨b,c,hne,hb,hc⟩ := widthSixEightBlockRotation_two_neighbors hbody
      have ha := (leftMem _).mpr (hb.full (by decide) (by decide)).1
      have hpos : 1 < (right.filter (edge _)).card := Finset.one_lt_card.mpr
        ⟨b, Finset.mem_filter.mpr ⟨(rightMem b).mpr (hb.full (by decide) (by decide)).2, hb⟩,
         c, Finset.mem_filter.mpr ⟨(rightMem c).mpr (hc.full (by decide) (by decide)).2, hc⟩, hne⟩
      refine ⟨ha, ?_⟩
      rcases hleft _ ha with h | h
      · dsimp only at h hpos
        omega
      · exact h
  have hd : doubles.card = 86 := by
    have hh := congrArg Set.encard hdoubles
    rw [Set.encard_coe_eq_coe_finsetCard, eightBlockRotationImage_encard] at hh
    exact_mod_cast hh
  have he := card_add_eq_of_degrees left right edge hleft
    (fun b hb => Or.inl (hright b hb))
  change left.card + doubles.card = _ at he
  rw [hd, Finset.filter_false_of_mem (fun b hb h => by have := hright b hb; omega),
    Finset.card_empty, Nat.add_zero] at he
  have hlcard : left.card = patternCount 8 6 :=
    List.toFinset_card_of_nodup (patternTable_last_nodup 6 8)
  have hrcard : right.card = patternCount 8 7 :=
    List.toFinset_card_of_nodup (patternTable_last_nodup 7 8)
  have hsum : left.card + 86 = right.card := he.trans (Nat.add_zero right.card)
  exact hrcard.symm.trans (hsum.symm.trans (congrArg (fun count : ℕ => count + 86) hlcard))

end A394819
