import CanonicalStrips

namespace A387171

private theorem sum_list_toFinset (parts : List ℕ) (distinct : parts.Nodup) :
    (∑ p ∈ parts.toFinset, p) = parts.sum := by
  induction parts with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨outside, nodup⟩ := List.nodup_cons.mp distinct
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using outside), List.sum_cons, ih nodup]

def gaps3 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter fun (u, v, w) => 6 + 3*u + 2*v + w = n

def partsFromGaps3 : ℕ × ℕ × ℕ → Finset ℕ
  | (u, v, w) => [u+1, u+v+2, u+v+w+3].toFinset

theorem sorted_partsFromGaps3 (u v w : ℕ) :
    (partsFromGaps3 (u, v, w)).sort = [u+1, u+v+2, u+v+w+3] := by
  let parts : List ℕ := [u+1, u+v+2, u+v+w+3]
  change parts.toFinset.sort = parts
  have sorted : parts.Pairwise (· < ·) := by
    simp [parts, List.pairwise_cons]; omega
  exact (List.toFinset_sort (r := (· ≤ ·)) (sorted.imp (fun {_ _} h => ne_of_lt h))).mpr
    (sorted.imp (fun {_ _} h => h.le))

theorem partsFromGaps3_injective : Function.Injective partsFromGaps3 := by
  rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ eq
  have lists := congrArg (fun s : Finset ℕ => s.sort) eq
  simp only [sorted_partsFromGaps3, List.cons.injEq, and_true] at lists
  simp only [Prod.mk.injEq]
  omega

theorem image_gaps3 (n : ℕ) :
    (gaps3 n).image partsFromGaps3 = distinctParts n 3 := by
  ext parts
  rw [Finset.mem_image, mem_distinctParts]
  constructor
  · rintro ⟨⟨u, v, w⟩, mem, rfl⟩
    have equation : 6 + 3*u + 2*v + w = n := (Finset.mem_filter.mp mem).2
    have inequalities : [u+1, u+v+2, u+v+w+3].Pairwise (· < ·) := by simp; omega
    have nd := inequalities.imp (fun {_ _} h => ne_of_lt h)
    change (∀ p ∈ [u+1, u+v+2, u+v+w+3].toFinset, 1 ≤ p ∧ p ≤ n) ∧
      ([u+1, u+v+2, u+v+w+3].toFinset : Finset ℕ).card = 3 ∧
      ∑ p ∈ ([u+1, u+v+2, u+v+w+3].toFinset : Finset ℕ), p = n
    refine ⟨?_, List.toFinset_card_of_nodup nd, ?_⟩
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl <;> omega
    rw [sum_list_toFinset _ nd]
    simp
    omega
  · rintro ⟨bounded, size, sum⟩
    have length : parts.sort.length = 3 := by simpa using size
    obtain ⟨a, b, c, listed⟩ := List.length_eq_three.mp length
    have sorted := parts.sortedLT_sort.pairwise
    rw [listed] at sorted
    have bounds : parts = {a, b, c} := by
      rw [← parts.sort_toFinset (· ≤ ·), listed]
      simp
    have pos : 1 ≤ a := bounded a (by rw [bounds]; simp) |>.1
    have ordered : a < b ∧ b < c := by
      simp at sorted
      omega
    have ne01 : a ≠ b := by omega
    have ne02 : a ≠ c := by omega
    have ne12 : b ≠ c := by omega
    have total : a+b+c = n := by
      rw [bounds] at sum
      simp [Finset.sum_insert, ne01, ne02, ne12] at sum
      omega
    refine ⟨(a-1, b-a-1, c-b-1), ?_, ?_⟩
    · simp only [gaps3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rw [bounds]
      unfold partsFromGaps3
      have g1 : a-1+1 = a := by omega
      have g2 : (a-1)+(b-a-1)+2 = b := by omega
      have g3 : (a-1)+(b-a-1)+(c-b-1)+3 = c := by omega
      simp [g1, g2, g3]

theorem card_distinctParts3 (n : ℕ) :
    (distinctParts n 3).card = (gaps3 n).card := by
  rw [← image_gaps3, Finset.card_image_of_injective _ partsFromGaps3_injective]


def gaps4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter fun (u, v, w, x) => 10 + 4*u + 3*v + 2*w + x = n

def partsFromGaps4 : ℕ × ℕ × ℕ × ℕ → Finset ℕ
  | (u, v, w, x) => [u+1, u+v+2, u+v+w+3, u+v+w+x+4].toFinset

theorem sorted_partsFromGaps4 (u v w x : ℕ) :
    (partsFromGaps4 (u, v, w, x)).sort = [u+1, u+v+2, u+v+w+3, u+v+w+x+4] := by
  let parts : List ℕ := [u+1, u+v+2, u+v+w+3, u+v+w+x+4]
  change parts.toFinset.sort = parts
  have sorted : parts.Pairwise (· < ·) := by
    simp [parts, List.pairwise_cons]; omega
  exact (List.toFinset_sort (r := (· ≤ ·)) (sorted.imp (fun {_ _} h => ne_of_lt h))).mpr
    (sorted.imp (fun {_ _} h => h.le))

theorem partsFromGaps4_injective : Function.Injective partsFromGaps4 := by
  rintro ⟨u, v, w, x⟩ ⟨u', v', w', x'⟩ eq
  have lists := congrArg (fun s : Finset ℕ => s.sort) eq
  simp only [sorted_partsFromGaps4, List.cons.injEq, and_true] at lists
  simp only [Prod.mk.injEq]
  omega

theorem image_gaps4 (n : ℕ) :
    (gaps4 n).image partsFromGaps4 = distinctParts n 4 := by
  ext parts
  rw [Finset.mem_image, mem_distinctParts]
  constructor
  · rintro ⟨⟨u, v, w, x⟩, mem, rfl⟩
    have equation : 10 + 4*u + 3*v + 2*w + x = n := (Finset.mem_filter.mp mem).2
    have inequalities : [u+1, u+v+2, u+v+w+3, u+v+w+x+4].Pairwise (· < ·) := by simp; omega
    have nd := inequalities.imp (fun {_ _} h => ne_of_lt h)
    change (∀ p ∈ [u+1, u+v+2, u+v+w+3, u+v+w+x+4].toFinset, 1 ≤ p ∧ p ≤ n) ∧
      ([u+1, u+v+2, u+v+w+3, u+v+w+x+4].toFinset : Finset ℕ).card = 4 ∧
      ∑ p ∈ ([u+1, u+v+2, u+v+w+3, u+v+w+x+4].toFinset : Finset ℕ), p = n
    refine ⟨?_, List.toFinset_card_of_nodup nd, ?_⟩
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl <;> omega
    rw [sum_list_toFinset _ nd]
    simp
    omega
  · rintro ⟨bounded, size, sum⟩
    have length : parts.sort.length = 4 := by simpa using size
    obtain ⟨a, b, c, d, listed⟩ := List.length_eq_four.mp length
    have sorted := parts.sortedLT_sort.pairwise
    rw [listed] at sorted
    have bounds : parts = {a, b, c, d} := by
      rw [← parts.sort_toFinset (· ≤ ·), listed]
      simp
    have pos : 1 ≤ a := bounded a (by rw [bounds]; simp) |>.1
    have ordered : a < b ∧ b < c ∧ c < d := by
      simp at sorted
      omega
    have ne01 : a ≠ b := by omega
    have ne02 : a ≠ c := by omega
    have ne03 : a ≠ d := by omega
    have ne12 : b ≠ c := by omega
    have ne13 : b ≠ d := by omega
    have ne23 : c ≠ d := by omega
    have total : a+b+c+d = n := by
      rw [bounds] at sum
      simp [Finset.sum_insert, ne01, ne02, ne03, ne12, ne13, ne23] at sum
      omega
    refine ⟨(a-1, b-a-1, c-b-1, d-c-1), ?_, ?_⟩
    · simp only [gaps4, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rw [bounds]
      unfold partsFromGaps4
      have g1 : a-1+1 = a := by omega
      have g2 : (a-1)+(b-a-1)+2 = b := by omega
      have g3 : (a-1)+(b-a-1)+(c-b-1)+3 = c := by omega
      have g4 : (a-1)+(b-a-1)+(c-b-1)+(d-c-1)+4 = d := by omega
      simp [g1, g2, g3, g4]

theorem card_distinctParts4 (n : ℕ) :
    (distinctParts n 4).card = (gaps4 n).card := by
  rw [← image_gaps4, Finset.card_image_of_injective _ partsFromGaps4_injective]


#print axioms card_distinctParts3
#print axioms card_distinctParts4

end A387171
