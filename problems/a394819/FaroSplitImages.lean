import FaroExtend

namespace A394819

open OMA.S_oeis_a394819

/-- The four extensions of the single rotation and the nested rotation. -/
def splitTemplate (family : Fin 5) (body : List ℕ) (first short last fresh : ℕ) : List ℕ :=
  let a := List.replicate 6 first
  let b := List.replicate 6 short
  let c := List.replicate 6 last
  let d := List.replicate 6 fresh
  let rotated := a ++ faro b (body ++ c)
  match family.val with
  | 0 => rotated ++ d
  | 1 => faro rotated d
  | 2 => d ++ rotated
  | 3 => faro d rotated
  | _ => a ++ faro b (faro c (body ++ d))

private theorem splitTemplate_map (family : Fin 5) (body : List ℕ)
    (first short last fresh : ℕ) (f : ℕ → ℕ) :
    (splitTemplate family body first short last fresh).map f =
      splitTemplate family (body.map f) (f first) (f short) (f last) (f fresh) := by
  fin_cases family <;> simp [splitTemplate, List.map_append, map_faro]

private def placement (family : Fin 5) : List ℕ := splitTemplate family (List.range 30) 30 31 32 33

private def decodePlacement (body : List ℕ) (i : ℕ) : ℕ :=
  if i < 30 then body[i]! else i-25

private theorem placement_map (family : Fin 5) (body : List ℕ) (hlen : body.length = 30) :
    (placement family).map (decodePlacement body) = splitTemplate family body 5 6 7 8 := by
  have hbody : (List.range 30).map (decodePlacement body) = body := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < 30
    · rw [List.getElem?_map, List.getElem?_range h, getElem?_pos body i (by omega)]
      simp only [Option.map_some, decodePlacement, if_pos h, getElem!_pos body i (by omega)]
    · have hi : (List.range 30).length ≤ i := by simpa using Nat.le_of_not_gt h
      rw [List.getElem?_map, List.getElem?_eq_none hi, List.getElem?_eq_none (by omega)]
      rfl
  rw [placement, splitTemplate_map, hbody]
  rfl

private theorem decodePlacement_distinct (body : List ℕ) (hlen : body.length = 30)
    (hbound : ∀ x ∈ body, x < 5) {a b : ℕ} (h : a ≠ b)
    (hm : 30 ≤ a ∨ 30 ≤ b) : decodePlacement body a ≠ decodePlacement body b := by
  have small (i : ℕ) (hi : i < 30) : decodePlacement body i < 5 := by
    rw [decodePlacement, if_pos hi, getElem!_pos body i (by omega)]
    exact hbound _ (List.getElem_mem _)
  by_cases ha : a < 30
  · have hb : ¬ b < 30 := by omega
    have hlt := small a ha
    rw [show decodePlacement body b = b-25 by simp [decodePlacement, hb]]
    omega
  · by_cases hb : b < 30
    · have hlt := small b hb
      rw [show decodePlacement body a = a-25 by simp [decodePlacement, ha]]
      omega
    · simp only [decodePlacement, if_neg ha, if_neg hb]
      omega

/-- The selected two positions distinguish each ordered pair of families. -/
private def probe (i j : Fin 5) : ℕ × ℕ :=
  match i.val, j.val with
  | 0, 1 => (6, 13)
  | 0, 2 => (6, 7)
  | 0, 3 => (0, 1)
  | 0, 4 => (6, 13)
  | 1, 2 => (6, 7)
  | 1, 3 => (0, 1)
  | 1, 4 => (7, 47)
  | 2, 3 => (0, 1)
  | 2, 4 => (6, 7)
  | _, _ => (0, 1)

private def separatesAt (i j : Fin 5) (p q : ℕ) : Bool :=
  match (placement i)[p]?, (placement i)[q]?, (placement j)[p]?, (placement j)[q]? with
  | some a, some a', some b, some c => a == a' && b != c && (30 ≤ b || 30 ≤ c)
  | _, _, _, _ => false

private theorem probeDistinguishes (i j : Fin 5) (h : i < j) :
    let (p, q) := probe i j
    separatesAt i j p q ∨ separatesAt j i p q := by
  have hcheck : ∀ i j : Fin 5, i < j →
      let (p, q) := probe i j
      separatesAt i j p q ∨ separatesAt j i p q := by
    decide +kernel
  exact hcheck i j h

private theorem separatesAt_ne {i j : Fin 5} {p q : ℕ}
    (hs : separatesAt i j p q) {left right : List ℕ}
    (hl : left.length = 30) (hr : right.length = 30)
    (hb : ∀ a ∈ right, a < 5) :
    canonical (splitTemplate i left 5 6 7 8) ≠ canonical (splitTemplate j right 5 6 7 8) := by
  unfold separatesAt at hs
  split at hs
  · rename_i a a' b c hp hq hu hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hs
    obtain ⟨⟨heq, hne⟩, hmark⟩ := hs
    subst a'
    have hleft : (splitTemplate i left 5 6 7 8)[p]? =
        (splitTemplate i left 5 6 7 8)[q]? := by
      rw [← placement_map i left hl, List.getElem?_map, List.getElem?_map, hp, hq]
    have hright : (splitTemplate j right 5 6 7 8)[p]? ≠
        (splitTemplate j right 5 6 7 8)[q]? := by
      rw [← placement_map j right hr, List.getElem?_map, List.getElem?_map, hu, hv]
      exact fun he => decodePlacement_distinct right hr hb hne hmark (Option.some.inj he)
    intro he
    obtain ⟨f, hf, _⟩ := canonical_eq_relabel he
    apply hright
    rw [← hf, List.getElem?_map, List.getElem?_map, hleft]
  · contradiction
theorem splitTemplate_canonical_ne {i j : Fin 5} (h : i < j) {left right : List ℕ}
    (hl : left.length = 30) (hr : right.length = 30)
    (hb : ∀ a ∈ left, a < 5) (hb' : ∀ a ∈ right, a < 5) :
    canonical (splitTemplate i left 5 6 7 8) ≠ canonical (splitTemplate j right 5 6 7 8) := by
  have hs := probeDistinguishes i j h
  change separatesAt i j (probe i j).1 (probe i j).2 ∨
    separatesAt j i (probe i j).1 (probe i j).2 at hs
  rcases hs with hs | hs
  · exact separatesAt_ne hs hl hr hb'
  · exact Ne.symm (separatesAt_ne hs hr hl hb)

private def extendsAtFront (family : Fin 4) : Bool := decide (2 ≤ family.val)
private def extendsByShuffle (family : Fin 4) : Bool := decide (family.val % 2 = 1)

private theorem splitTemplate_extension (family : Fin 4) {body : List ℕ}
    (hb : body ∈ canonicalFullWords 5 6) :
    canonical (splitTemplate family.castSucc body 5 6 7 8) =
      extendWord 8 6 (extendsAtFront family) (extendsByShuffle family)
        (canonical (rotationWord 6 5 6 7 body false)) := by
  obtain ⟨first, _, _, hp, _⟩ := widthSixEightBlockRotation_two_neighbors hb
  have hcanonical := (hp.full (by decide) (by decide)).1
  have hlen : body.length = 30 := fullLabelWords_length (by decide) hb.1
  have hbody : 8 ∉ body := fun hm => by
    have := generated_label_lt (by decide) hb.1.1 hm
    omega
  have hnot : 8 ∉ rotationWord 6 5 6 7 body false := by
    change 8 ∉ List.replicate 6 5 ++ faro (List.replicate 6 6) (body ++ List.replicate 6 7)
    intro hm
    have hp := faro_perm (List.replicate 6 6) (body ++ List.replicate 6 7)
      (by decide) (by simp [hlen])
      (Or.inl (by simp [hlen]))
    rcases List.mem_append.mp hm with hm | hm
    · simp at hm
    · have hm' := hp.mem_iff.mp hm
      simp [hbody] at hm'
  rw [extendWord_canonical (by decide) (by decide) hcanonical hnot]
  fin_cases family <;> rfl

private theorem splitExtension_family_eq {i j : Fin 4} {left right : List ℕ}
    (hl : left ∈ canonicalFullWords 5 6) (hr : right ∈ canonicalFullWords 5 6)
    (he : canonical (splitTemplate i.castSucc left 5 6 7 8) =
      canonical (splitTemplate j.castSucc right 5 6 7 8)) : i = j := by
  have hleft : left.length = 30 := fullLabelWords_length (by decide) hl.1
  have hright : right.length = 30 := fullLabelWords_length (by decide) hr.1
  have hb (a : ℕ) (ha : a ∈ left) : a < 5 := generated_label_lt (by decide) hl.1.1 ha
  have hb' (a : ℕ) (ha : a ∈ right) : a < 5 := generated_label_lt (by decide) hr.1.1 ha
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact splitTemplate_canonical_ne (show i.castSucc < j.castSucc from h) hleft hright hb hb' he
  · exact splitTemplate_canonical_ne (show j.castSucc < i.castSucc from h) hright hleft hb' hb he.symm

theorem splitTemplate_extension_two_neighbors (family : Fin 4) {body : List ℕ}
    (hb : body ∈ canonicalFullWords 5 6) :
    ∃ first second : List ℕ, first ≠ second ∧
      PairedPatterns 6 7 9 (canonical (splitTemplate family.castSucc body 5 6 7 8), first) ∧
      PairedPatterns 6 7 9 (canonical (splitTemplate family.castSucc body 5 6 7 8), second) := by
  rw [splitTemplate_extension family hb]
  exact widthSixExtension_two_neighbors _ _ hb

theorem splitTemplate_injOn (family : Fin 5) :
    Set.InjOn (fun body => canonical (splitTemplate family body 5 6 7 8))
      (canonicalFullWords 5 6) := by
  intro left hl right hr he
  change canonical (splitTemplate family left 5 6 7 8) =
    canonical (splitTemplate family right 5 6 7 8) at he
  by_cases h : family.val < 4
  · let i : Fin 4 := ⟨family.val, h⟩
    have hf : i.castSucc = family := Fin.ext rfl
    rw [← hf, splitTemplate_extension i hl, splitTemplate_extension i hr] at he
    obtain ⟨first, _, _, hp, _⟩ := widthSixEightBlockRotation_two_neighbors hl
    obtain ⟨second, _, _, hq, _⟩ := widthSixEightBlockRotation_two_neighbors hr
    have he' := extendWord_injOn (by decide) (by decide) (extendsAtFront i) (extendsByShuffle i)
      (hp.full (by decide) (by decide)).1 (hq.full (by decide) (by decide)).1 he
    exact rotation_injOn_canonicalFullWords (by decide) 5 6 7 hl hr he'
  · have hf : family = (4 : Fin 5) := by
      apply Fin.ext
      have := family.isLt
      change family.val = 4
      omega
    rw [hf] at he
    exact nested_rotation_injOn_canonicalFullWords (by decide) 5 6 7 8 hl hr he

theorem widthSixFourExtensions_twoNeighbor_lowerBound :
    4 * (canonicalFullWords 5 6).encard ≤
      {word | ∃ first second : List ℕ, first ≠ second ∧
        PairedPatterns 6 7 9 (word, first) ∧ PairedPatterns 6 7 9 (word, second)}.encard := by
  let parameters := (Set.univ : Set (Fin 4)) ×ˢ canonicalFullWords 5 6
  let build (param : Fin 4 × List ℕ) :=
    canonical (splitTemplate param.1.castSucc param.2 5 6 7 8)
  have hinj : Set.InjOn build parameters := by
    rintro ⟨i, left⟩ hl ⟨j, right⟩ hr he
    have hi := splitExtension_family_eq hl.2 hr.2 he
    change i = j at hi
    subst j
    exact Prod.ext rfl (splitTemplate_injOn i.castSucc hl.2 hr.2 he)
  have hcard : parameters.encard = 4 * (canonicalFullWords 5 6).encard := by
    simp [parameters, Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  rw [← hcard, ← hinj.encard_image]
  apply Set.encard_mono
  rintro _ ⟨⟨i, body⟩, hb, rfl⟩
  change ∃ first second : List ℕ, first ≠ second ∧
    PairedPatterns 6 7 9 (canonical (splitTemplate i.castSucc body 5 6 7 8), first) ∧
    PairedPatterns 6 7 9 (canonical (splitTemplate i.castSucc body 5 6 7 8), second)
  rw [splitTemplate_extension i hb.2]
  exact widthSixExtension_two_neighbors _ _ hb.2

end A394819
