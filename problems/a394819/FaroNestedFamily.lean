import FaroSplitImages

namespace A394819

open OMA.S_oeis_a394819

private abbrev Extension := ℕ × Bool × Bool

private def applyExtensions (width : ℕ) (body : List ℕ) (steps : List Extension) : List ℕ :=
  steps.foldl (fun word (label, prepend, shuffle) =>
    rawExtendWord label width prepend shuffle word) body

private theorem PairedPatterns.extendRawBlocks {w w' n : ℕ}
    (hw : 0 < w) (hw' : 0 < w') (hn : 0 < n) {body body' : List ℕ}
    (h : PairedPatterns w w' n (canonical body, canonical body')) (steps : List Extension)
    (hd : steps.Pairwise (fun a b => a.1 ≠ b.1))
    (hf : ∀ a ∈ steps, a.1 ∉ body ∧ a.1 ∉ body') :
    PairedPatterns w w' (n+steps.length)
      (canonical (applyExtensions w body steps), canonical (applyExtensions w' body' steps)) := by
  induction steps generalizing n body body' with
  | nil => simpa [applyExtensions] using h
  | cons step rest ih =>
    obtain ⟨label, prepend, shuffle⟩ := step
    have hstep := List.pairwise_cons.mp hd
    obtain ⟨hfa, hfb⟩ := hf (label, prepend, shuffle) (List.mem_cons_self ..)
    have hp := h.extendRawBlock hw hw' hn label hfa hfb prepend shuffle
    have hlen : body.length = n*w := by
      simpa only [canonical, List.length_map] using fullLabelWords_length hw (h.full hw hw').1.1
    have hlen' : body'.length = n*w' := by
      simpa only [canonical, List.length_map] using fullLabelWords_length hw' (h.full hw hw').2.1
    have hnext (a : Extension) (ha : a ∈ rest) :
        a.1 ∉ rawExtendWord label w prepend shuffle body ∧
          a.1 ∉ rawExtendWord label w' prepend shuffle body' := by
      obtain ⟨hl, hr⟩ := hf a (List.mem_cons_of_mem _ ha)
      have hne : a.1 ≠ label := (hstep.1 a ha).symm
      exact ⟨fun hm => (rawExtendWord_mem hw hn hlen prepend shuffle hm).elim hne hl,
        fun hm => (rawExtendWord_mem hw' hn hlen' prepend shuffle hm).elim hne hr⟩
    have hh := ih (by omega) hp hstep.2 hnext
    simpa only [applyExtensions, List.foldl_cons, List.length_cons, Nat.add_right_comm, Nat.add_assoc] using hh

private def nestedSteps (turned : Bool) : List Extension :=
  if turned then [(5, true, false), (6, false, true), (7, false, true), (8, false, false)]
  else [(8, false, false), (7, true, true), (6, true, true), (5, true, false)]

def nestedRotationWord (width : ℕ) (body : List ℕ) (turned : Bool) : List ℕ :=
  applyExtensions width body (nestedSteps turned)

theorem PairedPatterns.nestedRotation {w w' : ℕ} (hw : 0 < w) (hw' : 0 < w')
    {body body' : List ℕ} (h : PairedPatterns w w' 5 (body, body')) (turned : Bool) :
    PairedPatterns w w' 9 (canonical (nestedRotationWord w body turned),
      canonical (nestedRotationWord w' body' turned)) := by
  have hl := (h.full hw hw').1
  have hr := (h.full hw hw').2
  have hbase : PairedPatterns w w' 5 (canonical body, canonical body') := by
    rwa [hl.2, hr.2]
  have hd : (nestedSteps turned).Pairwise (fun a b => a.1 ≠ b.1) := by
    cases turned <;> decide
  have hf : ∀ a ∈ nestedSteps turned, a.1 ∉ body ∧ a.1 ∉ body' := by
    intro a ha
    have hge : 5 ≤ a.1 := by
      cases turned <;> simp [nestedSteps] at ha <;> rcases ha with rfl | rfl | rfl | rfl <;> decide
    exact ⟨fun hm => Nat.not_lt_of_ge hge (generated_label_lt hw hl.1.1 hm),
      fun hm => Nat.not_lt_of_ge hge (generated_label_lt hw' hr.1.1 hm)⟩
  have result := hbase.extendRawBlocks hw hw' (by decide) (nestedSteps turned) hd hf
  cases turned <;> exact result

theorem nestedRotation_widthSix_eq {body : List ℕ} (hlen : body.length = 30) :
    nestedRotationWord 6 body false = nestedRotationWord 6 body true :=
  faro_rotate_nested 5 5 6 7 8 (by decide) body hlen

private def nestedPlacement (turned : Bool) : List ℕ :=
  let steps := (nestedSteps turned).map fun (label, prepend, shuffle) =>
    (label+30, prepend, shuffle)
  applyExtensions 7 (List.range 35) steps

private theorem nestedPlacement_map (body : List ℕ) (hlen : body.length = 35)
    (turned : Bool) :
    let decode (i : ℕ) := if i < 35 then body[i]! else i-30
    (nestedPlacement turned).map decode = nestedRotationWord 7 body turned := by
  dsimp only
  let decode (i : ℕ) := if i < 35 then body[i]! else i-30
  have hbody : (List.range 35).map decode = body := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 35
    · rw [List.getElem?_map, List.getElem?_range hi, getElem?_pos body i (by omega)]
      simp only [Option.map_some, decode, if_pos hi, getElem!_pos body i (by omega)]
    · have hle : (List.range 35).length ≤ i := by simpa using (Nat.le_of_not_gt hi)
      rw [List.getElem?_map, List.getElem?_eq_none hle, List.getElem?_eq_none (by omega)]
      rfl
  have h5 : decode 35 = 5 := rfl
  have h6 : decode 36 = 6 := rfl
  have h7 : decode 37 = 7 := rfl
  have h8 : decode 38 = 8 := rfl
  change (nestedPlacement turned).map decode = _
  cases turned <;>
    simp only [nestedPlacement, nestedRotationWord, nestedSteps, applyExtensions,
      Bool.false_eq_true, if_false, if_true, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, rawExtendWord, List.map_append,
      List.map_replicate, map_faro, hbody, h5, h6, h7, h8]

theorem nestedRotation_widthSeven_distinct {body other : List ℕ}
    (hlen : body.length = 35) (holen : other.length = 35) :
    canonical (nestedRotationWord 7 body false) ≠ canonical (nestedRotationWord 7 other true) := by
  have heq : (nestedRotationWord 7 body false)[0]? = (nestedRotationWord 7 body false)[6]? := by
    rw [← nestedPlacement_map body hlen false, List.getElem?_map, List.getElem?_map]
    have h : (nestedPlacement false)[0]? = (nestedPlacement false)[6]? := by decide +kernel
    rw [h]
  have hne : (nestedRotationWord 7 other true)[0]? ≠ (nestedRotationWord 7 other true)[6]? := by
    rw [← nestedPlacement_map other holen true, List.getElem?_map, List.getElem?_map]
    have h0 : (nestedPlacement true)[0]? = some 35 := by decide +kernel
    have h6 : (nestedPlacement true)[6]? = some 36 := by decide +kernel
    rw [h0, h6]
    change (some 5 : Option ℕ) ≠ some 6
    decide
  intro he
  obtain ⟨f, hf, _⟩ := canonical_eq_relabel he
  apply hne
  rw [← hf, List.getElem?_map, List.getElem?_map, heq]

theorem widthSixNestedRotation_two_neighbors {body : List ℕ}
    (hb : body ∈ canonicalFullWords 5 6) :
    ∃ first second : List ℕ, first ≠ second ∧
      PairedPatterns 6 7 9 (canonical (nestedRotationWord 6 body false), first) ∧
      PairedPatterns 6 7 9 (canonical (nestedRotationWord 6 body false), second) := by
  obtain ⟨other, hp⟩ := (pairedPatterns_left (by decide : 0 < 6)
    (by decide : 0 < 7) body).mpr hb
  have hbody := fullLabelWords_length (by decide) hb.1
  have hother := fullLabelWords_length (by decide) (hp.full (by decide) (by decide)).2.1
  refine ⟨_, _, nestedRotation_widthSeven_distinct hother hother,
    hp.nestedRotation (by decide) (by decide) false, ?_⟩
  rw [nestedRotation_widthSix_eq hbody]
  exact hp.nestedRotation (by decide) (by decide) true

private theorem splitTemplate_two_neighbors (family : Fin 5) {body : List ℕ}
    (hb : body ∈ canonicalFullWords 5 6) :
    ∃ first second : List ℕ, first ≠ second ∧
      PairedPatterns 6 7 9 (canonical (splitTemplate family body 5 6 7 8), first) ∧
      PairedPatterns 6 7 9 (canonical (splitTemplate family body 5 6 7 8), second) := by
  by_cases h : family.val < 4
  · let i : Fin 4 := ⟨family.val, h⟩
    rw [← show i.castSucc = family from Fin.ext rfl]
    exact splitTemplate_extension_two_neighbors i hb
  · have h4 : family = (4 : Fin 5) := by
      apply Fin.ext
      have := family.isLt
      change family.val = 4
      omega
    rw [h4]
    exact widthSixNestedRotation_two_neighbors hb

theorem widthSix_twoNeighbor_lowerBound :
    5 * (canonicalFullWords 5 6).encard ≤
      {word | ∃ first second : List ℕ, first ≠ second ∧
        PairedPatterns 6 7 9 (word, first) ∧ PairedPatterns 6 7 9 (word, second)}.encard := by
  let parameters := (Set.univ : Set (Fin 5)) ×ˢ canonicalFullWords 5 6
  let build (param : Fin 5 × List ℕ) := canonical (splitTemplate param.1 param.2 5 6 7 8)
  have hinj : Set.InjOn build parameters := by
    rintro ⟨i, left⟩ hl ⟨j, right⟩ hr he
    have hleft : left.length = 30 := fullLabelWords_length (by decide) hl.2.1
    have hright : right.length = 30 := fullLabelWords_length (by decide) hr.2.1
    have hb (a : ℕ) (ha : a ∈ left) : a < 5 := generated_label_lt (by decide) hl.2.1.1 ha
    have hb' (a : ℕ) (ha : a ∈ right) : a < 5 := generated_label_lt (by decide) hr.2.1.1 ha
    have hi : i = j := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact splitTemplate_canonical_ne h hleft hright hb hb' he
      · exact splitTemplate_canonical_ne h hright hleft hb' hb he.symm
    subst j
    exact Prod.ext rfl (splitTemplate_injOn i hl.2 hr.2 he)
  have hcard : parameters.encard = 5 * (canonicalFullWords 5 6).encard := by
    simp [parameters, Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  rw [← hcard, ← hinj.encard_image]
  apply Set.encard_mono
  rintro _ ⟨⟨i, body⟩, hb, rfl⟩
  exact splitTemplate_two_neighbors i hb.2

end A394819
