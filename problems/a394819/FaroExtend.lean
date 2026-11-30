import FaroPairedRotation

namespace A394819

open OMA.S_oeis_a394819

/-- Place a fresh constant block on either side, then concatenate or shuffle. -/
def extendWord (n width : ℕ) (prepend shuffle : Bool) (body : List ℕ) : List ℕ :=
  let fresh := List.replicate width n
  canonical (if prepend then
    if shuffle then faro fresh body else fresh ++ body
  else
    if shuffle then faro body fresh else body ++ fresh)

theorem PairedPatterns.extendBlock {w w' n : ℕ}
    (hw : 0 < w) (hw' : 0 < w') (hn : 0 < n)
    {body body' : List ℕ} (h : PairedPatterns w w' n (body, body'))
    (prepend shuffle : Bool) :
    PairedPatterns w w' (n+1)
      (extendWord n w prepend shuffle body, extendWord n w' prepend shuffle body') := by
  obtain ⟨hl, hr⟩ := h.full hw hw'
  have hbase : PairedPatterns w w' n (canonical body, canonical body') := by
    rwa [hl.2, hr.2]
  have hdisj {width : ℕ} (hp : 0 < width) {word : List ℕ}
      (hg : word ∈ canonicalFullWords n width) :
      (List.replicate width n).Disjoint word := by
    intro a ha hb
    have he := List.eq_of_mem_replicate ha
    have hlt := generated_label_lt hp hg.1.1 hb
    omega
  have hd := hdisj hw hl
  have hd' := hdisj hw' hr
  have hb := PairedPatterns.blockRaw w w' n n
  cases prepend <;> cases shuffle
  · exact hbase.concatRaw hw hw' hb hd.symm hd'.symm
  · exact hbase.shuffleRaw hw hw' hn (by decide) hb hd.symm hd'.symm (Or.inr (one_dvd _))
  · simpa only [extendWord, if_true, Bool.false_eq_true, if_false, Nat.add_comm 1 n] using hb.concatRaw hw hw' hbase hd hd'
  · simpa only [extendWord, if_true, Bool.false_eq_true, if_false, Nat.add_comm 1 n] using
      hb.shuffleRaw hw hw' (by decide) hn hbase hd hd' (Or.inl (one_dvd _))

theorem extendWord_injOn {n width : ℕ} (hw : 0 < width) (hn : 0 < n)
    (prepend shuffle : Bool) :
    Set.InjOn (extendWord n width prepend shuffle) (canonicalFullWords n width) := by
  intro left hl right hr he
  have hlenl := fullLabelWords_length hw hl.1
  have hlenr := fullLabelWords_length hw hr.1
  have hp : 0 < left.length := hlenl ▸ Nat.mul_pos hn hw
  have hb : 0 < (List.replicate width n).length := by simpa using hw
  have heLen := hlenl.trans hlenr.symm
  have hd : (List.replicate width n).length ∣ left.length := by
    simp only [List.length_replicate, hlenl]
    exact dvd_mul_left _ _
  have hc : canonical left = canonical right := by
    cases prepend <;> cases shuffle
    · exact (canonical_append_eq_inputs heLen he).1
    · exact (canonical_faro_eq_inputs hp hb heLen rfl (Or.inr hd) he).1
    · exact (canonical_append_eq_inputs rfl he).2
    · exact (canonical_faro_eq_inputs hb hp rfl heLen (Or.inl hd) he).2
  simpa only [hl.2, hr.2] using hc

/-- Normalizing the child before extending it leaves the canonical result unchanged. -/
theorem extendWord_canonical {n width : ℕ} (hw : 0 < width) (hn : 0 < n)
    {body : List ℕ} (hf : canonical body ∈ canonicalFullWords n width) (hfresh : n ∉ body)
    (prepend shuffle : Bool) :
    extendWord n width prepend shuffle (canonical body) = extendWord n width prepend shuffle body := by
  let fresh := List.replicate width n
  have hraw : fresh.Disjoint body := by
    intro a ha hb
    exact hfresh (List.eq_of_mem_replicate ha ▸ hb)
  have hcanon : fresh.Disjoint (canonical body) := by
    intro a ha hb
    have he := List.eq_of_mem_replicate ha
    have hlt := generated_label_lt hw hf.1.1 hb
    omega
  have hlen := fullLabelWords_length hw hf.1
  have hlenRaw : body.length = n * width := by
    simpa only [canonical, List.length_map] using hlen
  have hp : 0 < body.length := hlenRaw ▸ Nat.mul_pos hn hw
  have hp' : 0 < (canonical body).length := hlen ▸ Nat.mul_pos hn hw
  have hpos : 0 < fresh.length := by simpa [fresh] using hw
  have hd : fresh.length ∣ body.length := by
    simp only [fresh, List.length_replicate, hlenRaw]
    exact dvd_mul_left _ _
  have hd' : fresh.length ∣ (canonical body).length := by
    simp only [fresh, List.length_replicate, hlen]
    exact dvd_mul_left _ _
  cases prepend <;> cases shuffle
  · change canonical (canonical body ++ fresh) = canonical (body ++ fresh)
    rw [canonical_append_disjoint _ _ hcanon.symm, canonical_append_disjoint _ _ hraw.symm,
      canonical_eraseDups_length, canonical_idempotent]
  · change canonical (faro (canonical body) fresh) = canonical (faro body fresh)
    rw [canonical_faro_join _ _ hcanon.symm hp' hpos (Or.inr hd'),
      canonical_faro_join _ _ hraw.symm hp hpos (Or.inr hd),
      canonical_eraseDups_length, canonical_idempotent]
  · change canonical (fresh ++ canonical body) = canonical (fresh ++ body)
    rw [canonical_append_disjoint _ _ hcanon, canonical_append_disjoint _ _ hraw,
      canonical_idempotent]
  · change canonical (faro fresh (canonical body)) = canonical (faro fresh body)
    rw [canonical_faro_join _ _ hcanon hpos hp' (Or.inl hd'),
      canonical_faro_join _ _ hraw hpos hp (Or.inl hd), canonical_idempotent]

/-- Each one-block extension carries a split to a split. -/
theorem widthSixExtension_two_neighbors (prepend shuffle : Bool) {body : List ℕ}
    (hb : body ∈ canonicalFullWords 5 6) :
    ∃ first second : List ℕ, first ≠ second ∧
      PairedPatterns 6 7 9
        (extendWord 8 6 prepend shuffle (canonical (rotationWord 6 5 6 7 body false)), first) ∧
      PairedPatterns 6 7 9
        (extendWord 8 6 prepend shuffle (canonical (rotationWord 6 5 6 7 body false)), second) := by
  obtain ⟨first, second, hne, hp, hq⟩ := widthSixEightBlockRotation_two_neighbors hb
  refine ⟨_, _, ?_, hp.extendBlock (by decide) (by decide) (by decide) prepend shuffle,
    hq.extendBlock (by decide) (by decide) (by decide) prepend shuffle⟩
  intro h
  exact hne (extendWord_injOn (by decide) (by decide) prepend shuffle
    (hp.full (by decide) (by decide)).2 (hq.full (by decide) (by decide)).2 h)

/-- Each of the four one-block extensions carries the eight-block splits
to distinct nine-block splits. -/
theorem widthSixExtension_twoNeighbor_lowerBound (prepend shuffle : Bool) :
    (canonicalFullWords 5 6).encard ≤
      {word | ∃ first second : List ℕ, first ≠ second ∧
        PairedPatterns 6 7 9 (word, first) ∧ PairedPatterns 6 7 9 (word, second)}.encard := by
  let rotate (body : List ℕ) := canonical (rotationWord 6 5 6 7 body false)
  let build := extendWord 8 6 prepend shuffle ∘ rotate
  have hrot : Set.InjOn rotate (canonicalFullWords 5 6) :=
    rotation_injOn_canonicalFullWords (by decide) 5 6 7
  have hrange : Set.MapsTo rotate (canonicalFullWords 5 6) (canonicalFullWords 8 6) := by
    intro body hb
    obtain ⟨first, _, _, hp, _⟩ := widthSixEightBlockRotation_two_neighbors hb
    exact (hp.full (by decide) (by decide)).1
  have hinj : Set.InjOn build (canonicalFullWords 5 6) :=
    (extendWord_injOn (by decide) (by decide) prepend shuffle).comp hrot hrange
  rw [← hinj.encard_image]
  apply Set.encard_mono
  rintro _ ⟨body, hb, rfl⟩
  exact widthSixExtension_two_neighbors prepend shuffle hb

end A394819
