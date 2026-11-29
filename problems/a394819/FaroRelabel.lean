import FaroCanonical

namespace A394819

open OMA.S_oeis_a394819

/-- Extend a permutation of the active labels by fixing every other label. -/
def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : ℕ) : ℕ :=
  if h : a < n then (σ ⟨a,h⟩).val else a

theorem relabel_lt {n a : ℕ} (σ : Equiv.Perm (Fin n)) (ha : a < n) :
    relabel σ a = (σ ⟨a,ha⟩).val := dif_pos ha

theorem relabel_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : ℕ) :
    relabel σ.symm (relabel σ a) = a := by
  by_cases ha : a < n
  · rw [relabel_lt σ ha, relabel_lt σ.symm (σ ⟨a,ha⟩).isLt]
    exact congrArg Fin.val (σ.symm_apply_apply ⟨a,ha⟩)
  · simp [relabel, ha]

theorem relabel_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (relabel σ) :=
  Function.LeftInverse.injective (relabel_inverse σ)

/-- Relabeling a generated word gives another generated word. -/
theorem relabel_generated {n width : ℕ} (σ : Equiv.Perm (Fin n)) {word : List ℕ}
    (h : LabelGenerated n width word) : LabelGenerated n width (word.map (relabel σ)) := by
  induction h with
  | block i =>
    rw [List.map_replicate, relabel_lt σ i.isLt]
    exact LabelGenerated.block (σ i)
  | concat _ _ hl hr =>
    simpa only [List.map_append] using LabelGenerated.concat hl hr
  | shuffle _ _ hd hl hr =>
    rw [map_faro]
    exact LabelGenerated.shuffle hl hr (by simpa only [List.length_map] using hd)

/-- Every label appearing in a generated word is a valid block index. -/
theorem generated_label_lt {n width : ℕ} {word : List ℕ} (hw : 0 < width)
    (h : LabelGenerated n width word) {a : ℕ} (ha : a ∈ word) : a < n := by
  obtain ⟨deck, hdeck, hword⟩ := lift_generated_labels hw h
  obtain ⟨labels, _, hp⟩ := generated_leaf_blocks hw hdeck
  rw [← hword] at ha
  have hm := (hp.map (fun card => card / width)).mem_iff.mp ha
  rw [List.map_flatMap] at hm
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
  rw [blockCards_labels hw i] at hi
  exact (List.mem_replicate.mp hi).2 ▸ i.isLt

theorem eraseDups_nodup (word : List ℕ) : word.eraseDups.Nodup := by
  have hn (rest seen : List ℕ) (h : seen.Nodup) :
      (List.eraseDupsBy.loop (· == ·) rest seen).Nodup := by
    induction rest generalizing seen with
    | nil => simp [List.eraseDupsBy.loop, h]
    | cons head tail ih =>
      rw [List.eraseDupsBy.loop]
      cases he : seen.any (fun x => head == x)
      · apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_, h⟩
        intro hm
        have ht : seen.any (fun x => head == x) = true :=
          List.any_eq_true.mpr ⟨head, hm, by simp⟩
        rw [ht] at he
        contradiction
      · exact ih seen h
  exact hn word [] (by simp)

/-- Every full label word is recovered from its canonical representative
by a permutation of the block labels. -/
theorem canonical_relabel_full {n width : ℕ} {word : List ℕ}
    (hw : 0 < width) (hgen : LabelGenerated n width word)
    (hcount : ∀ i : Fin n, word.count i.val = width) :
    ∃ σ : Equiv.Perm (Fin n), (canonical word).map (relabel σ) = word := by
  classical
  let labels := word.eraseDups
  have hmem (i : Fin n) : i.val ∈ labels := by
    apply List.mem_eraseDups.mpr
    exact List.count_pos_iff.mp (hcount i ▸ hw)
  let toFin : {i // i ∈ labels} ≃ Fin n := {
    toFun x := ⟨x.val, generated_label_lt hw hgen (List.mem_eraseDups.mp x.property)⟩
    invFun i := ⟨i.val, hmem i⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let e := (List.Nodup.getEquiv labels (eraseDups_nodup word)).trans toFin
  have hlen : labels.length = n := by
    simpa using Fintype.card_congr e
  let σ : Equiv.Perm (Fin n) := (finCongr hlen.symm).trans e
  refine ⟨σ, ?_⟩
  calc
    _ = (canonical word).map (fun i => labels[i]!) := by
      apply List.map_congr_left
      intro i hi
      have hil : i < labels.length := canonical_label_lt hi
      have hin : i < n := hlen ▸ hil
      rw [relabel_lt σ hin, getElem!_pos labels i hil]
      rfl
    _ = word := canonical_decode word

theorem count_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (word : List ℕ) (i : Fin n) :
    (word.map (relabel σ)).count (σ i).val = word.count i.val := by
  have ht : relabel σ i.val = (σ i).val := relabel_lt σ i.isLt
  rw [← ht]
  induction word with
  | nil => simp
  | cons a rest ih =>
    by_cases h : a = i.val
    · simp [h, ih]
    · have hn : relabel σ a ≠ relabel σ i.val := fun he => h (relabel_injective σ he)
      simp [h, hn, ih]

/-- Normalization preserves generation and the full block multiplicities. -/
theorem canonical_full {n width : ℕ} {word : List ℕ}
    (hw : 0 < width) (hgen : LabelGenerated n width word)
    (hcount : ∀ i : Fin n, word.count i.val = width) :
    LabelGenerated n width (canonical word) ∧
      (∀ i : Fin n, (canonical word).count i.val = width) ∧
      canonical (canonical word) = canonical word := by
  obtain ⟨σ, hσ⟩ := canonical_relabel_full hw hgen hcount
  have hinv : word.map (relabel σ.symm) = canonical word := by
    conv_lhs => rw [← hσ, List.map_map]
    trans (canonical word).map id
    · exact List.map_congr_left (fun i _ => relabel_inverse σ i)
    · exact List.map_id _
  have hc := relabel_generated σ.symm hgen
  rw [hinv] at hc
  refine ⟨hc, fun i => ?_, ?_⟩
  · rw [← count_relabel σ (canonical word) i, hσ]
    exact hcount (σ i)
  · have h := canonical_map (relabel σ) (relabel_injective σ) (canonical word)
    rw [hσ] at h
    exact h.symm

end A394819
