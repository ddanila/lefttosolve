import ShapeSets

namespace A387171

def normalized (x y : ℕ) : ℕ × ℕ := (min x y, max x y)

def fourShapes (a b c d : ℕ × ℕ) : Finset (ℕ × ℕ) := [a, b, c, d].toFinset

def Axis.ofList {n w : ℕ} (cuts : List ℕ) (size : cuts.length = w+1)
    (start : cuts[0]? = some 0) (finish : cuts[w]? = some n)
    (ordered : cuts.Pairwise (· < ·)) : Axis n w where
  cut i := cuts[i]?.getD 0
  first := by simp [start]
  last := by simp [finish]
  increasing i j lt bound := by
    have hj : j < cuts.length := by omega
    have hi : i < cuts.length := lt.trans hj
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.pairwise_iff_getElem.mp ordered i j hi hj lt

theorem Axis.interior {n w : ℕ} (axis : Axis n w) (i : ℕ) (pos : 0 < i) (inside : i < w) :
    0 < axis.cut i ∧ axis.cut i < n := by
  have lo := axis.increasing 0 i pos inside.le
  have hi := axis.increasing i w inside (le_refl w)
  simpa [axis.first, axis.last] using And.intro lo hi

theorem normalized_comm (a b : ℕ) : normalized a b = normalized b a := by
  simp [normalized, min_comm, max_comm]

theorem normalized_eq_iff (a b c d : ℕ) :
    normalized a b = normalized c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with ab | ba <;> rcases le_total c d with cd | dc <;>
    simp [normalized, *] <;> omega

def rawShapeSets (n : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  (∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ c < n ∧
    s = fourShapes (normalized n a) (normalized n (b-a))
      (normalized n (c-b)) (normalized n (n-c))) ∨
  (∃ h p q, 0 < h ∧ h < n ∧ 0 < p ∧ p < q ∧ q < n ∧
    s = fourShapes (normalized h p) (normalized h (q-p))
      (normalized h (n-q)) (normalized (n-h) n)) ∨
  (∃ a p h, 0 < a ∧ a < n ∧ 0 < p ∧ p < h ∧ h < n ∧
    s = fourShapes (normalized a p) (normalized a (h-p))
      (normalized n (n-h)) (normalized (n-a) h)) ∨
  (∃ a p q, 0 < a ∧ a < n ∧ 0 < p ∧ p ≤ q ∧ q < n ∧
    s = fourShapes (normalized a p) (normalized a (n-p))
      (normalized (n-a) q) (normalized (n-a) (n-q))) ∨
  (∃ a b p, 0 < a ∧ a < b ∧ b < n ∧ 0 < p ∧ p < n ∧
    s = fourShapes (normalized a p) (normalized a (n-p))
      (normalized (b-a) n) (normalized (n-b) n))


theorem representative_raw {n : ℕ} {s : Finset (ℕ × ℕ)}
    (rep : ℕ × ℕ × List Rectangle) (mem : rep ∈ representatives)
    (xs : Axis n rep.1) (ys : Axis n rep.2.1)
    (eq : s = (rep.2.2.map fun r => (stretchRectangle xs ys r).dimensions).toFinset) :
    rawShapeSets n s := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Or.inl
    refine ⟨ys.cut 1, ys.cut 2, ys.cut 3, (ys.interior 1 (by decide) (by decide)).1,
      ys.increasing 1 2 (by decide) (by decide), ys.increasing 2 3 (by decide) (by decide),
      (ys.interior 3 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inl ?_)
    refine ⟨xs.cut 1, ys.cut 1, ys.cut 2, (xs.interior 1 (by decide) (by decide)).1,
      (xs.interior 1 (by decide) (by decide)).2, (ys.interior 1 (by decide) (by decide)).1,
      ys.increasing 1 2 (by decide) (by decide), (ys.interior 2 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inl ?_))
    refine ⟨xs.cut 1, ys.cut 1, ys.cut 2, (xs.interior 1 (by decide) (by decide)).1,
      (xs.interior 1 (by decide) (by decide)).2, (ys.interior 1 (by decide) (by decide)).1,
      ys.increasing 1 2 (by decide) (by decide), (ys.interior 2 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    refine ⟨xs.cut 1, ys.cut 1, ys.cut 1, (xs.interior 1 (by decide) (by decide)).1,
      (xs.interior 1 (by decide) (by decide)).2, (ys.interior 1 (by decide) (by decide)).1,
      le_rfl, (ys.interior 1 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    refine ⟨xs.cut 1, xs.cut 2, ys.cut 1, (xs.interior 1 (by decide) (by decide)).1,
      xs.increasing 1 2 (by decide) (by decide), (xs.interior 2 (by decide) (by decide)).2,
      (ys.interior 1 (by decide) (by decide)).1, (ys.interior 1 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    refine ⟨xs.cut 1, ys.cut 1, ys.cut 2, (xs.interior 1 (by decide) (by decide)).1,
      (xs.interior 1 (by decide) (by decide)).2, (ys.interior 1 (by decide) (by decide)).1,
      (ys.increasing 1 2 (by decide) (by decide)).le, (ys.interior 2 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    have x1 := (xs.interior 1 (by decide) (by decide)).1
    have x12 := xs.increasing 1 2 (by decide) (by decide)
    refine ⟨xs.cut 2-xs.cut 1, xs.cut 2, ys.cut 1, by omega, by omega,
      (xs.interior 2 (by decide) (by decide)).2,
      (ys.interior 1 (by decide) (by decide)).1, (ys.interior 1 (by decide) (by decide)).2, ?_⟩
    have reorder : xs.cut 2-(xs.cut 2-xs.cut 1) = xs.cut 1 := by omega
    rw [reorder]
    have direct : s = fourShapes (normalized (xs.cut 1) n)
        (normalized (xs.cut 2-xs.cut 1) (ys.cut 1))
        (normalized (xs.cut 2-xs.cut 1) (n-ys.cut 1)) (normalized (n-xs.cut 2) n) := by
      simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
        ys.first, ys.last] using eq
    rw [direct]
    ext shape
    simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    tauto

theorem raw_representative {n : ℕ} {s : Finset (ℕ × ℕ)} (raw : rawShapeSets n s) :
    ∃ rep ∈ representatives, ∃ (xs : Axis n rep.1) (ys : Axis n rep.2.1),
      s = (rep.2.2.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  rcases raw with first | second | third | fourth | fifth
  · obtain ⟨a, b, c, ha, hab, hbc, hcn, eq⟩ := first
    let xs : Axis n 1 := Axis.ofList [0, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    let ys : Axis n 4 := Axis.ofList [0, a, b, c, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    refine ⟨representatives[0], List.getElem_mem (by decide), xs, ys, ?_⟩
    simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
      fourShapes, normalized] using eq
  · obtain ⟨h, p, q, hh, hhn, hp, hpq, hqn, eq⟩ := second
    let xs : Axis n 2 := Axis.ofList [0, h, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    let ys : Axis n 3 := Axis.ofList [0, p, q, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    refine ⟨representatives[1], List.getElem_mem (by decide), xs, ys, ?_⟩
    simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
      fourShapes, normalized] using eq
  · obtain ⟨a, p, h, ha, han, hp, hph, hhn, eq⟩ := third
    let xs : Axis n 2 := Axis.ofList [0, a, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    let ys : Axis n 3 := Axis.ofList [0, p, h, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    refine ⟨representatives[2], List.getElem_mem (by decide), xs, ys, ?_⟩
    simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
      fourShapes, normalized] using eq
  · obtain ⟨a, p, q, ha, han, hp, hpq, hqn, eq⟩ := fourth
    by_cases same : p = q
    · subst q
      let xs : Axis n 2 := Axis.ofList [0, a, n] (by rfl)
        (by rfl) (by rfl) (by simp; omega)
      let ys : Axis n 2 := Axis.ofList [0, p, n] (by rfl)
        (by rfl) (by rfl) (by simp; omega)
      refine ⟨representatives[3], List.getElem_mem (by decide), xs, ys, ?_⟩
      simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
        fourShapes, normalized] using eq
    · have lt : p < q := lt_of_le_of_ne hpq same
      let xs : Axis n 2 := Axis.ofList [0, a, n] (by rfl)
        (by rfl) (by rfl) (by simp; omega)
      let ys : Axis n 3 := Axis.ofList [0, p, q, n] (by rfl)
        (by rfl) (by rfl) (by simp; omega)
      refine ⟨representatives[5], List.getElem_mem (by decide), xs, ys, ?_⟩
      simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
        fourShapes, normalized] using eq
  · obtain ⟨a, b, p, ha, hab, hbn, hp, hpn, eq⟩ := fifth
    let xs : Axis n 3 := Axis.ofList [0, a, b, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    let ys : Axis n 2 := Axis.ofList [0, p, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    refine ⟨representatives[4], List.getElem_mem (by decide), xs, ys, ?_⟩
    simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
      fourShapes, normalized] using eq
theorem mem_tilingShapeSets_raw {n : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ tilingShapeSets n ↔ s.card = 4 ∧ rawShapeSets n s := by
  rw [mem_tilingShapeSets_representatives]
  constructor
  · rintro ⟨card, rep, mem, xs, ys, eq⟩
    exact ⟨card, representative_raw rep mem xs ys eq⟩
  · rintro ⟨card, raw⟩
    exact ⟨card, raw_representative raw⟩

theorem split_equal_height_is_parallel (n h p : ℕ) :
    fourShapes (normalized h p) (normalized h (h-p))
      (normalized n (n-h)) (normalized (n-h) h) =
    fourShapes (normalized h p) (normalized h (h-p))
      (normalized h (n-h)) (normalized (n-h) n) := by
  rw [normalized_comm n (n-h), normalized_comm (n-h) h]
  ext shape
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem fourShapes_card (a b c d : ℕ × ℕ) :
    (fourShapes a b c d).card = 4 ↔
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have eq := Multiset.toFinset_card_eq_card_iff_nodup
    (m := ([a,b,c,d] : Multiset (ℕ × ℕ)))
  change (fourShapes a b c d).card = 4 ↔ ([a,b,c,d] : List (ℕ × ℕ)).Nodup at eq
  rw [eq]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true]
  tauto

theorem split_distinct_iff (n a h p : ℕ)
    (apos : 0 < a) (an : a < n) (ppos : 0 < p) (ph : p < h) (hn : h < n)
    (different : a ≠ h) :
    (fourShapes (normalized a p) (normalized a (h-p)) (normalized n (n-h))
      (normalized (n-a) h)).card = 4 ↔ p ≠ h-p := by
  simp only [fourShapes_card, ne_eq, normalized_eq_iff]
  constructor
  · intro all eq
    exact all.1 (Or.inl ⟨by trivial, eq⟩)
  · intro unequal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms mem_tilingShapeSets_raw

end A387171
