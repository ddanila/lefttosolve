import OMAStatements.S_oeis_a343017

namespace A343017

open OMA.S_oeis_a343017
open scoped Classical

instance eligibleDecidable (xs : List ℕ) : DecidablePred (eligible xs) :=
  fun m => inferInstanceAs
    (Decidable (xs.getLastD 0 < m ∧ m ∉ subsetSums xs))

theorem mem_subsetSums_cons {x m : ℕ} {xs : List ℕ} :
    m ∈ subsetSums (x :: xs) ↔ m ∈ subsetSums xs ∨
      ∃ t ∈ subsetSums xs, x + t = m := by
  simp [subsetSums]

theorem subsetSums_le_sum {xs : List ℕ} {m : ℕ}
    (hm : m ∈ subsetSums xs) : m ≤ xs.sum := by
  induction xs generalizing m with
  | nil => simpa [subsetSums] using hm
  | cons x xs ih =>
    rw [mem_subsetSums_cons] at hm
    rcases hm with hm | ⟨t, ht, rfl⟩
    · have := ih hm
      simp only [List.sum_cons]
      omega
    · exact Nat.add_le_add_left (ih ht) x

theorem subsetSums_reflect {xs : List ℕ} {m : ℕ}
    (hm : m ∈ subsetSums xs) : xs.sum - m ∈ subsetSums xs := by
  induction xs generalizing m with
  | nil => simp [subsetSums]
  | cons x xs ih =>
    rw [mem_subsetSums_cons] at hm ⊢
    rcases hm with hm | ⟨t, ht, rfl⟩
    · right
      refine ⟨xs.sum - m, ih hm, ?_⟩
      have := subsetSums_le_sum hm
      simp only [List.sum_cons]
      omega
    · left
      rw [show (x :: xs).sum - (x + t) = xs.sum - t by simp only [List.sum_cons]; omega]
      exact ih ht

theorem mem_subsetSums_reflect_iff {xs : List ℕ} {m : ℕ} (h : m ≤ xs.sum) :
    xs.sum - m ∈ subsetSums xs ↔ m ∈ subsetSums xs := by
  constructor
  · intro hm
    have hr := subsetSums_reflect hm
    rwa [show xs.sum - (xs.sum - m) = m by omega] at hr
  · exact subsetSums_reflect

theorem mem_subsetSums_append_singleton {xs : List ℕ} {x m : ℕ} :
    m ∈ subsetSums (xs ++ [x]) ↔
      m ∈ subsetSums xs ∨ ∃ t ∈ subsetSums xs, x + t = m := by
  induction xs generalizing m with
  | nil => simp [subsetSums, eq_comm]
  | cons y ys ih =>
    simp only [List.cons_append, mem_subsetSums_cons, ih]
    constructor
    · rintro ((hm | ⟨t, ht, rfl⟩) | ⟨u, (hu | ⟨t, ht, rfl⟩), rfl⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inr ⟨t, Or.inl ht, rfl⟩
      · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
      · exact Or.inr ⟨y + t, Or.inr ⟨t, ht, rfl⟩, by omega⟩
    · rintro ((hm | ⟨t, ht, rfl⟩) | ⟨u, (hu | ⟨t, ht, rfl⟩), rfl⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inr ⟨t, Or.inl ht, rfl⟩
      · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
      · exact Or.inr ⟨x + t, Or.inr ⟨t, ht, rfl⟩, by omega⟩

theorem mem_subsetSums_append_of_lt {xs : List ℕ} {x m : ℕ} (h : m < x) :
    m ∈ subsetSums (xs ++ [x]) ↔ m ∈ subsetSums xs := by
  rw [mem_subsetSums_append_singleton]
  exact ⟨fun hm => hm.elim id (by rintro ⟨t, -, ht⟩; omega), Or.inl⟩

theorem mem_middle_iff {xs : List ℕ} {x t : ℕ} (h : x + t ≤ xs.sum) :
    x + t ∈ subsetSums (xs ++ [x]) ↔
      t ∈ subsetSums xs ∨ xs.sum - (x + t) ∈ subsetSums xs := by
  rw [mem_subsetSums_append_singleton, ← mem_subsetSums_reflect_iff h]
  constructor
  · rintro (hm | ⟨u, hu, equality⟩)
    · exact Or.inr hm
    · exact Or.inl (show t ∈ subsetSums xs by rwa [show t = u by omega])
  · rintro (ht | hm)
    · exact Or.inr ⟨t, ht, rfl⟩
    · exact Or.inl hm

theorem infinite_eligible (xs : List ℕ) : (Set.ofPred (eligible xs)).Infinite := by
  refine (Set.Ioi_infinite (max xs.sum (xs.getLastD 0))).mono ?_
  intro m hm
  have hsum := lt_of_le_of_lt (le_max_left _ _) (Set.mem_Ioi.mp hm)
  have hlast := lt_of_le_of_lt (le_max_right _ _) (Set.mem_Ioi.mp hm)
  exact ⟨hlast, fun h => (not_le_of_gt hsum) (subsetSums_le_sum h)⟩

theorem initialSegment_length (n : ℕ) : (initialSegment n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initialSegment, ih]

theorem a_succ_eq_nextTerm (n : ℕ) : a (n + 1) = nextTerm (initialSegment n) := by
  simp [a, initialSegment]

theorem a_succ_eligible (n : ℕ) : eligible (initialSegment n) (a (n + 1)) := by
  rw [a_succ_eq_nextTerm, nextTerm]
  exact Nat.nth_mem_of_infinite (infinite_eligible _) _

theorem a_strictMono : StrictMono a := by
  exact strictMono_nat_of_lt_succ fun n => (a_succ_eligible n).1

theorem a_succ_count (n : ℕ) : Nat.count (eligible (initialSegment n)) (a (n + 1)) = n := by
  rw [a_succ_eq_nextTerm, nextTerm,
    Nat.count_nth_of_infinite (infinite_eligible _), initialSegment_length]

noncomputable def prefixSum (n : ℕ) : ℕ := (initialSegment n).sum

noncomputable def gaps (n lo hi : ℕ) : Finset ℕ :=
  (Finset.Ioo lo hi).filter fun m => m ∉ subsetSums (initialSegment n)

@[simp] theorem mem_gaps {n lo hi m : ℕ} :
    m ∈ gaps n lo hi ↔ lo < m ∧ m < hi ∧ m ∉ subsetSums (initialSegment n) := by
  simp [gaps, and_assoc]

theorem prefixSum_succ (n : ℕ) : prefixSum (n + 1) = prefixSum n + a (n + 1) := by
  simp [prefixSum, initialSegment, a_succ_eq_nextTerm]

theorem gaps_before_next (n : ℕ) (b : ℕ) :
    (gaps n (a n) b).card = Nat.count (eligible (initialSegment n)) b := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext m
  rw [Finset.mem_filter, Finset.mem_range, mem_gaps]
  unfold eligible a
  tauto

theorem card_gaps_consecutive (n : ℕ) :
    (gaps n (a n) (a (n + 1))).card = n := by
  rw [gaps_before_next, a_succ_count]

theorem gaps_succ_of_le {n lo hi : ℕ} (h : hi ≤ a (n + 1)) :
    gaps (n + 1) lo hi = gaps n lo hi := by
  ext m
  simp only [mem_gaps]
  constructor <;> rintro ⟨hl, hu, hm⟩ <;> refine ⟨hl, hu, ?_⟩ <;>
    simpa only [initialSegment, mem_subsetSums_append_of_lt
      (lt_of_lt_of_le hu (h.trans_eq (a_succ_eq_nextTerm n)))] using hm

theorem next_lt_of_card_gaps {n b : ℕ} (h : n < (gaps n (a n) b).card) :
    a (n + 1) < b := by
  by_contra! hle
  rw [gaps_before_next] at h
  have hm := Nat.count_monotone (p := eligible (initialSegment n)) hle
  rw [a_succ_count] at hm
  omega

theorem reflected_gaps {n lo hi : ℕ} (hhi : hi ≤ prefixSum n) :
    (gaps n lo hi).image (prefixSum n - ·) =
      gaps n (prefixSum n - hi) (prefixSum n - lo) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl, hu, hg⟩ := mem_gaps.mp hy
    have hs : y ≤ prefixSum n := by omega
    exact mem_gaps.mpr ⟨by omega, by omega,
      fun hm => hg ((mem_subsetSums_reflect_iff hs).mp hm)⟩
  · intro hx
    obtain ⟨hl, hu, hg⟩ := mem_gaps.mp hx
    have hs : x ≤ prefixSum n := by omega
    refine Finset.mem_image.mpr ⟨prefixSum n - x, ?_, by omega⟩
    exact mem_gaps.mpr ⟨by omega, by omega,
      fun hm => hg ((mem_subsetSums_reflect_iff hs).mp hm)⟩

theorem reflected_gaps_card {n lo hi : ℕ} (hhi : hi ≤ prefixSum n) :
    (gaps n (prefixSum n - hi) (prefixSum n - lo)).card =
      (gaps n lo hi).card := by
  rw [← reflected_gaps hhi]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' := (mem_gaps.mp (Finset.mem_coe.mp hx)).2.1
  have hy' := (mem_gaps.mp (Finset.mem_coe.mp hy)).2.1
  change prefixSum n - x = prefixSum n - y at hxy
  omega

theorem reflected_card_le {n c : ℕ} (hshort : 2 * a n < prefixSum n) :
    (gaps n c (a n)).card ≤ (gaps n (a n) (prefixSum n - c)).card := by
  rw [← reflected_gaps_card (by omega : a n ≤ prefixSum n)]
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hlo, hhi, hmiss⟩ := mem_gaps.mp hm
  exact mem_gaps.mpr ⟨by omega, hhi, hmiss⟩

theorem reflected_next_lt {n c : ℕ} (hshort : 2 * a n < prefixSum n)
    (hc : n < (gaps n c (a n)).card) : a (n + 1) < prefixSum n - c :=
  next_lt_of_card_gaps (lt_of_lt_of_le hc (reflected_card_le hshort))

theorem baseline_update_of_short {n : ℕ} (hn : 2 ≤ n)
    (hshort : 2 * a (n + 2) < prefixSum (n + 2)) :
    a (n + 3) < prefixSum (n + 2) - a n := by
  let lower := gaps (n + 2) (a n) (a (n + 1))
  let upper := gaps (n + 2) (a (n + 1)) (a (n + 2))
  have hcLower : lower.card = n := by
    dsimp only [lower]
    rw [gaps_succ_of_le (le_of_lt (a_strictMono (Nat.lt_succ_self (n + 1)))),
      gaps_succ_of_le le_rfl, card_gaps_consecutive]
  have hcUpper : upper.card = n + 1 := by
    dsimp only [upper]
    rw [gaps_succ_of_le le_rfl, card_gaps_consecutive]
  have hd : Disjoint lower upper := by
    apply Finset.disjoint_left.mpr
    intro x hl hu
    exact (not_lt_of_ge (mem_gaps.mp hl).2.1.le) (mem_gaps.mp hu).1
  have hsub : lower ∪ upper ⊆ gaps (n + 2) (a n) (a (n + 2)) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨hl, hu, hm⟩ := mem_gaps.mp h
      exact mem_gaps.mpr ⟨hl, hu.trans (a_strictMono (Nat.lt_succ_self _)), hm⟩
    · obtain ⟨hl, hu, hm⟩ := mem_gaps.mp h
      exact mem_gaps.mpr ⟨(a_strictMono (Nat.lt_succ_self _)).trans hl, hu, hm⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hcLower, hcUpper] at hc
  exact reflected_next_lt hshort (by omega)

theorem nextTerm_eq_of_count {xs : List ℕ} {m : ℕ}
    (hm : eligible xs m) (hc : Nat.count (eligible xs) m = xs.length) :
    nextTerm xs = m := by
  rw [nextTerm, ← hc, Nat.nth_count hm]

theorem initialSegment_six : initialSegment 6 = [1, 3, 7, 14, 26, 39] := by
  have h0 : initialSegment 0 = [] := rfl
  have h1 : initialSegment 1 = [1] := by
    change initialSegment 0 ++ [nextTerm (initialSegment 0)] = _
    rw [h0, nextTerm_eq_of_count (by decide +kernel : eligible [] 1)
      (by decide +kernel)]
    rfl
  have h2 : initialSegment 2 = [1, 3] := by
    change initialSegment 1 ++ [nextTerm (initialSegment 1)] = _
    rw [h1, nextTerm_eq_of_count (by decide +kernel : eligible [1] 3)
      (by decide +kernel)]
    rfl
  have h3 : initialSegment 3 = [1, 3, 7] := by
    change initialSegment 2 ++ [nextTerm (initialSegment 2)] = _
    rw [h2, nextTerm_eq_of_count (by decide +kernel : eligible [1, 3] 7)
      (by decide +kernel)]
    rfl
  have h4 : initialSegment 4 = [1, 3, 7, 14] := by
    change initialSegment 3 ++ [nextTerm (initialSegment 3)] = _
    rw [h3, nextTerm_eq_of_count (by decide +kernel : eligible [1, 3, 7] 14)
      (by decide +kernel)]
    rfl
  have h5 : initialSegment 5 = [1, 3, 7, 14, 26] := by
    change initialSegment 4 ++ [nextTerm (initialSegment 4)] = _
    rw [h4, nextTerm_eq_of_count (by decide +kernel : eligible [1, 3, 7, 14] 26)
      (by decide +kernel)]
    rfl
  have h6 : initialSegment 6 = [1, 3, 7, 14, 26, 39] := by
    change initialSegment 5 ++ [nextTerm (initialSegment 5)] = _
    rw [h5, nextTerm_eq_of_count (by decide +kernel : eligible [1, 3, 7, 14, 26] 39)
      (by decide +kernel)]
    rfl
  exact h6

theorem short_stage (n : ℕ) (hn : 6 ≤ n) : 2 * a n < prefixSum n := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold a prefixSum
    rw [initialSegment_six]
    decide +kernel
  | succ n hn ih =>
    have h := baseline_update_of_short (n := n - 2) (by omega)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 3 = n + 1 by omega] at h
    have bound := h ih
    rw [prefixSum_succ]
    omega

theorem baseline_update (n : ℕ) (hn : 6 ≤ n) :
    a (n + 1) < prefixSum n - a (n - 2) := by
  have h := baseline_update_of_short (n := n - 2) (by omega)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 3 = n + 1 by omega] at h
  exact h (short_stage n hn)

noncomputable def middleGaps (n : ℕ) : Finset ℕ :=
  gaps n (a n) (prefixSum n - a n)

theorem improved_update_of_middle {n : ℕ} (hn : 6 ≤ n)
    (hmid : 2 ≤ (middleGaps n).card) :
    a (n + 1) < prefixSum n - a (n - 1) := by
  have hs := short_stage n hn
  have hmono : a (n - 1) < a n := a_strictMono (by omega)
  let upper := gaps n (prefixSum n - a n) (prefixSum n - a (n - 1))
  have hu : upper.card = n - 1 := by
    dsimp only [upper]
    rw [reflected_gaps_card (by omega : a n ≤ prefixSum n)]
    have he : n - 1 + 1 = n := by omega
    have hstable := gaps_succ_of_le (n := n - 1) (lo := a (n - 1)) (hi := a n)
      (by rw [he])
    rw [he] at hstable
    rw [hstable]
    simpa only [he] using card_gaps_consecutive (n - 1)
  have hd : Disjoint (middleGaps n) upper := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (mem_gaps.mp hx).2.1.le) (mem_gaps.mp hy).1
  have hsub : middleGaps n ∪ upper ⊆ gaps n (a n) (prefixSum n - a (n - 1)) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hl, hu, hg⟩ := mem_gaps.mp hx
      exact mem_gaps.mpr ⟨hl, by omega, hg⟩
    · obtain ⟨hl, hu, hg⟩ := mem_gaps.mp hx
      exact mem_gaps.mpr ⟨by omega, hu, hg⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hu] at hc
  exact next_lt_of_card_gaps (by omega)

theorem zero_mem_subsetSums (xs : List ℕ) : 0 ∈ subsetSums xs := by
  induction xs with
  | nil => simp [subsetSums]
  | cons x xs ih => exact mem_subsetSums_cons.mpr (Or.inl ih)

theorem a_mem_subsetSums_succ (n : ℕ) : a (n + 1) ∈ subsetSums (initialSegment (n + 1)) := by
  rw [initialSegment, a_succ_eq_nextTerm, mem_subsetSums_append_singleton]
  exact Or.inr ⟨0, zero_mem_subsetSums _, by simp⟩

theorem middle_endpoint_mem {n : ℕ} (hn : 0 < n) :
    prefixSum n - a n ∈ subsetSums (initialSegment n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact subsetSums_reflect (a_mem_subsetSums_succ k)

theorem gaps_mono_upper {n lo x y : ℕ} (h : x ≤ y) :
    gaps n lo x ⊆ gaps n lo y := by
  intro m hm
  obtain ⟨hl, hu, hg⟩ := mem_gaps.mp hm
  exact mem_gaps.mpr ⟨hl, hu.trans_le h, hg⟩

theorem card_gaps_previous (n : ℕ) (hn : 0 < n) :
    (gaps n (a (n - 1)) (a n)).card = n - 1 := by
  have he : n - 1 + 1 = n := by omega
  have hstable := gaps_succ_of_le (n := n - 1) (lo := a (n - 1)) (hi := a n)
    (by rw [he])
  rw [he] at hstable
  rw [hstable]
  simpa only [he] using card_gaps_consecutive (n - 1)

theorem two_early_gaps {n : ℕ} (hn : 7 ≤ n) :
    2 ≤ (gaps n (a (n - 1))
      (min (prefixSum (n - 1) - a (n - 2)) (a n))).card := by
  have he : n - 1 + 1 = n := by omega
  have he' : n - 1 - 1 = n - 2 := by omega
  rw [show gaps n (a (n - 1)) (min (prefixSum (n - 1) - a (n - 2)) (a n)) =
    gaps (n - 1) (a (n - 1)) (min (prefixSum (n - 1) - a (n - 2)) (a n)) by
      have hh := gaps_succ_of_le (n := n - 1) (lo := a (n - 1))
        (hi := min (prefixSum (n - 1) - a (n - 2)) (a n))
        (by rw [he]; exact min_le_right _ _)
      simpa only [he] using hh]
  rcases le_total (prefixSum (n - 1) - a (n - 2)) (a n) with h | h
  · rw [min_eq_left h]
    have hc := reflected_card_le (n := n - 1) (c := a (n - 2))
      (short_stage (n - 1) (by omega))
    have hbase := card_gaps_previous (n - 1) (by omega)
    rw [he'] at hbase
    rw [hbase] at hc
    omega
  · rw [min_eq_right h]
    have hc := card_gaps_consecutive (n - 1)
    rw [he] at hc
    omega

theorem early_cutoff_card {n : ℕ} (hn : 7 ≤ n) (hmid : (middleGaps n).card ≤ 1) :
    (gaps n (a n) (a n + a (n - 2) + 1)).card + 2 ≤ n := by
  let cutoff := a n + a (n - 2)
  let threshold := prefixSum (n - 1) - a (n - 2)
  let early := gaps n (a (n - 1)) (min threshold (a n))
  let all := gaps n (a (n - 1)) (a n)
  let low := gaps n (a n) (cutoff + 1)
  have hshort := short_stage n (by omega)
  have hlts : a (n - 2) < a n := a_strictMono (by omega)
  have hsum : prefixSum n = prefixSum (n - 1) + a n := by
    have h := prefixSum_succ (n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  have hcut : cutoff < prefixSum n := by dsimp [cutoff]; omega
  have hthreshold : prefixSum n - cutoff = threshold := by
    dsimp [cutoff, threshold]
    omega
  have hearly : 2 ≤ early.card := two_early_gaps hn
  have hearly_sub : early ⊆ all := gaps_mono_upper (min_le_right _ _)
  have ht : a (n - 1) < threshold := by
    have he : early.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := he
    obtain ⟨hl, hu, _⟩ := mem_gaps.mp hx
    exact hl.trans (hu.trans_le (min_le_left _ _))
  have hsub : low ⊆ middleGaps n ∪ (all \ early).image (prefixSum n - ·) := by
    intro x hx
    obtain ⟨hl, hu, hg⟩ := mem_gaps.mp hx
    apply Finset.mem_union.mpr
    rcases lt_trichotomy x (prefixSum n - a n) with h | h | h
    · exact Or.inl (mem_gaps.mpr ⟨hl, h, hg⟩)
    · exact False.elim (hg (h ▸ middle_endpoint_mem (by omega)))
    · right
      have hxs : x ≤ prefixSum n := by omega
      have hreflect : threshold ≤ prefixSum n - x := by omega
      refine Finset.mem_image.mpr ⟨prefixSum n - x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, by omega⟩
      · exact mem_gaps.mpr ⟨ht.trans_le hreflect, by omega,
          fun hm => hg ((mem_subsetSums_reflect_iff hxs).mp hm)⟩
      · intro hm
        exact (not_lt_of_ge hreflect) ((mem_gaps.mp hm).2.1.trans_le (min_le_left _ _))
  have hunion := Finset.card_le_card hsub
  have hadd := Finset.card_union_le (middleGaps n) ((all \ early).image (prefixSum n - ·))
  have himage := Finset.card_image_le (s := all \ early) (f := (prefixSum n - ·))
  have hall : all.card = n - 1 := card_gaps_previous n (by omega)
  have hdiff := Finset.card_sdiff_of_subset hearly_sub
  change low.card + 2 ≤ n
  omega

theorem improved_update_of_earlier {j : ℕ} (hj : 7 ≤ j)
    (hmid : (middleGaps j).card ≤ 1) :
    a (j + 3) < prefixSum (j + 2) - (a j + a (j - 2)) := by
  let cutoff := a j + a (j - 2)
  let lower := gaps (j + 2) cutoff (a (j + 1))
  let upper := gaps (j + 2) (a (j + 1)) (a (j + 2))
  have hlo : 2 ≤ lower.card := by
    dsimp only [lower]
    rw [gaps_succ_of_le (le_of_lt (a_strictMono (Nat.lt_succ_self (j + 1)))),
      gaps_succ_of_le le_rfl]
    have hsub : gaps j (a j) (a (j + 1)) ⊆
        gaps j (a j) (cutoff + 1) ∪ gaps j cutoff (a (j + 1)) := by
      intro x hx
      obtain ⟨hl, hu, hm⟩ := mem_gaps.mp hx
      apply Finset.mem_union.mpr
      by_cases he : x ≤ cutoff
      · exact Or.inl (mem_gaps.mpr ⟨hl, by omega, hm⟩)
      · exact Or.inr (mem_gaps.mpr ⟨by omega, hu, hm⟩)
    have hc := Finset.card_le_card hsub
    rw [card_gaps_consecutive] at hc
    have hsum := Finset.card_union_le (gaps j (a j) (cutoff + 1))
      (gaps j cutoff (a (j + 1)))
    have hlow := early_cutoff_card hj hmid
    change (gaps j (a j) (cutoff + 1)).card + 2 ≤ j at hlow
    omega
  have hcut : cutoff < a (j + 1) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < lower.card)
    obtain ⟨hl, hu, _⟩ := mem_gaps.mp hx
    exact hl.trans hu
  have hup : upper.card = j + 1 := by
    dsimp only [upper]
    rw [gaps_succ_of_le le_rfl, card_gaps_consecutive]
  have hdis : Disjoint lower upper := by
    apply Finset.disjoint_left.mpr
    intro x hl hu
    exact (not_lt_of_ge (mem_gaps.mp hl).2.1.le) (mem_gaps.mp hu).1
  have hsub : lower ∪ upper ⊆ gaps (j + 2) cutoff (a (j + 2)) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hl, hu, hm⟩ := mem_gaps.mp hx
      exact mem_gaps.mpr ⟨hl, hu.trans (a_strictMono (Nat.lt_succ_self _)), hm⟩
    · obtain ⟨hl, hu, hm⟩ := mem_gaps.mp hx
      exact mem_gaps.mpr ⟨hcut.trans hl, hu, hm⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hup] at hc
  change a (j + 3) < prefixSum (j + 2) - cutoff
  exact reflected_next_lt (short_stage (j + 2) (by omega)) (by omega)

end A343017


namespace A343017

inductive Update where
  | baseline | middle | earlier

def step {R : Type*} [Add R] (mode : Update) (v : Fin 6 → R) : Fin 6 → R :=
  ![match mode with
    | .baseline => v 0 + v 1 + v 3 + v 4 + v 5
    | .middle => v 0 + v 2 + v 3 + v 4 + v 5
    | .earlier => v 0 + v 1 + v 3 + v 5,
    v 0, v 1, v 2, v 3, v 4 + v 5]

def growthBase : ℚ := 1863 / 1000

def comparisonVector : Fin 6 → ℚ :=
  ![1, growthBase⁻¹, (growthBase ^ 2)⁻¹, (growthBase ^ 3)⁻¹,
    (growthBase ^ 4)⁻¹, (growthBase ^ 4 * (growthBase - 1))⁻¹]

def baseSteps {R : Type*} [Add R] (k : ℕ) (v : Fin 6 → R) : Fin 6 → R :=
  (step .baseline)^[k] v

theorem certificate_middle :
    ∀ i, baseSteps 7 (step .middle comparisonVector) i ≤ growthBase ^ 8 * comparisonVector i := by
  decide +kernel

theorem certificate_earlier :
    ∀ i, baseSteps 5 (step .earlier (baseSteps 2 comparisonVector)) i ≤
      growthBase ^ 8 * comparisonVector i := by
  decide +kernel

theorem comparison_pos : ∀ i, 0 < comparisonVector i := by
  decide +kernel

theorem step_mono (mode : Update) {u v : Fin 6 → ℝ} (h : u ≤ v) :
    step mode u ≤ step mode v := by
  intro i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  cases mode <;> fin_cases i <;> simp [step] <;> linarith

theorem baseSteps_mono (k : ℕ) {u v : Fin 6 → ℝ} (h : u ≤ v) :
    baseSteps k u ≤ baseSteps k v :=
  (show Monotone (step .baseline : (Fin 6 → ℝ) → Fin 6 → ℝ) from
    fun _ _ huv => step_mono _ huv).iterate k h

theorem step_scale (mode : Update) (c : ℝ) (v : Fin 6 → ℝ) :
    step mode (fun i => c * v i) = fun i => c * step mode v i := by
  funext i
  cases mode <;> fin_cases i <;> simp [step] <;> ring

theorem step_cast (mode : Update) (v : Fin 6 → ℚ) :
    step mode (fun i => (v i : ℝ)) = fun i => (step (R := ℚ) mode v i : ℝ) := by
  funext i
  cases mode <;> fin_cases i <;> simp [step]

theorem baseSteps_succ {R : Type*} [Add R] (k : ℕ) (v : Fin 6 → R) :
    baseSteps (k + 1) v = step .baseline (baseSteps k v) := by
  simp [baseSteps, Function.iterate_succ_apply']

theorem baseSteps_scale (k : ℕ) (c : ℝ) (v : Fin 6 → ℝ) :
    baseSteps k (fun i => c * v i) = fun i => c * baseSteps k v i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [baseSteps_succ, ih, step_scale]; simp only [baseSteps_succ]

theorem baseSteps_cast (k : ℕ) (v : Fin 6 → ℚ) :
    baseSteps k (fun i => (v i : ℝ)) = fun i => (baseSteps (R := ℚ) k v i : ℝ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [baseSteps_succ, ih, step_cast]; simp only [baseSteps_succ]

open OMA.S_oeis_a343017

noncomputable def stateNat (n : ℕ) : Fin 6 → ℕ :=
  ![a (n + 5), a (n + 4), a (n + 3), a (n + 2), a (n + 1), prefixSum n]

noncomputable def state (n : ℕ) (i : Fin 6) : ℝ := stateNat n i

theorem state_next (mode : Update) {n : ℕ}
    (h : state (n + 1) 0 ≤ step mode (state n) 0) :
    state (n + 1) ≤ step mode (state n) := by
  intro i
  fin_cases i
  · exact h
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · change (prefixSum (n + 1) : ℝ) ≤ (a (n + 1) : ℝ) + prefixSum n
    rw [prefixSum_succ, Nat.cast_add, add_comm]

theorem state_baseline (n : ℕ) (hn : 1 ≤ n) :
    state (n + 1) ≤ step .baseline (state n) := by
  apply state_next
  have h := baseline_update (n + 5) (by omega)
  simp only [show n + 5 - 2 = n + 3 by omega] at h
  change (a (n + 6) : ℝ) ≤ (a (n + 5) : ℝ) + a (n + 4) +
    a (n + 2) + a (n + 1) + prefixSum n
  rw [prefixSum_succ (n + 4), prefixSum_succ (n + 3), prefixSum_succ (n + 2),
    prefixSum_succ (n + 1), prefixSum_succ n] at h
  norm_num only [Nat.add_assoc] at h
  exact_mod_cast (show a (n + 6) ≤ a (n + 5) + a (n + 4) +
    a (n + 2) + a (n + 1) + prefixSum n by omega)

theorem state_middle (n : ℕ) (hn : 2 ≤ n) (hmid : 2 ≤ (middleGaps (n + 5)).card) :
    state (n + 1) ≤ step .middle (state n) := by
  apply state_next
  have h := improved_update_of_middle (by omega : 6 ≤ n + 5) hmid
  simp only [show n + 5 - 1 = n + 4 by omega] at h
  change (a (n + 6) : ℝ) ≤ (a (n + 5) : ℝ) + a (n + 3) +
    a (n + 2) + a (n + 1) + prefixSum n
  rw [prefixSum_succ (n + 4), prefixSum_succ (n + 3), prefixSum_succ (n + 2),
    prefixSum_succ (n + 1), prefixSum_succ n] at h
  norm_num only [Nat.add_assoc] at h
  exact_mod_cast (show a (n + 6) ≤ a (n + 5) + a (n + 3) +
    a (n + 2) + a (n + 1) + prefixSum n by omega)

theorem state_earlier (n : ℕ) (hn : 2 ≤ n) (hmid : (middleGaps (n + 5)).card ≤ 1) :
    state (n + 3) ≤ step .earlier (state (n + 2)) := by
  apply state_next
  have h := improved_update_of_earlier (by omega : 7 ≤ n + 5) hmid
  simp only [show n + 5 - 2 = n + 3 by omega] at h
  change (a (n + 8) : ℝ) ≤ (a (n + 7) : ℝ) + a (n + 6) +
    a (n + 4) + prefixSum (n + 2)
  rw [prefixSum_succ (n + 6), prefixSum_succ (n + 5), prefixSum_succ (n + 4),
    prefixSum_succ (n + 3), prefixSum_succ (n + 2)] at h
  norm_num only [Nat.add_assoc] at h
  exact_mod_cast (show a (n + 8) ≤ a (n + 7) + a (n + 6) +
    a (n + 4) + prefixSum (n + 2) by omega)

theorem state_baseSteps (n k : ℕ) (hn : 1 ≤ n) :
    state (n + k) ≤ baseSteps k (state n) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [baseSteps_succ]
    exact (state_baseline (n + k) (by omega)).trans (step_mono _ ih)

noncomputable def baseReal : ℝ := growthBase

noncomputable def realComparison (i : Fin 6) : ℝ := comparisonVector i

theorem real_certificate_middle :
    baseSteps 7 (step .middle realComparison) ≤
      fun i => baseReal ^ 8 * realComparison i := by
  unfold realComparison baseReal
  rw [step_cast, baseSteps_cast]
  intro i
  dsimp only
  exact_mod_cast certificate_middle i

theorem real_certificate_earlier :
    baseSteps 5 (step .earlier (baseSteps 2 realComparison)) ≤
      fun i => baseReal ^ 8 * realComparison i := by
  unfold realComparison baseReal
  rw [baseSteps_cast, step_cast, baseSteps_cast]
  intro i
  dsimp only
  exact_mod_cast certificate_earlier i

theorem block_bound {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 ≤ c)
    (h : state n ≤ fun i => c * realComparison i) :
    state (n + 8) ≤ fun i => (c * baseReal ^ 8) * realComparison i := by
  by_cases hm : 2 ≤ (middleGaps (n + 5)).card
  · have hs := state_baseSteps (n + 1) 7 (by omega)
    have hb := (state_middle n hn hm).trans (step_mono _ h)
    have hh := hs.trans (baseSteps_mono 7 hb)
    rw [step_scale, baseSteps_scale] at hh
    intro i
    exact (hh i).trans (by
      dsimp only
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_certificate_middle i) hc)
  · have hs := state_baseSteps (n + 3) 5 (by omega)
    have hb := (state_baseSteps n 2 (by omega)).trans (baseSteps_mono 2 h)
    have he := (state_earlier n hn (by omega : (middleGaps (n + 5)).card ≤ 1)).trans
      (step_mono _ hb)
    have hh := hs.trans (baseSteps_mono 5 he)
    rw [baseSteps_scale, step_scale, baseSteps_scale] at hh
    intro i
    exact (hh i).trans (by
      dsimp only
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_certificate_earlier i) hc)

theorem one_lt_baseReal : 1 < baseReal := by
  norm_num [baseReal, growthBase]

theorem baseReal_lt_established : baseReal < establishedBase := by
  have h5 : (223 / 100 : ℝ) < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs : (1363 / 500 : ℝ) < Real.sqrt (3 + 2 * Real.sqrt 5) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  unfold establishedBase
  norm_num [baseReal, growthBase]
  linarith

theorem realComparison_pos (i : Fin 6) : 0 < realComparison i := by
  unfold realComparison
  exact_mod_cast comparison_pos i

theorem growth_state_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ n ≥ 2,
    state n ≤ fun i => (c * baseReal ^ n) * realComparison i := by
  let ratio : Fin 10 × Fin 6 → ℝ := fun p =>
    state p.1 p.2 / (baseReal ^ (p.1 : ℕ) * realComparison p.2)
  obtain ⟨bound, hbound⟩ := (Set.finite_range ratio).bddAbove
  let c := max bound 0
  have hc : 0 ≤ c := le_max_right _ _
  have hr : 0 < baseReal := zero_lt_one.trans one_lt_baseReal
  refine ⟨c, hc, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 10
    · intro i
      have h := hbound (Set.mem_range_self ((⟨n, hsmall⟩ : Fin 10), i))
      have hratio : ratio ((⟨n, hsmall⟩ : Fin 10), i) ≤ c :=
        h.trans (le_max_left _ _)
      have hd := mul_pos (pow_pos hr n) (realComparison_pos i)
      have h' := (div_le_iff₀ hd).mp hratio
      simpa only [mul_assoc] using h'
    · let m := n - 8
      have hm : 2 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have he : m + 8 = n := by dsimp [m]; omega
      have h := block_bound hm (mul_nonneg hc (pow_nonneg hr.le m)) (ih m hmn hm)
      have hp : c * baseReal ^ m * baseReal ^ 8 = c * baseReal ^ n := by
        rw [mul_assoc, ← pow_add, he]
      rw [he, hp] at h
      exact h

theorem growth_main : ∃ r : ℝ, 1 < r ∧ r < establishedBase ∧
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => r ^ n) := by
  refine ⟨baseReal, one_lt_baseReal, baseReal_lt_established, ?_⟩
  obtain ⟨c, hc, hbound⟩ := growth_state_bound
  apply Asymptotics.IsBigO.of_bound c
  filter_upwards [Filter.eventually_ge_atTop (7 : ℕ)] with n hn
  have hm : 2 ≤ n - 5 := by omega
  have he : n - 5 + 5 = n := by omega
  have h := hbound (n - 5) hm 0
  change (a (n - 5 + 5) : ℝ) ≤ (c * baseReal ^ (n - 5)) * realComparison 0 at h
  rw [he, show realComparison 0 = 1 by norm_num [realComparison, comparisonVector], mul_one] at h
  have ha0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
  have hr0 : 0 ≤ baseReal ^ n := pow_nonneg (zero_le_one.trans one_lt_baseReal.le) _
  simp only [Real.norm_eq_abs, abs_of_nonneg ha0, abs_of_nonneg hr0]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one_lt_baseReal.le (Nat.sub_le _ _)) hc)

end A343017

theorem OMA.solution : type_of% @OMA.S_oeis_a343017.main :=
  A343017.growth_main
