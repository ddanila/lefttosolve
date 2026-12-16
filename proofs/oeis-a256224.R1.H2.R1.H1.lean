import OMAReductions.R_oeis_a256224_R1_H2_R1

/-!
Adapted from @markgoho, PR #198057, blob 4fbe2464e698f6256f0175dc3826b2109b2285bb.
The replay now tracks the final head and covers the jump to 679.
The index agrees with https://oeis.org/A256224/b256224.txt.
-/

open OMA.S_oeis_a256224 OMA.R_oeis_a256224_R1

namespace OMA.A256224

def ppMask : ℕ := 666260128418870628750657962362094242190097237617605735008066276575639200578962730829111611975121250632664238074863948276669240829833503388460789593501317061956887118093928963109951835604929057565503597500

theorem pp_ok : ∀ g < 680, (ppMask.testBit g = true ↔ IsPrimePow g) := by
  decide +kernel

def pred (x y used m : ℕ) : Bool :=
  !used.testBit m && ppMask.testBit (Nat.gcd y m) && (Nat.gcd x m == 1)

def first (x y used : ℕ) : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, fuel + 1 => if pred x y used m then m else first x y used (m + 1) fuel

theorem first_min (x y used : ℕ) : ∀ fuel m j, m ≤ j → j < first x y used m fuel →
    pred x y used j = false := by
  intro fuel
  induction fuel with
  | zero => intro m j h1 h2; simp only [first] at h2; omega
  | succ fuel ih =>
    intro m j h1 h2
    simp only [first] at h2
    by_cases hp : pred x y used m = true
    · rw [if_pos hp] at h2; omega
    · rw [if_neg hp] at h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · simpa using hp
      · exact ih (m + 1) j hlt h2

def chk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, _, _ => x == 101
  | n + 1, x, y, used =>
    (fun v => decide (0 < y) && decide (y < 680) && pred x y used v &&
      chk n v x (used ||| 2 ^ v)) (first x y used 0 680)

theorem pred_iff (k x y used m : ℕ) (hx : x = (f k).getD 0 0) (hy : y = (f k).getD 1 0)
    (hy0 : 0 < y) (hy1 : y < 680) (hused : ∀ m, used.testBit m = true ↔ m ∈ f k) :
    pred x y used m = true ↔ m ∈ {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1} := by
  have hg : Nat.gcd y m < 680 := lt_of_le_of_lt (Nat.gcd_le_left m hy0) hy1
  have hpp := pp_ok _ hg
  have hu := hused m
  subst hx
  subst hy
  simp only [pred, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun hm => ?_, hpp.mp h2, h3⟩
    rw [hu.mpr hm] at h1
    exact Bool.noConfusion h1
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, hpp.mpr h2⟩, h3⟩
    by_contra hc
    exact h1 (hu.mp (by simpa using hc))

theorem sound : ∀ n k x y used, x = (f k).getD 0 0 → y = (f k).getD 1 0 →
    (∀ m, used.testBit m = true ↔ m ∈ f k) → chk n x y used = true →
    (f (k + n)).getD 0 0 = 101 := by
  intro n
  induction n with
  | zero =>
    intro k x y used hx _ _ h
    simpa only [chk, beq_iff_eq, hx, Nat.add_zero] using h
  | succ n ih =>
    intro k x y used hx hy hused h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hy0, hy1⟩, hp⟩, hrest⟩ := h
    have hv := (pred_iff k x y used _ hx hy hy0 hy1 hused).mp hp
    have hs : sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} = first x y used 0 680 := by
      apply le_antisymm (Nat.sInf_le hv)
      by_contra hlt
      have hmem := Nat.sInf_mem (⟨_, hv⟩ : Set.Nonempty _)
      have hf := first_min x y used 680 0 _ (Nat.zero_le _) (not_le.mp hlt)
      rw [(pred_iff k x y used _ hx hy hy0 hy1 hused).mpr hmem] at hf
      exact Bool.noConfusion hf
    have hfs : f (k + 1) = first x y used 0 680 :: f k := by rw [f_succ, hs]
    have := ih (k + 1) (first x y used 0 680) x (used ||| 2 ^ first x y used 0 680)
      (by rw [hfs]; rfl) (by rw [hfs, hx]; rfl)
      (by
        intro j
        rw [hfs, Nat.testBit_or, Bool.or_eq_true, hused j, Nat.testBit_two_pow,
          decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl h.symm
        · rintro (h | h)
          · exact Or.inr h.symm
          · exact Or.inl h)
      hrest
    rwa [show k + (n + 1) = k + 1 + n by omega]

theorem used0 : ∀ m, (14 : ℕ).testBit m = true ↔ m ∈ f 0 := by
  intro m
  rw [show f 0 = [3, 2, 1] from rfl]
  rcases Nat.lt_or_ge m 4 with h | h
  · interval_cases m <;> decide
  · have hlt : 14 < 2 ^ m := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.testBit_eq_false_of_lt hlt]
    simp
    omega

theorem run : chk 205 3 2 14 = true := by decide +kernel

end OMA.A256224


theorem OMA.A256224.index208 : a 208 = 101 := by
  have hh : (f 205).getD 0 0 = 101 :=
    sound 205 0 3 2 14 rfl rfl used0 run
  have hl : (f 205).length = 208 := (inv 205).2.2.2.1
  rw [a_eq 208 208 le_rfl, rev_getD_le 205 208 207 (by decide) (by decide),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, hl]; decide),
    List.getElem_reverse]
  rw [List.getD_eq_getElem _ _ (by omega)] at hh
  simpa only [hl] using hh

theorem OMA.solution : OMA.R_oeis_a256224_R1_H2_R1.H1 := by
  rintro m _ rfl
  exact ⟨208, by decide, A256224.index208⟩
