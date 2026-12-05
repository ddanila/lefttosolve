import Mathlib

open scoped BigOperators

namespace AlgebraicSimplex.Prism

/-- The mass assigned to the lower endpoint in a barycentric interval `[a,b]`. -/
def lower (t a b : ℝ) : ℝ := min t b - min t a

/-- The complementary mass assigned to the upper endpoint. -/
def upper (t a b : ℝ) : ℝ := max t b - max t a

theorem lower_nonneg {t a b : ℝ} (h : a ≤ b) : 0 ≤ lower t a b :=
  sub_nonneg.mpr (min_le_min_left t h)

theorem upper_nonneg {t a b : ℝ} (h : a ≤ b) : 0 ≤ upper t a b :=
  sub_nonneg.mpr (max_le_max_left t h)

theorem lower_add_upper (t a b : ℝ) : lower t a b + upper t a b = b - a := by
  unfold lower upper
  linarith [min_add_max t a, min_add_max t b]

theorem lower_join (t a b c : ℝ) : lower t a b + lower t b c = lower t a c := by
  unfold lower
  ring

theorem upper_join (t a b c : ℝ) : upper t a b + upper t b c = upper t a c := by
  unfold upper
  ring

@[simp] theorem sum_lower (t : ℝ) (s : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, lower t (s i) (s (i + 1)) = lower t (s 0) (s n) := by
  induction n with
  | zero => simp [lower]
  | succ n ih => rw [Finset.sum_range_succ, ih, lower_join]

@[simp] theorem sum_upper (t : ℝ) (s : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, upper t (s i) (s (i + 1)) = upper t (s 0) (s n) := by
  induction n with
  | zero => simp [upper]
  | succ n ih => rw [Finset.sum_range_succ, ih, upper_join]

/-- Positive upper mass cannot occur before a later interval with positive lower mass. -/
theorem separated {t a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    upper t a b = 0 ∨ lower t c d = 0 := by
  by_cases hb : b ≤ t
  · exact Or.inl (by simp [upper, max_eq_left hb, max_eq_left (hab.trans hb)])
  · have hc : t ≤ c := (le_of_not_ge hb).trans hbc
    exact Or.inr (by simp [lower, min_eq_left hc, min_eq_left (hc.trans hcd)])

theorem continuous_lower : Continuous (fun x : ℝ × ℝ × ℝ => lower x.1 x.2.1 x.2.2) :=
  (continuous_fst.min continuous_snd.snd).sub (continuous_fst.min continuous_snd.fst)

theorem continuous_upper : Continuous (fun x : ℝ × ℝ × ℝ => upper x.1 x.2.1 x.2.2) :=
  (continuous_fst.max continuous_snd.snd).sub (continuous_fst.max continuous_snd.fst)

/-- Cumulative weights give consecutive intervals for the ordered vertices. -/
def cumulativeWeight (w : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, w j

theorem cumulativeWeight_mono {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) : Monotone (cumulativeWeight w) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [cumulativeWeight, Finset.sum_range_succ, le_add_iff_nonneg_right, hw]

theorem split_mass (w : ℕ → ℝ) (t : ℝ) (i : ℕ) :
    lower t (cumulativeWeight w i) (cumulativeWeight w (i + 1)) + upper t (cumulativeWeight w i) (cumulativeWeight w (i + 1)) = w i := by
  rw [lower_add_upper]
  simp [cumulativeWeight, Finset.sum_range_succ]

theorem split_marginals {w : ℕ → ℝ} {n : ℕ} (hw : cumulativeWeight w n = 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∑ i ∈ Finset.range n, lower t (cumulativeWeight w i) (cumulativeWeight w (i + 1))) = t ∧
    (∑ i ∈ Finset.range n, upper t (cumulativeWeight w i) (cumulativeWeight w (i + 1))) = 1 - t := by
  rw [sum_lower, sum_upper, hw]
  simp [cumulativeWeight, lower, upper, min_eq_left ht₁, min_eq_right ht₀,
    max_eq_right ht₁, max_eq_left ht₀]

theorem split_support {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {t : ℝ} {i j : ℕ} (h : i < j) :
    upper t (cumulativeWeight w i) (cumulativeWeight w (i + 1)) = 0 ∨
    lower t (cumulativeWeight w j) (cumulativeWeight w (j + 1)) = 0 :=
  separated (cumulativeWeight_mono hw (Nat.le_succ i)) (cumulativeWeight_mono hw h)
    (cumulativeWeight_mono hw (Nat.le_succ j))

/-- Extend finite barycentric weights by zero for the cumulative sums. -/
def extendWeights {n : ℕ} (w : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then w ⟨i, h⟩ else 0

def prismWeight {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (v : Fin n × Fin 2) : ℝ :=
  let a := cumulativeWeight (extendWeights w) v.1.val
  let b := cumulativeWeight (extendWeights w) (v.1.val + 1)
  if v.2 = 0 then lower t a b else upper t a b

theorem extendWeights_nonneg {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : ℕ) : 0 ≤ extendWeights w i := by
  unfold extendWeights
  split
  · exact hw _
  · exact le_rfl

theorem prismWeight_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (t : ℝ) (v : Fin n × Fin 2) : 0 ≤ prismWeight w t v := by
  have h := cumulativeWeight_mono (extendWeights_nonneg hw) (Nat.le_succ v.1.val)
  unfold prismWeight
  split
  · exact lower_nonneg h
  · exact upper_nonneg h

theorem sum_prismWeight_row {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    ∑ j : Fin 2, prismWeight w t (i, j) = w i := by
  rw [Fin.sum_univ_two]
  simpa [prismWeight, extendWeights, i.isLt] using split_mass (extendWeights w) t i.val

def prismWeights {n : ℕ} (x : stdSimplex ℝ (Fin n) × unitInterval) :
    stdSimplex ℝ (Fin n × Fin 2) :=
  ⟨prismWeight x.1.val x.2.val, fun v => prismWeight_nonneg x.1.property.1 _ v, by
    rw [Fintype.sum_prod_type]
    simp only [sum_prismWeight_row]
    exact x.1.property.2⟩

theorem continuous_prismWeights (n : ℕ) :
    Continuous (prismWeights (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  have hg (i : ℕ) :
      Continuous (fun x : stdSimplex ℝ (Fin n) × unitInterval => extendWeights x.1.val i) := by
    by_cases h : i < n
    · simp only [extendWeights, dif_pos h]
      exact
        (continuous_apply (⟨i, h⟩ : Fin n)).comp (continuous_subtype_val.comp continuous_fst)
    · simp [extendWeights, h, continuous_const]
  have hc (i : ℕ) :
      Continuous (fun x : stdSimplex ℝ (Fin n) × unitInterval =>
        cumulativeWeight (extendWeights x.1.val) i) :=
    continuous_finsetSum _ (fun j _ => hg j)
  have ht : Continuous (fun x : stdSimplex ℝ (Fin n) × unitInterval => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  change Continuous (fun x : stdSimplex ℝ (Fin n) × unitInterval => prismWeight x.1.val x.2.val v)
  by_cases hv : v.2 = 0
  · simpa [prismWeight, hv, Function.comp_def] using
      continuous_lower.comp (ht.prodMk ((hc v.1.val).prodMk (hc (v.1.val + 1))))
  · simpa [prismWeight, hv, Function.comp_def] using
      continuous_upper.comp (ht.prodMk ((hc v.1.val).prodMk (hc (v.1.val + 1))))

theorem prismWeight_chain {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} {a b : Fin n × Fin 2} (ha : prismWeight w t a ≠ 0) (hb : prismWeight w t b ≠ 0) :
    a ≤ b ∨ b ≤ a := by
  have ordered (a b : Fin n × Fin 2) (hab : a.1 ≤ b.1)
      (ha : prismWeight w t a ≠ 0) (hb : prismWeight w t b ≠ 0) : a ≤ b ∨ b ≤ a := by
    by_cases h : a.2 ≤ b.2
    · exact Or.inl ⟨hab, h⟩
    by_cases he : a.1 = b.1
    · exact Or.inr ⟨he.ge, le_of_not_ge h⟩
    have hlt : a.1.val < b.1.val := lt_of_le_of_ne hab (fun hv => he (Fin.ext hv))
    have ha1 : a.2 ≠ 0 := by intro h0; exact h (h0 ▸ Fin.zero_le _)
    have hb0 : b.2 = 0 := by
      have hh : b.2.val < a.2.val := lt_of_not_ge h
      exact Fin.ext (by omega)
    have hs := split_support (extendWeights_nonneg hw) hlt (t := t)
    rcases hs with hs | hs
    · exact (ha (by simp [prismWeight, ha1, hs])).elim
    · exact (hb (by simp [prismWeight, hb0, hs])).elim
  rcases le_total a.1 b.1 with h | h
  · exact ordered a b h ha hb
  · exact (ordered b a h hb ha).symm

/-- Ordered support forces the lower cumulative weights to be clipped at their total. -/
theorem cumulative_lower_eq_min {lo hi : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, 0 ≤ hi i)
    (horder : ∀ i j, i < j → hi i = 0 ∨ lo j = 0) :
    cumulativeWeight lo k =
      min (cumulativeWeight lo n) (cumulativeWeight (fun i => lo i + hi i) k) := by
  have hn := cumulativeWeight_mono hlo hkn
  have hk : cumulativeWeight lo k ≤ cumulativeWeight (fun i => lo i + hi i) k :=
    Finset.sum_le_sum (fun i _ => le_add_of_nonneg_right (hhi i))
  by_cases h : ∀ i < k, hi i = 0
  · have eq : cumulativeWeight (fun i => lo i + hi i) k = cumulativeWeight lo k := by
      apply Finset.sum_congr rfl
      intro i hi'
      simp [h i (Finset.mem_range.mp hi')]
    rw [eq, min_eq_right hn]
  · push Not at h
    obtain ⟨i, hik, hi0⟩ := h
    have eq : cumulativeWeight lo n = cumulativeWeight lo k :=
      (Finset.sum_subset (Finset.range_mono hkn) (fun j _ hjk =>
        (horder i j (hik.trans_le (Nat.le_of_not_gt (fun h => hjk (Finset.mem_range.mpr h))))).resolve_left hi0)).symm
    rw [eq, min_eq_left hk]

theorem lower_eq_of_ordered_support {lo hi : ℕ → ℝ} {n i : ℕ} (hin : i < n)
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, 0 ≤ hi j)
    (horder : ∀ j k, j < k → hi j = 0 ∨ lo k = 0) :
    lo i = lower (cumulativeWeight lo n)
      (cumulativeWeight (fun j => lo j + hi j) i)
      (cumulativeWeight (fun j => lo j + hi j) (i + 1)) := by
  unfold lower
  rw [← cumulative_lower_eq_min (Nat.succ_le_of_lt hin) hlo hhi horder,
    ← cumulative_lower_eq_min hin.le hlo hhi horder]
  simp [cumulativeWeight, Finset.sum_range_succ]

/-- Two ordered splits of the same row weights with the same lower total agree. -/
theorem ordered_split_unique {lo hi lo' hi' : ℕ → ℝ} {n i : ℕ} (hin : i < n)
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, 0 ≤ hi j)
    (hlo' : ∀ j, 0 ≤ lo' j) (hhi' : ∀ j, 0 ≤ hi' j)
    (horder : ∀ j k, j < k → hi j = 0 ∨ lo k = 0)
    (horder' : ∀ j k, j < k → hi' j = 0 ∨ lo' k = 0)
    (hrow : ∀ j, lo j + hi j = lo' j + hi' j)
    (htotal : cumulativeWeight lo n = cumulativeWeight lo' n) :
    lo i = lo' i ∧ hi i = hi' i := by
  have heq : lo i = lo' i := by
    rw [lower_eq_of_ordered_support hin hlo hhi horder,
      lower_eq_of_ordered_support hin hlo' hhi' horder', htotal]
    simp only [hrow]
  exact ⟨heq, by linarith [hrow i]⟩

noncomputable def pushWeights {m n : ℕ} (f : Fin m → Fin n) (w : Fin m → ℝ)
    (i : Fin n) : ℝ :=
  ∑ j : Fin m, if f j = i then w j else 0

theorem pushWeights_nonneg {m n : ℕ} (f : Fin m → Fin n) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin n) : 0 ≤ pushWeights f w i := by
  apply Finset.sum_nonneg
  intro j _
  split <;> simp [hw j]

@[simp] theorem sum_pushWeights {m n : ℕ} (f : Fin m → Fin n) (w : Fin m → ℝ) :
    ∑ i, pushWeights f w i = ∑ j, w j := by
  unfold pushWeights
  rw [Finset.sum_comm]
  simp

theorem pushWeights_add {m n : ℕ} (f : Fin m → Fin n) (lo hi : Fin m → ℝ) (i : Fin n) :
    pushWeights f lo i + pushWeights f hi i = pushWeights f (fun j => lo j + hi j) i := by
  unfold pushWeights
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

theorem pushWeights_nonzero {m n : ℕ} (f : Fin m → Fin n) (w : Fin m → ℝ) {i : Fin n}
    (h : pushWeights f w i ≠ 0) : ∃ j, f j = i ∧ w j ≠ 0 := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : f j = i
  · have hw : w j = 0 := by
      by_contra hw
      exact hn ⟨j, hj, hw⟩
    simp [hj, hw]
  · simp [hj]

theorem pushWeights_ordered {m n : ℕ} {f : Fin m → Fin n} (hf : Monotone f)
    {lo hi : Fin m → ℝ} (h : ∀ i j, i < j → hi i = 0 ∨ lo j = 0)
    {i j : Fin n} (hij : i < j) : pushWeights f hi i = 0 ∨ pushWeights f lo j = 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨a, ha, ha0⟩ := pushWeights_nonzero f hi hn.1
  obtain ⟨b, hb, hb0⟩ := pushWeights_nonzero f lo hn.2
  have hab : a < b := by
    by_contra hc
    have hh := hf (le_of_not_gt hc)
    rw [ha, hb] at hh
    exact (not_le_of_gt hij) hh
  exact (h a b hab).elim ha0 hb0

@[simp] theorem cumulativeWeight_extendWeights {n : ℕ} (w : Fin n → ℝ) :
    cumulativeWeight (extendWeights w) n = ∑ j, w j := by
  have h := Fin.sum_univ_eq_sum_range (extendWeights w) n
  simpa [cumulativeWeight, extendWeights] using h.symm

theorem finite_ordered_split_unique {n : ℕ} {lo hi lo' hi' : Fin n → ℝ}
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, 0 ≤ hi j)
    (hlo' : ∀ j, 0 ≤ lo' j) (hhi' : ∀ j, 0 ≤ hi' j)
    (horder : ∀ j k, j < k → hi j = 0 ∨ lo k = 0)
    (horder' : ∀ j k, j < k → hi' j = 0 ∨ lo' k = 0)
    (hrow : ∀ j, lo j + hi j = lo' j + hi' j)
    (htotal : ∑ j, lo j = ∑ j, lo' j) (i : Fin n) :
    lo i = lo' i ∧ hi i = hi' i := by
  have extend_order (a b : Fin n → ℝ) (h : ∀ j k, j < k → b j = 0 ∨ a k = 0)
      (j k : ℕ) (hjk : j < k) : extendWeights b j = 0 ∨ extendWeights a k = 0 := by
    by_cases hk : k < n
    · have hj := hjk.trans hk
      simpa [extendWeights, hj, hk] using h ⟨j, hj⟩ ⟨k, hk⟩ hjk
    · exact Or.inr (by simp [extendWeights, hk])
  have hrow' (j : ℕ) : extendWeights lo j + extendWeights hi j =
      extendWeights lo' j + extendWeights hi' j := by
    by_cases hj : j < n
    · simpa [extendWeights, hj] using hrow ⟨j, hj⟩
    · simp [extendWeights, hj]
  simpa [extendWeights, i.isLt] using
    ordered_split_unique i.isLt (extendWeights_nonneg hlo) (extendWeights_nonneg hhi)
      (extendWeights_nonneg hlo') (extendWeights_nonneg hhi')
      (extend_order lo hi horder) (extend_order lo' hi' horder')
      hrow' (by simpa using htotal)

theorem sum_prismWeight_lower {n : ℕ} {w : Fin n → ℝ} (hw : ∑ j, w j = 1)
    (t : unitInterval) : ∑ j, prismWeight w t.val (j, 0) = t.val := by
  have h := (split_marginals (n := n) (w := extendWeights w)
    (by simpa using hw) t.property.1 t.property.2).1
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa [prismWeight] using h

theorem prismWeight_ordered {n : ℕ} {w : Fin n → ℝ} {t : ℝ} (hw : ∀ i, 0 ≤ w i)
    (i j : Fin n) (hij : i < j) : prismWeight w t (i, 1) = 0 ∨ prismWeight w t (j, 0) = 0 := by
  simpa [prismWeight] using split_support (extendWeights_nonneg hw) hij (t := t)

theorem pushWeights_prismWeight {m n : ℕ} {f : Fin m → Fin n} (hf : Monotone f)
    (w : stdSimplex ℝ (Fin m)) (t : unitInterval) (i : Fin n) (j : Fin 2) :
    pushWeights f (fun k => prismWeight w.val t.val (k, j)) i =
      prismWeight (pushWeights f w.val) t.val (i, j) := by
  let lo := fun k => prismWeight w.val t.val (k, (0 : Fin 2))
  let hi := fun k => prismWeight w.val t.val (k, (1 : Fin 2))
  have hrow (k : Fin n) : pushWeights f lo k + pushWeights f hi k =
      prismWeight (pushWeights f w.val) t.val (k, 0) +
        prismWeight (pushWeights f w.val) t.val (k, 1) := by
    rw [pushWeights_add]
    have hsum {d : ℕ} (a : Fin d → ℝ) (r : Fin d) :
        prismWeight a t.val (r, 0) + prismWeight a t.val (r, 1) = a r := by
      simpa only [Fin.sum_univ_two] using sum_prismWeight_row a t.val r
    simp [lo, hi, hsum]
  have h := finite_ordered_split_unique
    (pushWeights_nonneg f (fun k => prismWeight_nonneg w.property.1 _ (k, 0)))
    (pushWeights_nonneg f (fun k => prismWeight_nonneg w.property.1 _ (k, 1)))
    (fun k => prismWeight_nonneg (pushWeights_nonneg f w.property.1) _ (k, 0))
    (fun k => prismWeight_nonneg (pushWeights_nonneg f w.property.1) _ (k, 1))
    (fun _ _ h => pushWeights_ordered hf (prismWeight_ordered w.property.1) h)
    (prismWeight_ordered (pushWeights_nonneg f w.property.1))
    hrow (by
      rw [sum_pushWeights, sum_prismWeight_lower w.property.2,
        sum_prismWeight_lower (by simpa using w.property.2)]) i
  fin_cases j
  · exact h.1
  · exact h.2

end AlgebraicSimplex.Prism
