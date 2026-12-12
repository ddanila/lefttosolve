import OMAReductions.R_mo_478719_R2

open OMA.S_mo_478719

namespace MO478719

private noncomputable def prefixStrategy {X : Type} (e : X ≃ ℕ) (l : List X) :
    Finset X := by
  classical
  exact l.toFinset.biUnion fun x => (Finset.range (e x + 1)).map e.symm.toEmbedding

private theorem mem_prefixStrategy {X : Type} (e : X ≃ ℕ) (l : List X) (y : X) :
    y ∈ prefixStrategy e l ↔ ∃ x ∈ l, e y ≤ e x := by
  classical
  simp [prefixStrategy, Finset.mem_map_equiv]

private noncomputable def below {X : Type} (e : X ≃ ℕ) (s : Finset X) (w : X → ℝ)
    (y : X) : ℝ := ∑ x ∈ s.filter (fun x => e x < e y), w x

open Classical in
private theorem prefix_win {X : Type} (e : X ≃ ℕ) (s : Finset X) (w : X → ℝ)
    (hw : ∑ x ∈ s, w x = 1) (n : ℕ) (l : List X) :
    win s w (prefixStrategy e) n l =
      1 - ∑ y ∈ s, w y * (if y ∉ prefixStrategy e l then below e s w y ^ n else 0) := by
  classical
  induction n generalizing l with
  | zero =>
    simp only [win, pow_zero]
    rw [← hw, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : y ∈ prefixStrategy e l <;> simp [h, hw]
  | succ n ih =>
    rw [win]
    simp only [ih, mul_sub, mul_one, Finset.sum_sub_distrib, hw]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have hcons (x : X) : y ∉ prefixStrategy e (x :: l) ↔
        e x < e y ∧ y ∉ prefixStrategy e l := by
      simp only [mem_prefixStrategy, List.mem_cons, exists_eq_or_imp, not_or, not_le]
    by_cases hy : y ∉ prefixStrategy e l
    · simp only [hcons, hy]
      calc
        _ = ∑ x ∈ s.filter (fun x => e x < e y),
              w x * (w y * below e s w y ^ n) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          split <;> simp_all
        _ = _ := by
          rw [← Finset.sum_mul, pow_succ]
          change below e s w y * (w y * below e s w y ^ n) = _
          simp only [not_false_eq_true, if_true]
          ring
    · simp [hcons, hy]

private theorem weighted_pow_step (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a ^ (n + 1) + (n + 1 : ℝ) * b * a ^ n ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a + b)]
    calc
      _ = (a ^ (n + 1) + (n + 1 : ℝ) * b * a ^ n) * (a + b) -
          (n + 1 : ℝ) * b ^ 2 * a ^ n := by
        push_cast
        rw [show a ^ (n + 1 + 1) = a ^ (n + 1) * a from pow_succ a (n + 1),
          pow_succ a n]
        ring
      _ ≤ (a ^ (n + 1) + (n + 1 : ℝ) * b * a ^ n) * (a + b) := by
        apply sub_le_self
        positivity
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)

private theorem below_weight_bound {X : Type} (e : X ≃ ℕ) (s : Finset X)
    (w : X → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (n : ℕ) :
    (n + 1 : ℝ) * (∑ y ∈ s, w y * below e s w y ^ n) ≤
      (∑ y ∈ s, w y) ^ (n + 1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image s e h
      let t := s.erase z
      have hts : t ⊂ s := Finset.erase_ssubset hz
      have hte : insert z t = s := Finset.insert_erase hz
      have hzt : z ∉ t := Finset.notMem_erase _ _
      have ht (x : X) (hx : x ∈ t) : x ∈ s := Finset.mem_of_mem_erase hx
      have hzlt (x : X) (hx : x ∈ t) : e x < e z :=
        lt_of_le_of_ne (hzmax x (ht x hx)) (fun he => (Finset.ne_of_mem_erase hx) (e.injective he))
      have hbelow (y : X) (hy : y ∈ t) : below e s w y = below e t w y := by
        conv_lhs => rw [← hte]
        simp [below, Finset.filter_insert, not_lt_of_ge (hzmax y (ht y hy))]
      have hzbelow : below e s w z = ∑ x ∈ t, w x := by
        conv_lhs => rw [← hte]
        simp only [below, Finset.filter_insert, lt_self_iff_false, if_false]
        rw [Finset.filter_true_of_mem hzlt]
      have hsum : (∑ y ∈ s, w y * below e s w y ^ n) =
          w z * (∑ x ∈ t, w x) ^ n + ∑ y ∈ t, w y * below e t w y ^ n := by
        conv_lhs => rw [← hte, Finset.sum_insert hzt]
        rw [hte, hzbelow]
        congr 1
        exact Finset.sum_congr rfl fun y hy => by rw [hbelow y hy]
      have htotal : (∑ y ∈ s, w y) = (∑ y ∈ t, w y) + w z := by
        rw [← hte, Finset.sum_insert hzt, add_comm]
      rw [hsum, htotal, mul_add]
      apply le_trans
        (add_le_add_right (ih t hts fun x hx => hw x (ht x hx)) _)
      rw [add_comm, ← mul_assoc]
      exact weighted_pow_step _ _ (Finset.sum_nonneg fun x hx => hw x (ht x hx)) (hw z hz) n
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp

/-- On a countably infinite domain, predicting the enumeration prefix through
the largest observation guarantees success probability at least n/(n+1). -/
theorem countable_prefix_lower {X : Type} (e : X ≃ ℕ) (n : ℕ) :
    ((n : ℝ) / (n + 1)) ∈ guarantees X n := by
  classical
  refine ⟨prefixStrategy e, fun s w hw htotal => ?_⟩
  have hb := below_weight_bound e s w hw n
  rw [htotal, one_pow] at hb
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm := (le_div_iff₀' hpos).mpr hb
  rw [prefix_win e s w htotal]
  simp only [prefixStrategy, List.toFinset_nil, Finset.biUnion_empty, Finset.notMem_empty]
  calc
    _ = 1 - 1 / ((n : ℝ) + 1) := by field_simp [hpos.ne']; ring
    _ ≤ _ := sub_le_sub_left hm _

private theorem sparse_prefix_support {X : Type} (e : X ≃ ℕ)
    (g : List X → Finset X) (n m : ℕ) :
    ∃ s : Finset X, s.card = m ∧ ∀ l : List X, l.length ≤ n →
      (∀ x ∈ l, x ∈ s) → ∀ y ∈ s, y ∈ g l → y ∈ prefixStrategy e l := by
  classical
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, hgood⟩ := ih
    let forbidden := (Finset.range (n + 1)).biUnion fun k =>
      (Finset.univ : Finset (Fin k → ↥s)).biUnion fun f =>
        g (List.ofFn fun i => (f i).val)
    let cutoff := (s ∪ forbidden).sup e
    let a := e.symm (cutoff + 1)
    have ha_rank : e a = cutoff + 1 := e.apply_symm_apply _
    have hfresh : a ∉ s ∪ forbidden := by
      intro h
      have hh : e a ≤ cutoff := Finset.le_sup (f := e) h
      omega
    have ha : a ∉ s := fun h => hfresh (Finset.mem_union.mpr (Or.inl h))
    refine ⟨insert a s, by simp [ha, hs], ?_⟩
    intro l hl hls y hy hyg
    apply (mem_prefixStrategy e l y).mpr
    by_cases hal : a ∈ l
    · refine ⟨a, hal, ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · have hh : e y ≤ cutoff := Finset.le_sup (f := e)
          (Finset.mem_union.mpr (Or.inl hy))
        omega
    · have hls' (x : X) (hx : x ∈ l) : x ∈ s :=
        (Finset.mem_insert.mp (hls x hx)).resolve_left (fun h => hal (h ▸ hx))
      have hya : y ≠ a := by
        intro heq
        subst y
        apply hfresh
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_biUnion.mpr
        refine ⟨l.length, Finset.mem_range.mpr (by omega), ?_⟩
        apply Finset.mem_biUnion.mpr
        let f : Fin l.length → ↥s :=
          fun i => ⟨l.get i, hls' _ (List.get_mem l i)⟩
        refine ⟨f, Finset.mem_univ _, ?_⟩
        simpa [f, List.ofFn_get] using hyg
      exact (mem_prefixStrategy e l y).mp
        (hgood l hl hls' y ((Finset.mem_insert.mp hy).resolve_left hya) hyg)

private theorem win_mono_on_support {X : Type} (s : Finset X) (w : X → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (g g' : List X → Finset X)
    (n : ℕ) (l : List X)
    (h : ∀ l' : List X, l'.length ≤ n → (∀ x ∈ l', x ∈ s) →
      ∀ y ∈ s, y ∈ g (l' ++ l) → y ∈ g' (l' ++ l)) :
    win s w g n l ≤ win s w g' n l := by
  classical
  induction n generalizing l with
  | zero =>
    simp only [win]
    apply Finset.sum_le_sum
    intro y hy
    by_cases hyg : y ∈ g l
    · have hyg' : y ∈ g' l := by simpa using h [] (by simp) (by simp) y hy (by simpa using hyg)
      simp [hyg, hyg']
    · by_cases hyg' : y ∈ g' l <;> simp [hyg, hyg', hw y hy]
  | succ n ih =>
    simp only [win]
    apply Finset.sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (hw x hx)
    apply ih
    intro l' hlen hls y hy hyg
    have hlen' : (l' ++ [x]).length ≤ n + 1 := by simpa using hlen
    have hls' (z : X) (hz : z ∈ l' ++ [x]) : z ∈ s := by
      rcases List.mem_append.mp hz with hz | hz
      · exact hls z hz
      · simpa using (List.mem_singleton.mp hz ▸ hx : z ∈ s)
    simpa using h (l' ++ [x]) hlen' hls' y hy (by simpa using hyg)

private theorem pow_increment_upper (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    b ^ (n + 1) - a ^ (n + 1) ≤ (n + 1 : ℝ) * (b - a) * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : a ^ (n + 1) ≤ b ^ (n + 1) := pow_le_pow_left₀ ha hab _
    have hb : 0 ≤ b := ha.trans hab
    calc
      _ = b * (b ^ (n + 1) - a ^ (n + 1)) + (b - a) * a ^ (n + 1) := by
        rw [pow_succ b (n + 1), pow_succ a (n + 1)]
        ring
      _ ≤ b * ((n + 1 : ℝ) * (b - a) * b ^ n) + (b - a) * b ^ (n + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hb)
          (mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hab))
      _ = _ := by push_cast; simp only [pow_succ b n]; ring

private theorem left_sum_bound {X : Type} (e : X ≃ ℕ) (s : Finset X)
    (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (max ((∑ _y ∈ s, c) - c) 0) ^ (n + 1) ≤
      (n + 1 : ℝ) * ∑ y ∈ s, c * below e s (fun _ => c) y ^ n := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image s e h
      let t := s.erase z
      have hte : insert z t = s := Finset.insert_erase hz
      have hzt : z ∉ t := Finset.notMem_erase _ _
      have ht (x : X) (hx : x ∈ t) : x ∈ s := Finset.mem_of_mem_erase hx
      have hzlt (x : X) (hx : x ∈ t) : e x < e z :=
        lt_of_le_of_ne (hzmax x (ht x hx)) (fun he => (Finset.ne_of_mem_erase hx) (e.injective he))
      have hsum : (∑ y ∈ s, c * below e s (fun _ => c) y ^ n) =
          c * (∑ _x ∈ t, c) ^ n + ∑ y ∈ t, c * below e t (fun _ => c) y ^ n := by
        conv_lhs => rw [← hte, Finset.sum_insert hzt]
        simp only [below, Finset.filter_insert, lt_self_iff_false, if_false]
        rw [Finset.filter_true_of_mem hzlt]
        congr 1
        exact Finset.sum_congr rfl fun y hy => by
          simp [not_lt_of_ge (hzmax y (ht y hy))]
      have htotal : (∑ _y ∈ s, c) = c + ∑ _y ∈ t, c := by
        rw [← hte, Finset.sum_insert hzt]
      let b := ∑ _y ∈ t, c
      let a := max (b - c) 0
      have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => hc
      have ha : 0 ≤ a := le_max_right _ _
      have hab : a ≤ b := max_le (sub_le_self _ hc) hb
      have hd : b - a ≤ c := by
        have := le_max_left (b - c) 0
        linarith
      have hpow := pow_increment_upper a b ha hab n
      have hstep : b ^ (n + 1) - a ^ (n + 1) ≤ (n + 1 : ℝ) * c * b ^ n := by
        exact hpow.trans (by gcongr)
      have hind := ih t (Finset.erase_ssubset hz)
      change a ^ (n + 1) ≤ _ at hind
      rw [hsum, htotal, add_sub_cancel_left, max_eq_left hb, mul_add, ← mul_assoc]
      linarith only [hstep, hind]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [hc]

private theorem prefix_upper {X : Type} (e : X ≃ ℕ) (n : ℕ) :
    ((n : ℝ) / (n + 1)) ∈ upperBounds (guarantees X n) := by
  classical
  intro p hp
  rcases hp with ⟨g, hg⟩
  by_contra! hlarge
  let d := p - (n : ℝ) / (n + 1)
  have hd : 0 < d := sub_pos.mpr hlarge
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (1 / d))
  have hmone : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hmpos : (0 : ℝ) < m := by linarith
  let c : ℝ := 1 / m
  have hc : 0 ≤ c := by positivity
  have hcone : c ≤ 1 := (div_le_iff₀ hmpos).mpr (by linarith)
  have hcd : c < d := (div_lt_iff₀ hmpos).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hm))
  obtain ⟨s, hs, hsparse⟩ := sparse_prefix_support e g n m
  have htotal : (∑ _x ∈ s, c) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hs, c]
    field_simp [hmpos.ne']
  have hcompare := win_mono_on_support s (fun _ => c) (fun _ _ => hc) g
    (prefixStrategy e) n [] (by simpa using hsparse)
  have hshift := left_sum_bound e s c hc n
  rw [htotal, max_eq_left (sub_nonneg.mpr hcone)] at hshift
  have hdiff := pow_increment_upper (1 - c) 1 (sub_nonneg.mpr hcone)
    (sub_le_self _ hc) n
  simp only [one_pow, mul_one, sub_sub_cancel] at hdiff
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfailure : 1 / ((n : ℝ) + 1) - c ≤
      ∑ y ∈ s, c * below e s (fun _ => c) y ^ n := by
    have hmul : 1 - ((n : ℝ) + 1) * c ≤
        ((n : ℝ) + 1) * ∑ y ∈ s, c * below e s (fun _ => c) y ^ n := by
      linarith only [hdiff, hshift]
    have heq : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) - c) =
        1 - ((n : ℝ) + 1) * c := by field_simp [hn.ne']
    exact le_of_mul_le_mul_left (heq.trans_le hmul) hn
  have hpwin := (hg s (fun _ => c) (fun _ _ => hc) htotal).trans hcompare
  rw [prefix_win e s (fun _ => c) htotal] at hpwin
  simp only [prefixStrategy, List.toFinset_nil, Finset.biUnion_empty, Finset.notMem_empty, not_false_eq_true, if_true] at hpwin
  have hidentity : (n : ℝ) / (n + 1) = 1 - 1 / ((n : ℝ) + 1) := by
    field_simp [hn.ne']
    ring
  dsimp [d] at hcd
  linarith only [hpwin, hfailure, hcd, hidentity]

open scoped Cardinal in
theorem countable_sharp (n : ℕ) (X : Type) (hX : Cardinal.mk X = Cardinal.aleph 0) :
    IsLUB (guarantees X n) ((n : ℝ) / (n + 1)) := by
  have hmk : Cardinal.mk X = Cardinal.mk ℕ := by
    simpa only [Cardinal.mk_nat, Nat.cast_zero, Cardinal.aleph_zero] using hX
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  exact ⟨prefix_upper e n, fun _ hub => hub (countable_prefix_lower e n)⟩

end MO478719

theorem OMA.solution : OMA.R_mo_478719_R2.H2 :=
  fun n X _ hX => MO478719.countable_sharp n X hX
