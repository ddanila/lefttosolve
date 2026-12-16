import OMAReductions.R_oeis_a095259_R1

/-! A growth constraint on adjacent terms of A095258.
Based on the paired-growth idea in @wzwzwz9394's A095259 desk note.
The local greedy lemma below is from the merged reduction #138782. -/
namespace DivisorOverlap
open Finset OMA.S_oeis_a095259 OMA.R_oeis_a095259_R1

private theorem greedy (index : ℕ) :
    0 < a095258 (index+1) ∧ a095258 (index+1) ∉ prefixA095258 index ∧
    a095258 (index+1) ∣ 2 + (prefixA095258 index).sum ∧
    ∀ value : ℕ, 0 < value → value ∉ prefixA095258 index → value ∣ 2 + (prefixA095258 index).sum →
      a095258 (index+1) ≤ value := by
  cases index with
  | zero => simp [a095258, prefixA095258]; exact fun _ positive _ => positive
  | succ index =>
    let previous := prefixA095258 (index+1)
    let choices : Set ℕ := {value | 1 ≤ value ∧ value ∉ previous ∧ value ∣ 2 + previous.sum}
    have existsChoice : choices.Nonempty := by
      refine ⟨2+previous.sum, by omega, ?_, dvd_rfl⟩
      intro member
      have := List.le_sum_of_mem member
      omega
    have selected : a095258 (index+1+1) = sInf choices := by simp [a095258, prefixA095258, choices, previous]
    rw [selected]
    obtain ⟨positive, fresh, divides⟩ := Nat.sInf_mem existsChoice
    exact ⟨positive, fresh, divides, fun value pos unused divisor => Nat.sInf_le ⟨pos, unused, divisor⟩⟩

noncomputable def d (i : ℕ) := a095258 (i+1)
noncomputable def T (i : ℕ) := 2 + (prefixA095258 i).sum

lemma inj : Function.Injective d := by
  intro i j h
  have e := congrArg a h
  unfold d at e
  rw [inverse_on_terms, inverse_on_terms] at e
  omega

lemma step (i : ℕ) : T (i+1) = T i + d i := by
  simp [T, d, prefix_snoc, add_assoc]

lemma pos (i : ℕ) : 0 < T i := by unfold T; omega

lemma overlap (i : ℕ) :
    d (i+1) * d i ≤ Nat.gcd (d (i+1)) (d i) * T (i+1) := by
  have ha : d i ∣ T (i+1) := by rw [step]; exact dvd_add (greedy i).2.2.1 dvd_rfl
  have hb : d (i+1) ∣ T (i+1) := (greedy (i+1)).2.2.1
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (pos _) (Nat.lcm_dvd hb ha))

noncomputable def factor (n : ℕ) : ℝ := ((n : ℝ)+1) / n

lemma pack (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i) :
    (∏ i ∈ s, factor i) ≤ s.card + (1:ℝ) ∧ s.card * (s.card+1) ≤ 2 * ∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s gt ih =>
    have ha := h a (by simp)
    have hs : ∀ i ∈ s, 0 < i := fun i hi => h i (by simp [hi])
    have fresh : a ∉ s := fun ha => (gt a ha).false
    have size : s.card ≤ a-1 := by
      have sub : s ⊆ Ico 1 a := fun i hi => mem_Ico.mpr ⟨hs i hi, gt i hi⟩
      simpa using card_le_card sub
    rw [prod_insert fresh, card_insert_of_notMem fresh, sum_insert fresh]
    obtain ⟨left,right⟩ := ih hs
    constructor
    · have hreal : (s.card : ℝ)+1 ≤ a := by exact_mod_cast (show s.card+1 ≤ a by omega)
      have ar : (0:ℝ) < a := by exact_mod_cast ha
      push_cast
      refine (mul_le_mul_of_nonneg_left left (show 0 ≤ factor a by unfold factor; positivity)).trans ?_
      unfold factor
      rw [div_mul_eq_mul_div, div_le_iff₀ ar]
      nlinarith
    · nlinarith [show s.card+1 ≤ a by omega]

lemma product (s : Finset ℕ) (f : ℕ → ℕ) (hi : Set.InjOn f s)
    (hp : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, factor (f i)) ≤ s.card + (1:ℝ) := by
  have h := (pack (s.image f) (by simpa using hp)).1
  rwa [prod_image hi, card_image_of_injOn hi] at h

lemma lower (n : ℕ) : n * (n+1) ≤ 2 * T n := by
  have h := (pack ((range n).image d) (by
    simp only [mem_image, forall_exists_index, and_imp]
    rintro _ i _ rfl
    exact (greedy i).1)).2
  rw [card_image_of_injective _ inj, card_range, sum_image inj.injOn] at h
  have add : T n = 2 + ∑ i ∈ range n, d i := by
    clear h
    induction n with
    | zero => simp [T, prefixA095258]
    | succ n ih => rw [step, ih, sum_range_succ, add_assoc]
  omega

lemma ratio (i : ℕ) (large : 4 < d (i+1)) (small : Nat.gcd (d (i+1)) (d i) ≤ 2) :
    ((T (i+1) : ℝ) / T i)^2 ≤
      factor (d (i+1)-1)^2 * (if 2 ∣ d (i+1) then factor (d (i+1)/2-2) else 1) := by
  let y := d (i+1)
  have hy : (4:ℝ) < y := by exact_mod_cast large
  have ht : (0:ℝ) < T i := by exact_mod_cast pos i
  have up (g : ℕ) (hg : Nat.gcd y (d i) ≤ g) (hgy : (g:ℝ) < y) :
      (T (i+1) : ℝ) / T i ≤ y / ((y:ℝ)-g) := by
    have mul : y * d i ≤ g * T (i+1) := (overlap i).trans (Nat.mul_le_mul_right _ hg)
    have eq : (T (i+1):ℝ) = T i + (d i:ℝ) := by exact_mod_cast step i
    have bound : (y:ℝ) * d i ≤ (g:ℝ)*T (i+1) := by exact_mod_cast mul
    rw [div_le_div_iff₀ ht (sub_pos.mpr hgy)]
    nlinarith
  have f : factor (d (i+1)-1) = (y:ℝ)/(y-1:ℝ) := by
    unfold factor
    rw [Nat.cast_sub (by omega : 1 ≤ d (i+1)),Nat.cast_one,sub_add_cancel]
  rw [f]
  split_ifs with even
  · have e : factor (d (i+1)/2-2) = ((y:ℝ)-2)/(y-4:ℝ) := by
      have half : (↑(d (i+1)/2) : ℝ)*2 = y := by exact_mod_cast Nat.div_mul_cancel even
      unfold factor
      rw [Nat.cast_sub (by omega : 2 ≤ d (i+1)/2), Nat.cast_ofNat]
      rw [show (↑(d (i+1)/2) : ℝ) = y/2 by linarith]
      field_simp
      ring
    rw [e]
    have u := up 2 small (by norm_num; linarith)
    push_cast at u
    refine (pow_le_pow_left₀ (by positivity) u 2).trans ?_
    have h1 : (0:ℝ) < y-1 := by linarith
    have h2 : (0:ℝ) < y-2 := by linarith
    have h4 : (0:ℝ) < y-4 := by linarith
    rw [← mul_div_assoc, div_pow, div_pow]
    field_simp
    nlinarith [show (0:ℝ) ≤ (y:ℝ)^2 * (3*y-4) by
      exact mul_nonneg (sq_nonneg _) (by linarith)]
  · have hg : Nat.gcd y (d i) ≤ 1 := by
      by_contra! h
      have eq : Nat.gcd y (d i) = 2 := by change Nat.gcd y (d i) ≤ 2 at small; omega
      exact even (eq ▸ Nat.gcd_dvd_left y (d i))
    have u := up 1 hg (by norm_num; linarith)
    push_cast at u
    rw [mul_one]
    exact pow_le_pow_left₀ (by positivity) u 2

theorem block (k n : ℕ) (large : ∀ i, k ≤ i → 4 < d (i+1))
    (small : ∀ i < n, Nat.gcd (d (k+i+1)) (d (k+i)) ≤ 2) :
    (T (k+n):ℝ)^2 ≤ (T k:ℝ)^2 * (n+1:ℝ)^3 := by
  let y (i : ℕ) := d (k+i+1)
  have hy (i : ℕ) : 4 < y i := large _ (by omega)
  have yi {i j : ℕ} (e : y i = y j) : i = j := by
    have := inj e
    omega
  let S := (range n).filter (fun i => 2 ∣ y i)
  have p := product (range n) (fun i => y i - 1) (by
    intro i _ j _ e
    apply yi
    change y i - 1 = y j - 1 at e
    have := hy i
    have := hy j
    omega) (by intro i _; have := hy i; omega)
  rw [card_range] at p
  have q := product S (fun i => y i / 2 - 2) (by
    intro i hi j hj e
    apply yi
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    change y i / 2 - 2 = y j / 2 - 2 at e
    have := hy i
    have := hy j
    omega) (by intro i hi; have hi' := (mem_filter.mp hi).2; have := hy i; omega)
  have sub : S.card ≤ n := (card_filter_le _ _).trans (card_range n).le
  have q' := q.trans (show (S.card:ℝ)+1 ≤ n+1 by exact_mod_cast Nat.add_le_add_right sub 1)
  let r (i : ℕ) := ((T (k+i+1):ℝ) / T (k+i))^2
  have bound : (∏ i ∈ range n, r i) ≤ (n+1:ℝ)^3 := by
    refine (prod_le_prod (s := range n) (f := r) (g := fun i =>
      factor (y i - 1)^2 * (if 2 ∣ y i then factor (y i / 2 - 2) else 1))
      (fun i _ => sq_nonneg _) (fun i hi => ratio (k+i) (hy i) (small i (mem_range.mp hi)))).trans ?_
    rw [prod_mul_distrib, prod_pow, ← prod_filter, pow_succ (n+1:ℝ) 2]
    have nonneg (m : ℕ) : 0 ≤ factor m := by unfold factor; positivity
    exact mul_le_mul (pow_le_pow_left₀ (prod_nonneg fun _ _ => nonneg _) p 2)
      q' (prod_nonneg fun _ _ => nonneg _) (sq_nonneg _)
  have telescope (m : ℕ) : (T (k+m):ℝ)^2 = (T k:ℝ)^2 * ∏ i ∈ range m, r i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, ← mul_assoc, ← ih]
      have h : (0:ℝ) < T (k+m) := by exact_mod_cast pos _
      dsimp [r]
      rw [← Nat.add_assoc]
      field_simp
  rw [telescope]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)

open Filter in
theorem escape : ∃ K, ∀ i, K ≤ i → 4 < d (i+1) := by
  have h : Tendsto d atTop atTop := by
    simpa [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h.eventually (eventually_gt_atTop 4))
  exact ⟨K, fun i hi => hK (i+1) (by omega)⟩

theorem window (k : ℕ) (large : ∀ i, k ≤ i → 4 < d (i+1)) :
    ∃ i < 4 * (T k)^2 + 2, 2 < Nat.gcd (d (k+i+1)) (d (k+i)) := by
  by_contra! h
  let n := 4 * (T k)^2 + 2
  have b : T (k+n)^2 ≤ T k^2 * (n+1)^3 := by exact_mod_cast block k n large h
  have l : n*(n+1) ≤ 2*T (k+n) :=
    (Nat.mul_le_mul (by omega : n ≤ k+n) (by omega : n+1 ≤ k+n+1)).trans (lower _)
  have sq := Nat.pow_le_pow_left l 2
  have big : 4*T k^2*(n+1) < n^2 := by unfold n; nlinarith
  have strict := Nat.mul_lt_mul_of_pos_right big (show 0 < (n+1)^2 by positivity)
  nlinarith only [sq,strict,b]

theorem unbounded_indices (N : ℕ) :
    ∃ i ≥ N, 2 < Nat.gcd (a095258 (i+2)) (a095258 (i+1)) := by
  obtain ⟨K,hK⟩ := escape
  obtain ⟨i,_,hi⟩ := window (K+N) (fun j hj => hK j (by omega))
  exact ⟨K+N+i, by omega, hi⟩

def weight (r : ℕ) := if r % 3 = 0 then 3 else if r % 2 = 0 then 2 else 1

noncomputable def charge (y : ℕ) := factor (y/6-3) ^ weight (y%6)

lemma factor_pos (n : ℕ) (h : 0 < n) : 0 < factor n := by unfold factor; positivity

lemma factor_eq (n : ℕ) (h : 0 < n) : factor n = 1 + 1/(n:ℝ) := by
  unfold factor
  have hn : (0:ℝ) < n := by exact_mod_cast h
  field_simp

lemma gcd_weight (i : ℕ) (small : Nat.gcd (d (i+1)) (d i) ≤ 3) :
    Nat.gcd (d (i+1)) (d i) ≤ weight (d (i+1)%6) := by
  let y := d (i+1)
  let g := weight (y%6)
  have hdiv := Nat.gcd_dvd_left y (d i)
  have hg : Nat.gcd y (d i) ≤ g := by
    change Nat.gcd y (d i) ≤ 3 at small
    unfold g weight
    have e2 : Nat.gcd y (d i) = 2 → 2 ∣ y := fun e => e ▸ hdiv
    have e3 : Nat.gcd y (d i) = 3 → 3 ∣ y := fun e => e ▸ hdiv
    split_ifs <;> omega
  exact hg

lemma charge_step (i : ℕ) (large : 24 ≤ d (i+1))
    (small : d (i+1) * d i ≤ weight (d (i+1)%6) * T (i+1)) :
    (T (i+1):ℝ)^6 ≤ (T i:ℝ)^6 * charge (d (i+1)) := by
  let y := d (i+1)
  let g := weight (y%6)
  let z := y/6-3
  change 24 ≤ y at large
  have size : 6*(z+g) ≤ y := by unfold z g weight; split_ifs <;> omega
  have hp : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hn : 0 < z := by unfold z; omega
  have hz : (0:ℝ) < z := by exact_mod_cast hn
  have hs : 6*((z:ℝ)+g) ≤ y := by exact_mod_cast size
  have cm : (y:ℝ)*d i ≤ (g:ℝ)*T (i+1) := by
    exact_mod_cast small
  let x : ℝ := -(g:ℝ)/y
  have hx : -2 ≤ x := by unfold x; rw [le_div_iff₀ hp]; linarith
  have hx' : 0 ≤ 1+6*x := by unfold x; field_simp; linarith
  have smallstep : (T (i+1):ℝ) * (1+x) ≤ T i := by
    have eq : (T (i+1):ℝ) = T i + (d i:ℝ) := by exact_mod_cast step i
    unfold x
    field_simp
    nlinarith
  have rev : (1:ℝ) ≤ (1+x)^6 * charge y := by
    change (1:ℝ) ≤ (1+x)^6 * factor z ^ g
    rw [factor_eq z hn]
    have a := one_add_mul_le_pow hx 6
    norm_num at a
    refine le_trans ?_ (mul_le_mul a (one_add_mul_le_pow (by
      have : (0:ℝ) < 1 / z := by positivity
      linarith : (-2:ℝ) ≤ 1/z) g) (by positivity) (by positivity))
    unfold x
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) g)]
  calc
    _ ≤ (T (i+1):ℝ)^6 * ((1+x)^6 * charge y) := le_mul_of_one_le_right (by positivity) rev
    _ = ((T (i+1):ℝ)*(1+x))^6 * charge y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) smallstep _)
      (pow_nonneg (factor_pos z hn).le g)

lemma charge_bound (s : Finset ℕ) (large : ∀ y ∈ s, 24 ≤ y) :
    (∏ y ∈ s, charge y) ≤ (s.card+1:ℝ)^12 := by
  have hm : ∀ y ∈ s, y%6 ∈ range 6 := fun y _ => mem_range.mpr (by omega)
  rw [← prod_fiberwise_of_maps_to hm charge, show 12 = ∑ r ∈ range 6, weight r by decide,
    ← prod_pow_eq_pow_sum]
  apply prod_le_prod
  · intro r hr
    apply prod_nonneg
    intro y hy
    have := large y (mem_filter.mp hy).1
    exact pow_nonneg (factor_pos _ (by omega : 0 < y/6-3)).le _
  intro r hr
  let B := s.filter (fun y => y%6 = r)
  have b := product B (fun y => y/6-3) (by
    intro i hi j hj e
    obtain ⟨mi,ei⟩ := mem_filter.mp hi
    obtain ⟨mj,ej⟩ := mem_filter.mp hj
    have := large i mi
    have := large j mj
    change i/6-3 = j/6-3 at e
    omega) (by intro i hi; have := large i (mem_filter.mp hi).1; omega)
  have cap : (B.card:ℝ)+1 ≤ (s.card:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right (card_filter_le _ _) 1
  refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun y hy =>
    (factor_pos _ (by have := large y (mem_filter.mp hy).1; omega : 0 < y/6-3)).le) (b.trans cap) (weight r))
  rw [← prod_pow]
  exact le_of_eq (prod_congr rfl fun y hy => by unfold charge; rw [(mem_filter.mp hy).2])

def pad (m j : ℕ) := 24*m*(j+1)

lemma pad_large (m j : ℕ) (hm : 0 < m) : 24 ≤ pad m j := by
  unfold pad
  nlinarith

lemma padding (m n : ℕ) (hm : 0 < m) :
    (n+1:ℝ) ≤ (∏ j ∈ range n, charge (pad m j))^(4*m) := by
  have local_bound (j : ℕ) : factor (j+1) ≤ charge (pad m j)^(4*m) := by
    let z := pad m j / 6 - 3
    have hz : 0 < z := by have := pad_large m j hm; unfold z; omega
    have zp : (0:ℝ) < z := by exact_mod_cast hz
    have sz : (z:ℝ) ≤ (↑(4*m:ℕ):ℝ)*↑(j+1:ℕ) := by
      exact_mod_cast (show z ≤ 4*m*(j+1) by
        unfold z pad
        rw [show 24*m*(j+1) = 6*(4*m*(j+1)) by ring]
        omega)
    have h1 : (1:ℝ) ≤ factor z := by rw [factor_eq z hz]; simp
    have hw : 1 ≤ weight (pad m j%6) := by unfold weight; split_ifs <;> decide
    have h2 : factor z ≤ charge (pad m j) := by
      have v := pow_le_pow_right₀ h1 hw; rw [pow_one] at v; exact v
    refine le_trans ?_ (pow_le_pow_left₀ (factor_pos _ hz).le h2 (4*m))
    rw [factor_eq z hz, factor_eq (j+1) (by omega)]
    refine le_trans ?_ (one_add_mul_le_pow (by
      have : (0:ℝ) < 1 / z := by positivity
      linarith : (-2:ℝ) ≤ 1/z) (4*m))
    have hj : (0:ℝ) < ↑(j+1:ℕ) := by positivity
    gcongr
    field_simp
    rw [mul_comm]; exact sz
  have tel : (∏ j ∈ range n, factor (j+1)) = (n+1:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ih]
      unfold factor
      push_cast
      field_simp
  rw [← tel, ← prod_pow]
  exact prod_le_prod (fun j _ => (factor_pos _ (by omega : 0 < j+1)).le) (fun j _ => local_bound j)

/-- Relative growth on the steps whose overlap is too large for the
residue estimate. The effective overlap never exceeds the gcd. -/
noncomputable def excess (i : ℕ) : ℝ :=
  if d (i+1) * d i ≤ weight (d (i+1)%6) * T (i+1) then 0 else (d i:ℝ) / T i

lemma excess_nonneg (i : ℕ) : 0 ≤ excess i := by
  unfold excess
  split <;> positivity

noncomputable def mass (k n : ℕ) := ∑ j ∈ range n, excess (k+j)

lemma corrected (i : ℕ) (large : 24 ≤ d (i+1)) :
    (T (i+1):ℝ)^6 ≤ (T i:ℝ)^6 * charge (d (i+1)) * Real.exp (6*excess i) := by
  unfold excess
  split_ifs with h
  · rw [mul_zero,Real.exp_zero,mul_one]
    exact charge_step i large h
  have ht : (0:ℝ) < T i := by exact_mod_cast pos i
  have hz : 0 < d (i+1)/6-3 := by omega
  have ch : 1 ≤ charge (d (i+1)) := by
    unfold charge
    rw [factor_eq _ hz]
    exact one_le_pow₀ (by simp)
  have st : (T (i+1):ℝ) ≤ T i * Real.exp ((d i:ℝ)/T i) := by
    have e := Real.add_one_le_exp ((d i:ℝ)/T i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e ht.le)
    rw [step, Nat.cast_add]
    field_simp
    linarith
  have e := pow_le_pow_left₀ (by positivity) st 6
  rw [mul_pow,← Real.exp_nat_mul] at e
  push_cast at e
  exact e.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) ch)
    (Real.exp_pos _).le)

lemma forced_bound (k m n : ℕ) (hm : 0 < m) (missing : ∀ i, d i ≠ m)
    (large : ∀ i ≥ k, 24 ≤ d (i+1)) :
    (T (k+n):ℝ)^6 * (∏ j ∈ range n, charge (pad m j)) ≤
      ((T k:ℝ)^6 * Real.exp (6*mass k n)) * (2*n+1:ℝ)^12 := by
  let y (i : ℕ) := d (k+i+1)
  have hy (i : ℕ) : 24 ≤ y i := large _ (by omega)
  have yi : Function.Injective y := by
    intro i j e
    have := inj e
    omega
  have pi : Function.Injective (pad m) := by
    intro i j e
    unfold pad at e
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 24*m) e
    omega
  let S := (range n).image y
  let P := (range n).image (pad m)
  have sep : Disjoint S P := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hx'
    have h : m ∣ y i := hj ▸ dvd_mul_of_dvd_left (dvd_mul_left m 24) (j+1)
    obtain ⟨a,_,ea⟩ := divisor_occurs (index := k+i+1) h
    exact missing a ea
  have big (a : ℕ) (ha : a ∈ S ∪ P) : 24 ≤ a := by
    rcases mem_union.mp ha with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hy i
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact pad_large m i hm
  have b := charge_bound (S ∪ P) big
  rw [prod_union sep, card_union_of_disjoint sep] at b
  unfold S P at b
  rw [card_image_of_injective _ yi, card_image_of_injective _ pi, card_range,
    prod_image yi.injOn,prod_image pi.injOn, ← two_mul] at b
  push_cast at b
  have cp (x : ℕ) (hx : 24 ≤ x) : 0 ≤ charge x :=
    pow_nonneg (factor_pos _ (by omega : 0 < x/6-3)).le _
  have growth (t : ℕ) :
      (T (k+t):ℝ)^6 ≤ ((T k:ℝ)^6 * Real.exp (6*mass k t)) *
        ∏ j ∈ range t, charge (y j) := by
    induction t with
    | zero => simp [mass]
    | succ t ih =>
      have add : mass k (t+1) = mass k t + excess (k+t) := by simp [mass,sum_range_succ]
      rw [prod_range_succ,add,mul_add,Real.exp_add]
      refine (corrected (k+t) (hy t)).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ih (cp _ (hy t)))
        (Real.exp_pos _).le).trans ?_
      unfold y
      exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_right (growth n)
    (prod_nonneg fun j _ => cp _ (pad_large m j hm))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)

/-- Each missing m forces a logarithmic amount of exceptional growth. -/
theorem pressure (k m n : ℕ) (hm : 0 < m) (missing : ∀ i, d i ≠ m)
    (large : ∀ i ≥ k, 24 ≤ d (i+1)) (hn : 0 < n) :
    (n:ℝ)+1 ≤ (2^6 * ((T k:ℝ)^6 * Real.exp (6*mass k n)) * 3^12)^(4*m) := by
  let C := 2^6 * ((T k:ℝ)^6 * Real.exp (6*mass k n)) * 3^12
  let P := ∏ j ∈ range n, charge (pad m j)
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have np : 0 ≤ P := prod_nonneg fun j _ =>
    pow_nonneg (factor_pos _ (by have := pad_large m j hm; omega : 0 < pad m j/6-3)).le _
  have f := forced_bound k m n hm missing large
  have a : (n:ℝ)^2 ≤ 2*(T (k+n):ℝ) := by
    exact_mod_cast (show n^2 ≤ 2*T (k+n) by nlinarith [lower (k+n)])
  have b : (2*(n:ℝ)+1)^12 ≤ (3*(n:ℝ))^12 := by
    apply pow_le_pow_left₀ (by positivity)
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have upper : P ≤ (C:ℝ) := by
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (n:ℝ)^12 by positivity)).mp
    calc
      _ = ((n:ℝ)^2)^6 * P := by ring
      _ ≤ (2*(T (k+n):ℝ))^6 * P := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) a 6) np
      _ = 2^6 * ((T (k+n):ℝ)^6 * P) := by ring
      _ ≤ 2^6 * (((T k:ℝ)^6 * Real.exp (6*mass k n)) * (2*n+1:ℝ)^12) := mul_le_mul_of_nonneg_left f (by positivity)
      _ ≤ 2^6 * (((T k:ℝ)^6 * Real.exp (6*mass k n)) * (3*(n:ℝ))^12) := by gcongr
      _ = _ := by unfold C; ring
  exact (padding m n hm).trans (pow_le_pow_left₀ np upper (4*m))

open Filter in
theorem inverse_of_bounded_mass
    (tail : ∃ K B, ∀ k ≥ K, ∀ n : ℕ, mass k n ≤ B) :
    ∀ n : ℕ, 1 ≤ n → a (a095258 n) = n ∧ a095258 (a n) = n := by
  obtain ⟨K,B,hK⟩ := tail
  have tend : Tendsto d atTop atTop := by
    simpa [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  obtain ⟨L,hL⟩ := eventually_atTop.1 (tend.eventually (eventually_ge_atTop 24))
  intro n hn
  have hit : ∃ i, d i = n := by
    by_contra! absent
    let k := K+L
    let C := (2^6 * ((T k:ℝ)^6 * Real.exp (6*B)) * 3^12)^(4*n)
    obtain ⟨j,hj⟩ := exists_nat_gt C
    have cn : 0 ≤ C := by unfold C; positivity
    have jp : 0 < j := by exact_mod_cast (cn.trans_lt hj)
    have h := pressure k n j hn absent (fun i hi => hL (i+1) (by unfold k at hi; omega)) jp
    have ub : (j:ℝ)+1 ≤ C := by
      refine h.trans ?_
      unfold C
      gcongr
      exact hK k (by unfold k; omega) j
    linarith
  obtain ⟨i,hi⟩ := hit
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  refine ⟨inverse_on_terms j, ?_⟩
  unfold d at hi
  rw [← hi, inverse_on_terms]

theorem inverse_of_small_gcd
    (tail : ∃ K, ∀ i ≥ K, Nat.gcd (d (i+1)) (d i) ≤ 3) :
    ∀ n : ℕ, 1 ≤ n → a (a095258 n) = n ∧ a095258 (a n) = n := by
  obtain ⟨K,hK⟩ := tail
  apply inverse_of_bounded_mass
  refine ⟨K,0,fun k hk n => le_of_eq (sum_eq_zero ?_)⟩
  intro j hj
  unfold excess
  apply if_pos
  exact (overlap _).trans (Nat.mul_le_mul_right _ (gcd_weight _ (hK _ (by omega))))

/-- If m is missing, every sufficiently late tail spends at least
log(n+1)/(24m) minus a constant on steps of large effective overlap. -/
theorem log_pressure (k m n : ℕ) (hm : 0 < m) (missing : ∀ i, d i ≠ m)
    (large : ∀ i ≥ k, 24 ≤ d (i+1)) (hn : 0 < n) :
    Real.log ((n:ℝ)+1) ≤ (4*(m:ℝ)) *
      (Real.log (2^6 * (T k:ℝ)^6 * 3^12) + 6*mass k n) := by
  have p := pressure k m n hm missing large hn
  have t := pos k
  have h := Real.log_le_log (by positivity) p
  rw [Real.log_pow, show (2:ℝ)^6 * ((T k:ℝ)^6 * Real.exp (6*mass k n)) * 3^12 =
    2^6 * (T k:ℝ)^6 * 3^12 * Real.exp (6*mass k n) by ring,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at h
  push_cast at h
  exact h

open Filter in
theorem inverse_of_sublog
    (slow : ∀ k : ℕ, ∀ c : ℝ, 0 < c → ∀ B : ℝ, ∃ n : ℕ,
      0 < n ∧ B + c * mass k n < Real.log ((n:ℝ)+1)) :
    ∀ n : ℕ, 1 ≤ n → a (a095258 n) = n ∧ a095258 (a n) = n := by
  have tend : Tendsto d atTop atTop := by
    simpa [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  obtain ⟨k,hk⟩ := eventually_atTop.1 (tend.eventually (eventually_ge_atTop 24))
  intro m hm
  have hit : ∃ i, d i = m := by
    by_contra! absent
    obtain ⟨n,hn,lt⟩ := slow k (24*m) (by positivity)
      (4*m * Real.log (2^6 * (T k:ℝ)^6 * 3^12))
    have h := log_pressure k m n hm absent (fun i hi => hk (i+1) (by omega)) hn
    linarith
  obtain ⟨i,hi⟩ := hit
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
  refine ⟨inverse_on_terms j, ?_⟩
  unfold d at hi
  rw [← hi, inverse_on_terms]

#print axioms unbounded_indices
#print axioms log_pressure
#print axioms inverse_of_sublog
#print axioms inverse_of_bounded_mass
#print axioms inverse_of_small_gcd
/-- The two reduced terms determine three consecutive totals up to one
common multiplier. A missing modulus excludes three residue tests on it. -/
theorem cofactor_test (m i : ℕ) (hm : 0 < m) (missing : ∀ j, d j ≠ m)
    (large : ∀ j, i ≤ j → j ≤ i+2 → m ≤ d j) :
    ∃ a b c : ℕ, let g := Nat.gcd (d i) (d (i+1))
                 d i = g*a ∧ d (i+1) = g*b ∧
                 T (i+1) = d i * (b*c) ∧ T (i+1) = d (i+1) * (a*c) ∧
                 0 < c ∧ ¬ m ∣ b*c-1 ∧ ¬ m ∣ c ∧ ¬ m ∣ a*c+1 := by
  have avoid : ∀ j, i ≤ j → j ≤ i+2 → ¬ m ∣ T j := by
    intro j lo hi hit
    have absent : m ∉ prefixA095258 j := by
      intro h
      obtain ⟨k, _, hk⟩ := (in_prefix j).mp h
      exact missing k hk
    exact missing j (le_antisymm ((greedy j).2.2.2 m hm absent hit) (large j lo hi))
  have hx : 0 < d i := (greedy i).1
  have hy : 0 < d (i+1) := (greedy (i+1)).1
  have hg := Nat.gcd_pos_of_pos_left (d (i+1)) hx
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (d i) (d (i+1))
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right (d i) (d (i+1))
  have h₁ : d i ∣ T (i+1) := by rw [step]; exact dvd_add (greedy i).2.2.1 dvd_rfl
  have h₂ : d (i+1) ∣ T (i+1) := (greedy (i+1)).2.2.1
  obtain ⟨c, hc⟩ := Nat.lcm_dvd h₁ h₂
  have eq := Nat.gcd_mul_lcm (d i) (d (i+1))
  have left : T (i+1) = d i * (b*c) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hc, ← mul_assoc, eq]
    calc
      _ = d i * (Nat.gcd (d i) (d (i+1)) * b) * c := by rw [← hb]
      _ = _ := by ring
  have right : T (i+1) = d (i+1) * (a*c) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hc, ← mul_assoc, eq]
    calc
      _ = (Nat.gcd (d i) (d (i+1)) * a) * d (i+1) * c := by rw [← ha]
      _ = _ := by ring
  refine ⟨a,b,c,ha,hb,left,right,?_,?_,?_,?_⟩
  · have := pos (i+1)
    by_contra! h
    simp [show c = 0 by omega] at left
    omega
  · intro h
    apply avoid i le_rfl (by omega)
    have e : T i = d i * (b*c-1) := by
      rw [Nat.mul_sub, mul_one, ← left, step, Nat.add_sub_cancel]
    rw [e]
    exact dvd_mul_of_dvd_right h _
  · intro h
    apply avoid (i+1) (by omega) (by omega)
    rw [left]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  · intro h
    apply avoid (i+2) (by omega) le_rfl
    rw [step (i+1), right, ← Nat.mul_succ]
    exact dvd_mul_of_dvd_right h _

#print axioms cofactor_test

open Filter in
theorem exceptional_cofactors (m N : ℕ) (hm : 0 < m) (missing : ∀ j, d j ≠ m) :
    ∃ i ≥ N, ∃ a b c : ℕ, let g := Nat.gcd (d i) (d (i+1))
                          d i = g*a ∧ d (i+1) = g*b ∧
                          T (i+1) = d i * (b*c) ∧
                          0 < c ∧ weight (d (i+1)%6) * c < g ∧
                          ¬ m ∣ b*c-1 ∧ ¬ m ∣ c ∧ ¬ m ∣ a*c+1 := by
  have tend : Tendsto d atTop atTop := by
    simpa [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  obtain ⟨L,hL⟩ := eventually_atTop.1 (tend.eventually (eventually_ge_atTop (m+24)))
  let k := N+L
  have hit : ∃ i ≥ k, weight (d (i+1)%6) * T (i+1) < d (i+1) * d i := by
    by_contra! h
    have zero : ∀ n, mass k n = 0 := by
      intro n
      apply sum_eq_zero
      intro j _
      exact if_pos (h _ (Nat.le_add_right k j))
    let C := (2^6 * ((T k:ℝ)^6 * Real.exp (6*0)) * 3^12)^(4*m)
    obtain ⟨j,hj⟩ := exists_nat_gt C
    have cn : 0 ≤ C := by unfold C; positivity
    have jp : 0 < j := by exact_mod_cast (cn.trans_lt hj)
    have p := pressure k m j hm missing (fun i hi =>
      le_trans (by omega : 24 ≤ m+24) (hL (i+1) (by unfold k at hi; omega))) jp
    rw [zero] at p
    have u : (j:ℝ)+1 ≤ C := p
    linarith
  obtain ⟨i,hi,lt⟩ := hit
  unfold k at hi
  obtain ⟨a,b,c,ha,hb,left,_,hc,h₁,h₂,h₃⟩ :=
    cofactor_test m i hm missing (fun j hj _ => le_trans (by omega : m ≤ m+24) (hL j (by omega)))
  refine ⟨i,by omega,a,b,c,ha,hb,left,hc,?_,h₁,h₂,h₃⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (b * d i))
  calc
    _ = weight (d (i+1)%6) * T (i+1) := by rw [left]; ring
    _ < _ := lt
    _ = _ := by rw [← mul_assoc, ← hb]

#print axioms exceptional_cofactors
end DivisorOverlap
