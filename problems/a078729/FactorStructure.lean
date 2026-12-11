import Mathlib

open Polynomial

namespace A078729

private theorem eval_sq_eq_one {a b : ℤ} (h : a*b = 1) : a*a = 1 := by
  have ha : IsUnit a := isUnit_iff_dvd_one.mpr ⟨b, h.symm⟩
  rcases Int.isUnit_iff.mp ha with rfl | rfl <;> decide

private theorem card_le_twice_degree (s : Finset ℤ) (f : ℤ[X]) (hf : 0 < f.natDegree)
    (h : ∀ x ∈ s, f.eval x * f.eval x = 1) :
    s.card ≤ 2*f.natDegree := by
  by_contra! hlt
  have hdf : (f*f).natDegree = 2*f.natDegree := by
    have hn : f ≠ 0 := by intro hz; simp [hz] at hf
    rw [natDegree_mul hn hn]
    omega
  have heq : f*f = 1 := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (s := s)
    · intro x hx
      simpa only [eval_mul, eval_one] using h x hx
    · rw [hdf, natDegree_one, max_zero]
      exact hlt
  rw [heq, natDegree_one] at hdf
  omega

/-- If a product takes the value one at as many distinct integer points
as its degree, any two nonconstant factors are identical. -/
theorem equal_factors_of_many_unit_values (s : Finset ℤ) (f g : ℤ[X])
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hcard : f.natDegree + g.natDegree ≤ s.card)
    (h : ∀ x ∈ s, f.eval x * g.eval x = 1) : f = g := by
  have hdf := card_le_twice_degree s f hf
    (fun x hx => eval_sq_eq_one (h x hx))
  have hdg := card_le_twice_degree s g hg
    (fun x hx => eval_sq_eq_one (by rw [mul_comm]; exact h x hx))
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (s := s)
  · intro x hx
    have hfg := h x hx
    have hs := eval_sq_eq_one hfg
    have hn : f.eval x ≠ 0 := by intro hz; simp [hz] at hfg
    exact mul_left_cancel₀ hn (hs.trans hfg.symm)
  · omega

/-- A nonconstant integer polynomial of degree at least three cannot
take only unit values at twice its degree many distinct integers. -/
theorem degree_le_two_of_many_unit_values (s : Finset ℤ) (f : ℤ[X])
    (hcard : s.card = 2*f.natDegree)
    (hval : ∀ x ∈ s, f.eval x * f.eval x = 1) : f.natDegree ≤ 2 := by
  classical
  by_contra! hbig
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  let x := s.min' hs
  have hx : x ∈ s := Finset.min'_mem s hs
  let c := f.eval x
  let T := s.filter (fun y => f.eval y ≠ c)
  let U := s.filter (fun y => f.eval y = c)
  have hc : c*c = 1 := hval x hx
  have evalOpp (y : ℤ) (hy : y ∈ T) : f.eval y = -c := by
    obtain ⟨hy, hne⟩ := Finset.mem_filter.mp hy
    have he : (f.eval y-c)*(f.eval y+c) = 0 := by nlinarith only [hval y hy, hc]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
  have roots_le (V : Finset ℤ) (a : ℤ) (hV : ∀ y ∈ V, f.eval y = a) :
      V.val ≤ (f-C a).roots := by
    have hne : f-C a ≠ 0 := by
      intro hz
      have hh := natDegree_sub_C (p := f) (a := a)
      rw [hz, natDegree_zero] at hh
      omega
    exact Finset.val_le_iff_val_subset.mpr fun y hy =>
      (mem_roots hne).mpr (by simp [IsRoot, hV y hy])
  have hU : U.card ≤ f.natDegree := by
    have := (Multiset.card_le_card (roots_le U c
      (fun y hy => (Finset.mem_filter.mp hy).2))).trans (card_roots' (f-C c))
    simpa only [Finset.card, natDegree_sub_C] using this
  have hsplit : U.card + T.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun y => f.eval y = c)
  have hT : 3 ≤ T.card := by omega
  have hfar : ∃ y ∈ T, x+3 ≤ y := by
    by_contra! hno
    have hsub : T ⊆ {x+1, x+2} := by
      intro y hy
      obtain ⟨hys, hne⟩ := Finset.mem_filter.mp hy
      have hxy : x ≤ y := Finset.min'_le s y hys
      have hyx : y ≠ x := fun he => hne (by simp [he, c])
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have := hno y hy
      omega
    have hle := Finset.card_le_card hsub
    have hsmall : ({x+1, x+2} : Finset ℤ).card = 2 := by simp
    omega
  obtain ⟨y, hy, hxy⟩ := hfar
  have hne : f-C (-c) ≠ 0 := by
    intro hz
    have hh := natDegree_sub_C (p := f) (a := -c)
    rw [hz, natDegree_zero] at hh
    omega
  have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hne T.val).mpr (roots_le T (-c) evalOpp)
  have he := eval_dvd (x := x) hd
  rw [eval_multiset_prod, Multiset.map_map] at he
  simp only [Function.comp_def, eval_sub, eval_X, eval_C] at he
  change (∏ z ∈ T, (x-z)) ∣ f.eval x - -c at he
  have habs : 3 ≤ (∏ z ∈ T, (x-z)).natAbs := by
    change 3 ≤ Int.natAbsHom (∏ z ∈ T, (x-z))
    rw [map_prod]
    refine le_trans ?_ (Finset.single_le_prod' ?_ hy)
    · change 3 ≤ (x-y).natAbs
      omega
    · intro z hz
      obtain ⟨hzs, hnz⟩ := Finset.mem_filter.mp hz
      have hxz : x ≤ z := Finset.min'_le s z hzs
      have hzx : z ≠ x := fun h => hnz (by simp [h, c])
      change 1 ≤ (x-z).natAbs
      omega
  have hc' : c = 1 ∨ c = -1 := by
    have hu : IsUnit c := isUnit_iff_dvd_one.mpr ⟨c, hc.symm⟩
    exact Int.isUnit_iff.mp hu
  change (∏ z ∈ T, (x-z)) ∣ c - -c at he
  have hval' : (c - -c).natAbs = 2 := by rcases hc' with h | h <;> norm_num [h]
  have hn : c - -c ≠ 0 := by intro hz; simp [hz] at hval'
  have hle := Int.natAbs_le_of_dvd_ne_zero he hn
  omega

/-- At five or more distinct unit-evaluation points, two nonconstant
factors cannot have combined degree at most the number of points. -/
theorem no_large_factor_pair (s : Finset ℤ) (f g : ℤ[X]) (hs : 5 ≤ s.card)
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hcard : f.natDegree + g.natDegree ≤ s.card)
    (h : ∀ x ∈ s, f.eval x * g.eval x = 1) : False := by
  obtain rfl := equal_factors_of_many_unit_values s f g hf hg hcard h
  have hle := card_le_twice_degree s f hf h
  have hd := degree_le_two_of_many_unit_values s f (by omega) h
  omega

/-- The integer polynomial underlying the sequence at length n. -/
noncomputable def candidate (n : ℕ) : ℤ[X] :=
  (∏ i ∈ Finset.range n, (X + C ((i : ℤ) + 1))) + C 1

/-- Apart from length four, there is no polynomial factorization
preventing prime values. -/
theorem candidate_irreducible (n : ℕ) (hn : 0 < n) (h4 : n ≠ 4) :
    Irreducible (candidate n) := by
  let P : ℤ[X] := ∏ i ∈ Finset.range n, (X + C ((i : ℤ) + 1))
  have hPm : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have hPd : P.natDegree = n := by
    dsimp [P]
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp only [natDegree_add_C, natDegree_X, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    rfl
  have hm : (candidate n).Monic := hPm.add_of_left (by
    rw [degree_C (by decide : (1 : ℤ) ≠ 0), degree_eq_natDegree hPm.ne_zero, hPd]
    exact_mod_cast hn)
  have hd : (candidate n).natDegree = n := natDegree_add_C.trans hPd
  rw [hm.irreducible_iff_natDegree]
  refine ⟨fun h => by rw [h, natDegree_one] at hd; omega, ?_⟩
  intro f g hfm hgm heq
  by_contra! hne
  have hdd : f.natDegree + g.natDegree = n := by
    rw [← hfm.natDegree_mul hgm, heq, hd]
  let s := (Finset.range n).image (fun i : ℕ => -(i : ℤ)-1)
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
  have hval : ∀ x ∈ s, f.eval x * g.eval x = 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [← eval_mul, heq, candidate, eval_add, eval_C, eval_prod]
    have hz : (∏ j ∈ Finset.range n,
        eval (-(i : ℤ)-1) (X + C ((j : ℤ) + 1))) = 0 := by
      apply Finset.prod_eq_zero hi
      simp
    rw [hz, zero_add]
  have hf : 0 < f.natDegree := Nat.pos_of_ne_zero hne.1
  have hg : 0 < g.natDegree := Nat.pos_of_ne_zero hne.2
  by_cases h5 : 5 ≤ n
  · exact no_large_factor_pair s f g (by omega) hf hg (by omega) hval
  have hfg := equal_factors_of_many_unit_values s f g hf hg (by omega) hval
  have hn2 : n = 2 := by rw [hfg] at hdd; omega
  have hf1 : f.natDegree = 1 := by rw [hfg] at hdd ⊢; omega
  let x := -f.coeff 0
  have hfx : f.eval x = 0 := by rw [hfm.eq_X_add_C hf1]; simp [x]
  have hv := congrArg (eval x) heq
  rw [eval_mul, hfx, zero_mul, hn2] at hv
  norm_num [candidate, Finset.prod_range_succ] at hv
  have hpos : 0 ≤ (x+1)*(x+2) := by
    by_cases h : 0 ≤ x+1
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  nlinarith

/-- There is no fixed prime divisor of the integer values. -/
theorem value_one_mod_prime (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ (∏ i ∈ Finset.range n, (k+i+1)) + 1 ≡ 1 [MOD p] := by
  refine ⟨p-1, by have := hp.two_le; omega, ?_⟩
  have hd : p ∣ ∏ i ∈ Finset.range n, (p-1+i+1) := by
    have h := Finset.dvd_prod_of_mem (fun i => p-1+i+1) (Finset.mem_range.mpr hn)
    simpa [Nat.sub_add_cancel hp.pos] using h
  exact (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1

/-- The length-four exception is an exact square. -/
theorem degree_four_square :
    ((X : ℤ[X])+1)*(X+2)*(X+3)*(X+4)+1 = (X^2+5*X+5)^2 := by
  ring

#print axioms equal_factors_of_many_unit_values
#print axioms candidate_irreducible

end A078729
