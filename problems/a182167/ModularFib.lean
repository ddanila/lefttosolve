import Mathlib

namespace A182167

theorem cassini (R : Type*) [CommRing R] (n : ℕ) :
    (Nat.fib (n + 1) : R)^2 - (Nat.fib n : R) * (Nat.fib (n + 1) : R) -
      (Nat.fib n : R)^2 = (-1 : R)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ]
    linear_combination -ih

def stepMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 1]

theorem stepMatrix_pow (R : Type*) [CommRing R] (n : ℕ) :
    stepMatrix R ^ (n + 1) =
      !![(Nat.fib n : R), (Nat.fib (n + 1) : R);
        (Nat.fib (n + 1) : R), (Nat.fib (n + 2) : R)] := by
  induction n with
  | zero => simp [stepMatrix]
  | succ n ih =>
    rw [show n.succ + 1 = (n + 1) + 1 by omega, pow_succ, ih, stepMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]

theorem det_sub_one_of_pow_prime_eq_one (p : ℕ) [Fact p.Prime]
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : M ^ p = 1) :
    (M - 1).det = 0 := by
  have hp : (M - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute (p := p) (Commute.one_right M), h, one_pow, sub_self]
  have hd := congrArg Matrix.det hp
  rw [Matrix.det_pow, Matrix.det_zero] at hd
  exact eq_zero_of_pow_eq_zero hd

theorem det_step_sub_one (R : Type*) [CommRing R] (n : ℕ) :
    (stepMatrix R ^ (n + 1) - 1).det =
      (-1 : R)^(n + 1) + 1 - ((Nat.fib n : R) + (Nat.fib (n + 2) : R)) := by
  have hdet : (stepMatrix R).det = -1 := by simp [stepMatrix, Matrix.det_fin_two]
  have hpow := Matrix.det_pow (stepMatrix R) (n + 1)
  rw [hdet, stepMatrix_pow, Matrix.det_fin_two] at hpow
  rw [stepMatrix_pow, Matrix.det_fin_two]
  simp [Matrix.sub_apply] at hpow ⊢
  linear_combination hpow

theorem int_det_step_sub_one_ne_zero {t : ℕ} (ht : 0 < t) :
    (stepMatrix ℤ ^ t - 1).det ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [det_step_sub_one]
  cases n with
  | zero => norm_num
  | succ n =>
    have htrace : 3 ≤ Nat.fib (n + 1) + Nat.fib (n + 1 + 2) := by
      have ha := Nat.fib_mono (show 1 ≤ n + 1 by omega)
      have hb := Nat.fib_mono (show 3 ≤ n + 1 + 2 by omega)
      change 1 ≤ _ at ha
      change 2 ≤ _ at hb
      omega
    have habs : |(-1 : ℤ) ^ (n + 1 + 1)| = 1 := by simp [abs_pow]
    have hle : (-1 : ℤ) ^ (n + 1 + 1) ≤ 1 := le_trans (le_abs_self _) habs.le
    omega

theorem dvd_int_det_of_sampled_period (p : ℕ) [Fact p.Prime] {t : ℕ}
    (ht : 0 < t) (h : (stepMatrix (ZMod p) ^ p) ^ t = 1) :
    (p : ℤ) ∣ (stepMatrix ℤ ^ t - 1).det := by
  have hp : (stepMatrix (ZMod p) ^ t) ^ p = 1 := by
    rwa [← pow_mul, Nat.mul_comm, pow_mul]
  have hzero := det_sub_one_of_pow_prime_eq_one p _ hp
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [det_step_sub_one] at hzero ⊢
  simpa using hzero

theorem sampled_periods_grow (bound : ℕ) :
    ∃ cutoff : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], cutoff < p →
      ∀ t : ℕ, 0 < t → (stepMatrix (ZMod p) ^ p) ^ t = 1 → bound < t := by
  refine ⟨(Finset.range (bound + 1)).sup
    (fun t => (stepMatrix ℤ ^ t - 1).det.natAbs), ?_⟩
  intro p hp hlarge t ht hperiod
  by_contra! hsmall
  have hd := dvd_int_det_of_sampled_period p ht hperiod
  have hle : p ≤ (stepMatrix ℤ ^ t - 1).det.natAbs := by
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (int_det_step_sub_one_ne_zero ht))
      (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hsup := Finset.le_sup
    (f := fun t => (stepMatrix ℤ ^ t - 1).det.natAbs)
    (Finset.mem_range.mpr (show t < bound + 1 by omega))
  omega

open Polynomial in
noncomputable def cassiniRoots {K : Type*} [Field K] (a c : K) : Finset K := by
  classical
  exact
  ((X^2 - C a * X - C (a^2 + c)).roots).toFinset

open Polynomial in
theorem cassiniRoots_card {K : Type*} [Field K] (a c : K) :
    (cassiniRoots a c).card ≤ 2 := by
  classical
  unfold cassiniRoots
  refine le_trans (Multiset.toFinset_card_le _) (card_roots' _ |>.trans ?_)
  compute_degree!

open Polynomial in
theorem mem_cassiniRoots {K : Type*} [Field K] {a b c : K}
    (h : b^2 - a*b - a^2 = c) : b ∈ cassiniRoots a c := by
  classical
  unfold cassiniRoots
  rw [Multiset.mem_toFinset, mem_roots]
  · simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination h
  · intro he
    have hc := congrArg (fun q : K[X] => q.coeff 2) he
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at hc
    norm_num at hc

noncomputable def cassiniPairs {K : Type*} [Field K] (k : K) : Finset (K × K) := by
  classical
  exact ({k, -k} : Finset K).biUnion fun a =>
    ({1, -1} : Finset K).biUnion fun c => (cassiniRoots a c).image (Prod.mk a)

theorem cassiniPairs_card {K : Type*} [Field K] (k : K) :
    (cassiniPairs k).card ≤ 8 := by
  classical
  unfold cassiniPairs
  refine (Finset.card_biUnion_le_card_mul _ _ 4 ?_).trans ?_
  · intro a _
    refine (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans ?_
    · intro c _
      exact Finset.card_image_le.trans (cassiniRoots_card a c)
    · have h : ({(1 : K), -1} : Finset K).card ≤ 2 := Finset.card_le_two
      omega
  · have h : ({k, -k} : Finset K).card ≤ 2 := Finset.card_le_two
    omega

theorem fib_pair_mem_cassiniPairs {K : Type*} [Field K] {k : K} {n : ℕ}
    (h : (Nat.fib n : K) = k ∨ (Nat.fib n : K) = -k) :
    ((Nat.fib n : K), (Nat.fib (n + 1) : K)) ∈ cassiniPairs k := by
  classical
  unfold cassiniPairs
  refine Finset.mem_biUnion.mpr ⟨_, by simpa using h, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨(-1 : K)^n, ?_, ?_⟩
  · rcases n.even_or_odd with he | ho
    · simp [he.neg_one_pow]
    · simp [ho.neg_one_pow]
  · exact Finset.mem_image.mpr ⟨_, mem_cassiniRoots (cassini K n), rfl⟩

theorem stepMatrix_pow_from_pair (R : Type*) [CommRing R] (n : ℕ) :
    stepMatrix R ^ n =
      !![(Nat.fib (n + 1) : R) - (Nat.fib n : R), (Nat.fib n : R);
        (Nat.fib n : R), (Nat.fib (n + 1) : R)] := by
  cases n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n =>
    rw [stepMatrix_pow]
    simp [Nat.fib_add_two]

theorem sampled_finite_order (p : ℕ) [Fact p.Prime] :
    IsOfFinOrder (stepMatrix (ZMod p) ^ p) := by
  have h : IsUnit (stepMatrix (ZMod p)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [stepMatrix, Matrix.det_fin_two]
  exact (h.pow p).isOfFinOrder

theorem sampled_order_grows (bound : ℕ) :
    ∃ cutoff : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], cutoff < p →
      bound < orderOf (stepMatrix (ZMod p) ^ p) := by
  obtain ⟨cutoff, h⟩ := sampled_periods_grow bound
  exact ⟨cutoff, fun p _ hp =>
    h p hp _ (sampled_finite_order p).orderOf_pos (pow_orderOf_eq_one _)⟩

theorem sampled_residue_count (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    ∃ residues : Finset ℕ, residues.card ≤ 8 ∧
      ∀ j : ℕ, ((Nat.fib (p * j) : ZMod p) = k ∨
          (Nat.fib (p * j) : ZMod p) = -k) →
        j % orderOf (stepMatrix (ZMod p) ^ p) ∈ residues := by
  classical
  let A := stepMatrix (ZMod p) ^ p
  let residues := (Finset.range (orderOf A)).filter fun i =>
    A ^ i ∈ (cassiniPairs k).image fun t =>
      (!![t.2 - t.1, t.1; t.1, t.2] : Matrix (Fin 2) (Fin 2) (ZMod p))
  refine ⟨residues, ?_, ?_⟩
  · have hcard : residues.card ≤ ((cassiniPairs k).image fun t =>
        (!![t.2 - t.1, t.1; t.1, t.2] : Matrix (Fin 2) (Fin 2) (ZMod p))).card := by
      apply Finset.card_le_card_of_injOn (fun i => A ^ i)
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i hi j hj hij
        exact pow_injOn_Iio_orderOf
          (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hij
    exact hcard.trans (Finset.card_image_le.trans (cassiniPairs_card k))
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (sampled_finite_order p).orderOf_pos), ?_⟩
    rw [pow_mod_orderOf]
    refine Finset.mem_image.mpr ⟨_, fib_pair_mem_cassiniPairs hj, ?_⟩
    rw [← pow_mul, stepMatrix_pow_from_pair]

theorem sampled_value_residue_count (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ residues : Finset ℕ, residues.card ≤ 8 ∧
      ∀ j : ℕ, min (Nat.fib (p * j) % (p * j)) (p * j - Nat.fib (p * j) % (p * j)) = k →
        j % orderOf (stepMatrix (ZMod p) ^ p) ∈ residues := by
  obtain ⟨residues, hc, hr⟩ := sampled_residue_count p (k : ZMod p)
  refine ⟨residues, hc, fun j hj => hr j ?_⟩
  let n := p * j
  let r := Nat.fib n % n
  have hn : (n : ZMod p) = 0 := by simp [n, Nat.cast_mul]
  have hcast : (r : ZMod p) = (Nat.fib n : ZMod p) := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.mod_add_div (Nat.fib n) n)
    simpa [r, Nat.cast_add, Nat.cast_mul, hn] using h
  change min r (n - r) = k at hj
  change (Nat.fib n : ZMod p) = _ ∨ (Nat.fib n : ZMod p) = _
  rw [← hcast]
  rcases min_choice r (n - r) with h | h
  · exact Or.inl (congrArg (fun x : ℕ => (x : ZMod p)) (h.symm.trans hj))
  · have hk := congrArg (fun x : ℕ => (x : ZMod p)) (h.symm.trans hj)
    have hrn : r ≤ n := by
      by_cases hz : n = 0
      · simp [r, hz]
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).le
    rw [Nat.cast_sub hrn, hn, zero_sub] at hk
    exact Or.inr (neg_eq_iff_eq_neg.mp hk)

theorem fibonacci_residue_cover (bound : ℕ) :
    ∃ cutoff : ℕ, ∀ p : ℕ, p.Prime → cutoff < p → ∀ k : ℕ,
      ∃ q : ℕ, ∃ residues : Finset ℕ,
        p * bound < q ∧ residues.card ≤ 8 ∧
        ∀ n : ℕ, p ∣ n →
          min (Nat.fib n % n) (n - Nat.fib n % n) = k → n % q ∈ residues := by
  obtain ⟨cutoff, hcut⟩ := sampled_order_grows bound
  refine ⟨cutoff, ?_⟩
  intro p hp hlarge k
  let : Fact p.Prime := ⟨hp⟩
  let period := orderOf (stepMatrix (ZMod p) ^ p)
  obtain ⟨residues, hc, hr⟩ := sampled_value_residue_count p k
  refine ⟨p * period, residues.image (p * ·),
    Nat.mul_lt_mul_of_pos_left (hcut p hlarge) hp.pos,
    Finset.card_image_le.trans hc, ?_⟩
  rintro n ⟨j, rfl⟩ h
  rw [Nat.mul_mod_mul_left]
  exact Finset.mem_image_of_mem _ (hr j h)

end A182167
