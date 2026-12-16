import OMAReductions.R_oeis_a362855_R1_H2_R1

-- The successor argument builds on @Ho2ru's desk notes #2691717 and #2692531.
open OMA.S_oeis_a362855 OMA.R_oeis_a362855_R1_H2_R1
open Finset
namespace A362855

noncomputable abbrev K (n : ℕ) := kOf (a (n+2)) (a (n+3))
noncomputable abbrev D (n : ℕ) := a (n+4) / K n

private theorem earlier {n p q j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (hk : q ∣ K n) (hx : p ∣ a (n+3))
    (hj : 0 < j) (hd : j < D n) (avoid : ¬ p ∣ j) :
    ∃ t, a (t+3) = K n * j ∧ p ∣ a (t+4) ∧ a (t+4) ≤ a (n+3) := by
  have kp : 0 < K n := controller_pos _ _
  have mem : K n * j ∈ tab n := by
    by_contra hn
    have le := eligible (n:=n) (by positivity : 0 < K n * j) hn (dvd_mul_right _ _)
    exact (Nat.mul_lt_mul_of_pos_left hd kp).not_ge
      (le_trans (Nat.mul_div_le _ _) le)
  obtain ⟨i, _, hi, he⟩ := history_iff.mp mem
  have hqj := hk.trans (dvd_mul_right (K n) j)
  have low : 3 ≤ i := by
    have h := Nat.le_of_dvd (by positivity : 0 < K n * j) hqj
    have := hp.two_le
    by_contra! hsmall
    interval_cases i <;> first | omega | simp [seed_one, seed_two] at he; omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' low
  have pq : ¬ p ∣ K n := by
    intro h
    have m := Nat.mem_primeFactors.mpr ⟨hp,h,kp.ne'⟩
    unfold K at m
    rw [controller_factors] at m
    exact (mem_filter.mp m).2 hx
  have avoid' : ¬ p ∣ a (t+3) := by
    rw [he]
    exact fun h => (hp.dvd_mul.mp h).elim pq avoid
  have prev : t < n := by
    by_contra! h
    obtain rfl : t = n := by omega
    exact avoid' hx
  have old : p ∣ a (t+2) :=
    ((pair_support (n:=t) hp).mp (ordered_factors hp hq lt t
      ⟨_, earlier_mem (j:=t+3) (by omega) le_rfl, he.symm ▸ hqj⟩)).resolve_right avoid'
  refine ⟨t, he, (controller_dvd_iff (selected t).1.ne').mp (selected t).2.2 p
    (Nat.mem_primeFactors.mpr ⟨hp, old, (positive (i:=t+2) (by omega)).ne'⟩) avoid', ?_⟩
  have fresh : a (n+3) ∉ tab t := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact fun h => (selected u).2.1 (history_mono (by omega) h)
  apply eligible (positive (by omega)) fresh
  apply (controller_dvd_iff (positive (by omega)).ne').mpr
  intro r hr hn
  obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hr
  rcases (pair_support (n:=n) pr).mp
    ⟨_, earlier_mem (j:=t+2) (by omega) (by omega), dv⟩ with left | right
  · by_contra h
    have rk : r ∣ K n := (controller_dvd_iff kp.ne').mp (dvd_refl _)
      r (Nat.mem_primeFactors.mpr ⟨pr,left,(positive (i:=n+2) (by omega)).ne'⟩) h
    exact hn (he.symm ▸ rk.trans (dvd_mul_right _ j))
  · exact right

theorem prime_count {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (hk : q ∣ K n) (hx : p ∣ a (n+3)) :
    D n - 1 ≤ (D n - 1) / p + a (n+3) / p := by
  let s := Icc 1 (D n - 1)
  have ex : ∀ j ∈ s.filter (fun j => ¬ p ∣ j),
      ∃ t, a (t+3) = K n * j ∧ p ∣ a (t+4) ∧ a (t+4) ≤ a (n+3) := by
    intro j h
    obtain ⟨h,ha⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact earlier hp hq lt hk hx h1 (by omega) ha
  choose! f hf using ex
  have divinj : ∀ u v : ℕ, p ∣ u → p ∣ v → u/p = v/p → u = v := by
    intro u v hu hv h
    exact (Nat.mul_div_cancel' hu).symm.trans
      ((congrArg (p * ·) h).trans (Nat.mul_div_cancel' hv))
  have plain := card_le_card_of_injOn (s:=s.filter (fun j => p ∣ j))
    (t:=Icc 1 ((D n - 1)/p)) (fun j => j/p) (by
      intro j hj
      obtain ⟨h,hj⟩ := mem_filter.mp hj
      obtain ⟨h1,h2⟩ := mem_Icc.mp h
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hj) hp.pos,
        Nat.div_le_div_right h2⟩) (by
      intro i hi j hj
      exact divinj _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have other := card_le_card_of_injOn (s:=s.filter (fun j => ¬ p ∣ j))
    (t:=Icc 1 (a (n+3)/p)) (fun j => a (f j+4)/p) (by
      intro j hj
      obtain ⟨_,dvd,le⟩ := hf j hj
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (selected _).1 dvd) hp.pos,
        Nat.div_le_div_right le⟩) (by
      intro i hi j hj eq
      have e : f i = f j := future_distinct (divinj _ _ (hf i hi).2.1 (hf j hj).2.1 eq)
      apply Nat.eq_of_mul_eq_mul_left (show 0 < K n from controller_pos _ _)
      rw [← (hf i hi).1, ← (hf j hj).1, e])
  have total := card_filter_add_card_filter_not (s:=s) (fun j => p ∣ j)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at plain other
  rw [show s.card = D n - 1 by simp [s]] at total
  omega

theorem small_cofactor {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (hk : q ∣ K n) (hx : p ∣ a (n+3))
    (small : a (n+3) / p + 1 < p) :
    D n ≤ a (n+3) / p + 1 ∧ ¬ p ∣ a (n+4) ∧ p ∣ a (n+5) := by
  have bound := prime_count hp hq lt hk hx
  have z : (D n - 1) / p = 0 := by
    by_contra hn
    have low := Nat.mul_le_mul_left (p-1) (Nat.pos_of_ne_zero hn)
    rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at low
    have upper := Nat.mul_div_le (D n - 1) p
    have uz := Nat.zero_le (a (n+3) / p)
    have vz := Nat.zero_le (p * ((D n - 1) / p))
    omega
  have kp : 0 < K n := controller_pos _ _
  have avoid : ¬ p ∣ a (n+4) := by
    rw [(multiplier_spec n).2.1, hp.dvd_mul]
    rintro (h|h)
    · have m := Nat.mem_primeFactors.mpr ⟨hp,h,kp.ne'⟩
      rw [controller_factors] at m
      exact (mem_filter.mp m).2 hx
    · have le : p ≤ D n := Nat.le_of_dvd (multiplier_spec n).1 h
      omega
  exact ⟨by omega, avoid, (controller_dvd_iff (selected (n+1)).1.ne').mp
    (selected (n+1)).2.2 p (Nat.mem_primeFactors.mpr
      ⟨hp,hx,(positive (i:=n+3) (by omega)).ne'⟩) avoid⟩

theorem before_debut {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lt : p < q) (hk : q ∣ K n) (hx : p ∣ a (n+3))
    (fresh : ∀ v ∈ tab n, ¬ r ∣ v) (hd : r ∣ a (n+4)) :
    p * (r - 1 - (r - 1) / p) ≤ a (n+3) := by
  have bound := prime_count hp hq lt hk hx
  have e : D n = r := by
    unfold D K
    rw [(debut hr fresh hd).1, Nat.mul_div_cancel_left _ (controller_pos _ _)]
  rw [e] at bound
  exact le_trans (Nat.mul_le_mul_left p (Nat.sub_le_iff_le_add'.mpr bound))
    (Nat.mul_div_le _ _)

#print axioms prime_count
#print axioms small_cofactor
#print axioms before_debut
end A362855
