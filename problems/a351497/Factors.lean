import OMAStatements.S_oeis_a351497

open OMA.S_oeis_a351497 Finset

namespace A351497

/-- The pointwise minimality supplied by the greedy construction. -/
def Greedy (c : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ y : ℕ, 0 < y → (∀ j < k, c j ≠ y) →
    1 < Nat.gcd y (second c k) → Nat.Coprime y (largest c k) → c k ≤ y

private theorem large {c : ℕ → ℕ} (inj : Function.Injective c) (B : ℕ) :
    ∃ k, B < c k := by
  by_contra! h
  have sub : (range (B+2)).image c ⊆ range (B+1) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (h i))
  have := card_le_card sub
  rw [card_image_of_injective _ inj, card_range, card_range] at this
  omega

/-- If all large multiples of B are unused and B is coprime to every
later maximum, then B bounds every new prime factor. -/
private theorem impossible_bound {c : ℕ → ℕ} (vc : Valid c) (gc : Greedy c)
    (N B : ℕ) (hN : 3 ≤ N) (hb : largest c N < B)
    (free : ∀ i ≥ N, ¬ B ∣ c i) (co : ∀ i ≥ N, B.Coprime (largest c i)) : False := by
  obtain ⟨_, _, _, pos, inj, rule⟩ := vc
  have init (i : ℕ) (hi : i < N) : c i < B :=
    lt_of_le_of_lt (le_sup (f := c) (mem_range.mpr hi)) hb
  have bp : 0 < B := by omega
  have bounds (i : ℕ) : c i ≤ B*B ∧ ∀ r : ℕ, r.Prime → r ∣ c i → r ≤ B := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < N
      · have h := (init i hi).le
        exact ⟨h.trans (Nat.le_mul_of_pos_left B bp),
          fun r _ hd => (Nat.le_of_dvd (pos i) hd).trans h⟩
      have ni : N ≤ i := by omega
      obtain ⟨hg, hc⟩ := rule i (by omega)
      obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hg.ne'
      have qi := hd.trans (Nat.gcd_dvd_left _ _)
      have qs := hd.trans (Nat.gcd_dvd_right _ _)
      let S := ((range i).image c).erase (largest c i)
      have nonempty : S.Nonempty := by
        by_contra! he
        have hl : largest c i ∈ (range i).image c := by
          obtain ⟨j,hj,h⟩ := exists_mem_eq_sup (range i) ⟨0,mem_range.mpr (by omega)⟩ c
          exact mem_image.mpr ⟨j,hj,h.symm⟩
        have card := card_erase_of_mem hl
        change S.card = _ at card
        rw [he, card_empty, card_image_of_injective _ inj, card_range] at card
        omega
      obtain ⟨w, hw, eq⟩ := exists_mem_eq_sup S nonempty id
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_erase.mp hw).2
      change second c i = c j at eq
      rw [eq] at qs
      have qb := (ih j (mem_range.mp hj)).2 q hq qs
      have unused (j : ℕ) (_ : j < i) : c j ≠ q*B := by
        intro e
        by_cases jn : j < N
        · have := init j jn
          have := Nat.le_mul_of_pos_left B hq.pos
          omega
        exact free j (by omega) (by rw [e]; exact dvd_mul_left _ _)
      have admissible : 1 < (q*B).gcd (second c i) := by
        apply hq.one_lt.trans_le
        apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos bp))
        exact Nat.dvd_gcd (dvd_mul_right _ _) (eq.symm ▸ qs)
      have bound := gc i (by omega) (q*B) (Nat.mul_pos hq.pos bp) unused admissible
        ((Nat.Coprime.of_dvd_left qi hc).mul_left (co i ni))
      refine ⟨bound.trans (Nat.mul_le_mul_right B qb), ?_⟩
      intro r hr hrdiv
      obtain ⟨t, ht⟩ := qi
      rw [ht] at bound hrdiv
      rcases hr.dvd_mul.mp hrdiv with h | h
      · exact (Nat.le_of_dvd hq.pos h).trans qb
      · have tp : 0 < t := by
          by_contra! h
          have := pos i
          rw [ht, show t = 0 by omega, mul_zero] at this
          omega
        exact (Nat.le_of_dvd tp h).trans (Nat.le_of_mul_le_mul_left bound hq.pos)
  obtain ⟨i, hi⟩ := large inj (B*B)
  exact hi.not_ge (bounds i).1

private theorem le_record {c : ℕ → ℕ} {j i : ℕ} (h : j < i) : c j ≤ largest c i :=
  le_sup (f := c) (mem_range.mpr h)

/-- A missing prime power forces the running maximum eventually to avoid its prime. -/
theorem avoids_of_missing {c : ℕ → ℕ} (vc : Valid c) (gc : Greedy c)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (miss : ∀ i, c i ≠ p^e) :
    ∃ N ≥ 3, ∀ i ≥ N, p.Coprime (largest c i) := by
  classical
  obtain ⟨_, _, _, _, inj, rule⟩ := vc
  obtain ⟨D, bound⟩ := ((Set.finite_Iic (p^e)).preimage inj.injOn).bddAbove
  refine ⟨D+3, by omega, ?_⟩
  intro i hi
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have ex := large inj (largest c i)
  let j := Nat.find ex
  have hj : largest c i < c j := Nat.find_spec ex
  have ij : i ≤ j := by
    by_contra! hji
    exact hj.not_ge (le_record hji)
  have old : largest c j = largest c i := by
    apply le_antisymm
    · exact Finset.sup_le (fun k hk => le_of_not_gt (Nat.find_min ex (mem_range.mp hk)))
    · exact Finset.sup_le (fun k hk => le_record ((mem_range.mp hk).trans_le ij))
  have top : largest c (j+1) = c j := by
    unfold largest
    rw [range_add_one, sup_insert, sup_comm]
    exact max_eq_right (old.trans_lt hj).le
  have snd : second c (j+1) = largest c i := by
    have fresh : c j ∉ (range j).image c := by
      intro hm
      obtain ⟨k,hk,hkj⟩ := mem_image.mp hm
      exact (mem_range.mp hk).ne (inj hkj)
    unfold second
    rw [top, range_add_one, image_insert, erase_insert fresh, sup_image]
    exact old
  have cop := (rule j (by omega)).2.symm
  rw [old] at cop
  have good : Nat.Coprime (p^e) (largest c (j+1)) := by
    rw [top]
    exact (Nat.Coprime.of_dvd_left h cop).pow_left _
  have share : 1 < (p^e).gcd (second c (j+1)) := by
    rw [snd]
    apply hp.one_lt.trans_le
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _))
      (Nat.dvd_gcd (dvd_pow_self p he.ne') h)
  have small := gc (j+1) (by omega) _ (pow_pos hp.pos e) (fun k _ => miss k) share good
  have : j+1 ≤ D := bound (show j+1 ∈ c ⁻¹' Set.Iic (p^e) from small)
  omega

/-- Every prime power divides terms arbitrarily late, even if it is never
itself selected as a term. -/
theorem prime_power_multiples {c : ℕ → ℕ} (vc : Valid c) (gc : Greedy c)
    {p : ℕ} (hp : p.Prime) (e K : ℕ) : ∃ i ≥ K, p^e ∣ c i := by
  by_contra! avoid
  let t := e + largest c K + 1
  have big : largest c K < p^t :=
    lt_trans (show largest c K < t by unfold t; omega) (Nat.lt_pow_self hp.one_lt)
  have miss (i : ℕ) : c i ≠ p^t := by
    intro eq
    by_cases h : i < K
    · exact (le_record h).not_gt (eq.symm ▸ big)
    exact avoid i (by omega) (eq.symm ▸ pow_dvd_pow p (show e ≤ t by unfold t; omega))
  obtain ⟨N,hn,co⟩ := avoids_of_missing vc gc hp (by unfold t; omega : 0 < t) miss
  let M := N+K
  let L := e + largest c M
  have hL : largest c M < p^L :=
    lt_of_le_of_lt (by unfold L; omega : largest c M ≤ L) (Nat.lt_pow_self hp.one_lt)
  apply impossible_bound vc gc M (p^L) (by unfold M; omega) hL
  · intro i hi h
    exact avoid i (by unfold M at hi; omega)
      ((pow_dvd_pow p (show e ≤ L by unfold L; omega)).trans h)
  · intro i hi
    exact (co i (by unfold M at hi; omega)).pow_left _

#print axioms prime_power_multiples

/-- The first term divisible by a prime power is that power or exactly
that power times one other prime from the second largest term. -/
theorem first_multiple_shape {c : ℕ → ℕ} (vc : Valid c) (gc : Greedy c)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ∃ i, (∀ j < i, ¬ p^e ∣ c j) ∧ (c i = p^e ∨
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ second c i ∧ c i = q*p^e) := by
  classical
  have ex : ∃ i, p^e ∣ c i := by
    obtain ⟨i,_,h⟩ := prime_power_multiples vc gc hp e 0
    exact ⟨i,h⟩
  let i := Nat.find ex
  have di : p^e ∣ c i := Nat.find_spec ex
  have first : ∀ j < i, ¬ p^e ∣ c j := fun _ h => Nat.find_min ex h
  refine ⟨i, first, ?_⟩
  obtain ⟨c0,c1,c2,pos,_,rule⟩ := vc
  have pp := pow_pos hp.pos e
  have pd := dvd_pow_self p he.ne'
  have gt := hp.one_lt.trans_le (Nat.le_of_dvd pp pd)
  by_cases hi : i < 3
  · left
    have d := Nat.le_of_dvd (pos i) di
    by_cases zero : i = 0
    · rw [zero,c0] at d
      omega
    have pr : (c i).Prime := by
      interval_cases i
      · contradiction
      · rw [c1]; decide
      · rw [c2]; decide
    exact ((Nat.dvd_prime pr).mp di).resolve_left gt.ne' |>.symm
  obtain ⟨h,cop⟩ := rule i (by omega)
  have cp := Nat.Coprime.of_dvd_left di cop
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd h.ne'
  have qs := dq.trans (Nat.gcd_dvd_right _ _)
  have qi := dq.trans (Nat.gcd_dvd_left _ _)
  by_cases eq : q = p
  · subst q
    left
    exact le_antisymm (gc i (by omega) _ pp
      (fun j hj h => first j hj (h.symm ▸ dvd_refl _))
      (hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pp)
        (Nat.dvd_gcd pd qs))) cp) (Nat.le_of_dvd (pos i) di)
  right
  refine ⟨q,hq,eq,qs,?_⟩
  have cq : q.Coprime (p^e) := (Nat.coprime_primes hq hp).mpr eq |>.pow_right _
  have div := cq.mul_dvd_of_dvd_of_dvd qi di
  refine le_antisymm ?_ (Nat.le_of_dvd (pos i) div)
  apply gc i (by omega) _ (Nat.mul_pos hq.pos pp)
  · intro j hj h
    apply first j hj
    rw [h]
    exact dvd_mul_left _ _
  · exact hq.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos pp))
      (Nat.dvd_gcd (dvd_mul_right _ _) qs))
  · exact (Nat.Coprime.of_dvd_left qi cop).mul_left cp

#print axioms first_multiple_shape

/-- The order concerns first appearances as factors, not as individual terms. -/
theorem smaller_prime_earlier {c : ℕ → ℕ} (vc : Valid c) (gc : Greedy c)
    {p q i : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) (qi : q ∣ c i) :
    ∃ j < i, p ∣ c j := by
  classical
  by_contra! no
  have ex : ∃ k, q ∣ c k := ⟨i,qi⟩
  let k := Nat.find ex
  have ki : k ≤ i := Nat.find_min' ex qi
  have qk : q ∣ c k := Nat.find_spec ex
  obtain ⟨c0,c1,c2,pos,_,rule⟩ := vc
  have k3 : 3 ≤ k := by
    have d := Nat.le_of_dvd (pos k) qk
    have := hp.two_le
    by_contra! h
    interval_cases k
    · omega
    · omega
    · have h2 := no 1 (by omega)
      rw [c1, show p = 2 by omega] at h2
      exact h2 (dvd_refl _)
  obtain ⟨hg,hc⟩ := rule k k3
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have rk := hd.trans (Nat.gcd_dvd_left _ _)
  have rs := hd.trans (Nat.gcd_dvd_right _ _)
  have rq : r ≠ q := by
    let S := ((range k).image c).erase (largest c k)
    have ne : S.Nonempty := by
      refine ⟨c 0, mem_erase.mpr ⟨?_, mem_image_of_mem c (mem_range.mpr (by omega))⟩⟩
      have := le_record (c := c) (j := 1) (i := k) (by omega)
      omega
    obtain ⟨w, hw, eq⟩ := exists_mem_eq_sup S ne id
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_erase.mp hw).2
    change second c k = c j at eq
    rw [eq] at rs
    intro e
    exact Nat.find_min ex (mem_range.mp hj) (e ▸ rs)
  obtain ⟨j,hj,top⟩ := exists_mem_eq_sup (range k) ⟨0,mem_range.mpr (by omega)⟩ c
  have cp : p.Coprime (largest c k) := by
    change p.Coprime ((range k).sup c)
    rw [top]
    exact hp.coprime_iff_not_dvd.mpr (no j ((mem_range.mp hj).trans_le ki))
  have small : c k ≤ r*p := by
    apply gc k k3 _ (Nat.mul_pos hr.pos hp.pos)
    · intro l hl e
      exact no l (hl.trans_le ki) (by rw [e]; exact dvd_mul_left _ _)
    · exact hr.one_lt.trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr.pos hp.pos))
        (Nat.dvd_gcd (dvd_mul_right _ _) rs))
    · exact (Nat.Coprime.of_dvd_left rk hc).mul_left cp
  have big := Nat.le_of_dvd (pos k)
    (((Nat.coprime_primes hr hq).mpr rq).mul_dvd_of_dvd_of_dvd rk qk)
  exact (Nat.mul_lt_mul_of_pos_left lt hr.pos).not_ge (big.trans small)

#print axioms smaller_prime_earlier
end A351497
