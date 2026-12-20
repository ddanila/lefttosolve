import Repayment

/-! A moving CRT barrier. Reserve the last interior level for a large
prime protected only up to the first crossing. The others may be composite. -/
namespace Moving263
open Filter Topology Finset Budget263 Joint263 ShortBlock263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem crossing (hb : ∀ i, 0 < b i) {m K J R q : ℕ} (p : ℕ → ℕ)
    (low : Low u m) (big : 4 ≤ u m) (rates : ∀ i ≥ m, rate b i < 2)
    (kp : 0 < K) (guarded : Guard (p 0) R (K+1) J)
    (pos : ∀ i < K, 1 < p i)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (hq : q.Prime) (qd : q ∣ v m) (size : (∏ i ∈ range K, p i) < q) :
    ∃ n ≥ m, (∀ l ∈ Ico m n, u l < u m + (∏ i ∈ range K, p i)*q) ∧
      (∀ l ∈ Icc m n, q ∣ v l) ∧
      ((∃ l ∈ Ico m n, u l + J < u (l+1)) ∨
       ∃ j ∈ Icc m n, ∃ i < K, 0 < i ∧ p i ∣ u j) := by
  classical
  let P := ∏ i ∈ range K, p i
  let S := u m + P*q
  have reached : ∃ n, m ≤ n ∧ S ≤ u n := by
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h.escape.eventually (eventually_ge_atTop S))
    exact ⟨max m n,le_max_left _ _,hn _ (le_max_right _ _)⟩
  let n := Nat.find reached
  obtain ⟨mn,gain⟩ := Nat.find_spec reached
  have pre (i : ℕ) (hi : i ∈ Ico m n) : u i < S :=
    lt_of_not_ge fun ge => Nat.find_min reached (mem_Ico.mp hi).2 ⟨(mem_Ico.mp hi).1,ge⟩
  have keep (i : ℕ) (hi : i ∈ Icc m n) : q ∣ v i := by
    by_contra no
    obtain ⟨l,hl,_,e⟩ := Persistence263.interval h hb hq (mem_Icc.mp hi).1
      (show q^1 ∣ v m by simpa) (by simpa)
    obtain ⟨ml,li⟩ := mem_Ico.mp hl
    have below := pre l (mem_Ico.mpr ⟨ml,li.trans_le (mem_Icc.mp hi).2⟩)
    have a : (g l:ℝ)*u (l+1) < 2*(S:ℝ) := by
      rw [h.ru]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (rates l ml).le (by positivity))
        (mul_lt_mul_of_pos_left (by exact_mod_cast below) (by norm_num))
    have z : q^2*u m < 2*S :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_dvd (h.move l).1 e) (low (l+1) (by omega)))
        (by exact_mod_cast a)
    unfold S at z
    change P < q at size
    have four : 4 ≤ q^2 := Nat.pow_le_pow_left hq.two_le 2
    have t : 2*u m ≤ q^2*u m - 2*q^2 := by
      have x := Nat.mul_le_mul_right (u m) four
      have y := Nat.mul_le_mul_left (q^2) big
      omega
    have y := Nat.mul_le_mul_left (q^2) big
    nlinarith [Nat.mul_le_mul_right q size.le]
  refine ⟨n,mn,pre,keep,?_⟩
  by_cases jump : ∃ l ∈ Ico m n, u l + J < u (l+1)
  · exact Or.inl jump
  push Not at jump
  let f (i : ℕ) := if i=K then q else p i
  have cp (i : ℕ) (hi : i < K) : q.Coprime (p i) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro d
    exact size.not_ge (Nat.le_of_dvd (prod_pos fun j hj =>
      Nat.zero_lt_of_lt (pos j (mem_range.mp hj))) (d.trans (dvd_prod_of_mem p (mem_range.mpr hi))))
  have joint : ∀ i < K+1, ∀ j < K+1, i ≠ j → (f i).Coprime (f j) := by
    intro i hi j hj ne
    unfold f
    split_ifs
    · omega
    · exact cp j (by omega)
    · exact (cp i (by omega)).symm
    · exact pair i (by omega) j (by omega) ne
  have eq : ∏ i ∈ range K, f i = P := prod_congr rfl fun i hi =>
    if_neg (mem_range.mp hi).ne
  obtain ⟨j,hj,i,hi,ip,d⟩ := guardedHit h f (K := K+1) (J := J) (R := R) mn (by omega)
    (fun i hi => by unfold f; split; exact hq.one_lt; exact pos i (by omega))
    (by simpa [f,kp.ne] using guarded) joint
    (by rw [prod_range_succ,eq,show f K = q by simp [f]]; exact gain)
    (fun l ml ln => jump l (mem_Ico.mpr ⟨ml,ln⟩))
  by_cases e : i = K
  · have dj : q ∣ u j := by simpa [f,e] using d
    exact (hq.not_dvd_one ((h.data j).1 ▸ Nat.dvd_gcd dj (keep j hj))).elim
  exact Or.inr ⟨j,hj,i,by omega,ip,by simpa [f,e] using d⟩

theorem frequent (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    {K J R : ℕ} (p : ℕ → ℕ) (kp : 0 < K) (guarded : Guard (p 0) R (K+1) J)
    (pos : ∀ i < K, 1 < p i)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+J) (N : ℕ) :
    ∃ j ≥ N, ∃ i < K, 0 < i ∧ p i ∣ u j := by
  let P := ∏ i ∈ range K, p i
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((Support263.active h hb large 2).and
    (h.escape.eventually (eventually_ge_atTop 4)))
  obtain ⟨c,hc⟩ := eventually_atTop.1 (cap.and
    (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))))
  obtain ⟨m,hm,low⟩ := late u (a+c+N+2*(P+1))
  obtain ⟨card,big⟩ := ha m (by omega)
  have ex : ∃ q ∈ (v m).primeFactors, P < q := by
    by_contra! no
    have sub : (v m).primeFactors ⊆ range (P+1) :=
      fun q hq => mem_range.mpr (by have := no q hq; omega)
    have z := card_le_card sub
    rw [card_range] at z
    omega
  obtain ⟨q,hq,size⟩ := ex
  obtain ⟨n,mn,_,_,jump | hit⟩ := crossing h hb p low big
    (fun i hi => (hc i (by omega)).2) kp guarded pos pair
    (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq) size
  · obtain ⟨l,hl,d⟩ := jump
    exact (d.not_ge (hc l (by have := (mem_Ico.mp hl).1; omega)).1).elim
  obtain ⟨j,hj,e⟩ := hit
  exact ⟨j,by have := (mem_Icc.mp hj).1; omega,e⟩

#print axioms frequent
#print axioms crossing
end Moving263
