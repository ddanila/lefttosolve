import Mathlib

/-!
A361133. Charge a term tq taken by a trigger t other than q to the
earlier multiples of t. This bounds the number of such terms even
when both the debut partner and the epoch length grow.
-/
namespace PrimeEpoch

open Finset Filter

/-- Among at least 3m primes choose m primes at least 2m. Removing
all multiples of these primes discards at most half the cofactors.
The surviving products determine their chosen prime uniquely. -/
theorem charge (T S : Finset ℕ) {m q : ℕ} (hm : 0 < m)
    (many : 3*m ≤ T.card) (pr : ∀ t ∈ T, Nat.Prime t)
    (used : ∀ t ∈ T, ∀ k < q, t * (k+1) ∈ S) :
    m*q ≤ 2*S.card := by
  classical
  have large : m ≤ (T \ range (2*m)).card := by
    have := le_card_sdiff (range (2*m)) T
    rw [card_range] at this
    omega
  obtain ⟨U, hU, size⟩ := exists_subset_card_eq large
  have subset (t) (ht : t ∈ U) : t ∈ T := (mem_sdiff.mp (hU ht)).1
  let bad := U.biUnion fun t => (range q).filter (fun k => t ∣ k+1)
  have bd : 2 * bad.card ≤ q := by
    have le : bad.card ≤ ∑ t ∈ U, q / t := by
      exact card_biUnion_le.trans (sum_le_sum fun t _ => (Nat.card_multiples q t).le)
    have le' : (2*m) * bad.card ≤ ∑ _t ∈ U, q := by
      apply le_trans (Nat.mul_le_mul_left (2*m) le)
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      have low : 2*m ≤ t := le_of_not_gt (fun h => (mem_sdiff.mp (hU ht)).2 (mem_range.mpr h))
      exact (Nat.mul_le_mul_right _ low).trans (Nat.mul_div_le q t)
    rw [sum_const, size, smul_eq_mul] at le'
    exact Nat.le_of_mul_le_mul_left (by convert le' using 1; ring) hm
  let good := range q \ bad
  have enough : q ≤ 2*good.card := by
    have h := le_card_sdiff bad (range q)
    rw [card_range] at h
    unfold good
    omega
  have inj : Set.InjOn (fun p : ℕ × ℕ => p.1*(p.2+1)) (↑(U ×ˢ good)) := by
    rintro ⟨t,k⟩ ht ⟨u,j⟩ hu eq
    obtain ⟨ht,hk⟩ := mem_product.mp ht
    obtain ⟨hu,hj⟩ := mem_product.mp hu
    change t*(k+1) = u*(j+1) at eq
    have pt := pr t (subset _ ht)
    have pu := pr u (subset _ hu)
    have td : t ∣ u*(j+1) := eq ▸ dvd_mul_right t (k+1)
    have ne : ¬ t ∣ j+1 := fun h => (mem_sdiff.mp hj).2
      (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩⟩)
    have tu := (Nat.prime_dvd_prime_iff_eq pt pu).mp ((pt.dvd_mul.mp td).resolve_right ne)
    subst u
    exact Prod.ext rfl (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left pt.pos eq))
  have small : (U ×ˢ good).card ≤ S.card := by
    rw [← card_image_of_injOn inj]
    apply card_le_card
    intro x hx
    obtain ⟨⟨t,k⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hk⟩ := mem_product.mp hp
    exact used t (subset _ ht) k (mem_range.mp (mem_sdiff.mp hk).1)
  rw [card_product,size] at small
  exact (Nat.mul_le_mul_left m enough).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 small)

/-- The nth prime divided by its index grows without bound. We only
need the elementary upper estimate for the prime counting function. -/
theorem sparse (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n+1) < Nat.nth Nat.Prime n := by
  let q (n : ℕ) := Nat.nth Nat.Prime n
  have large : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n))
      tendsto_id
  have qr : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp large
  let c := Real.log 4 + 1
  have cp : 0 < c := by unfold c; positivity
  filter_upwards [qr.eventually (Chebyshev.eventually_primeCounting_le
    (show (0 : ℝ) < 1 by norm_num)), (Real.tendsto_log_atTop.comp qr).eventually
    (eventually_gt_atTop (2 * C * c)), eventually_ge_atTop 1] with n hn hl hn1
  change 2 * C * c < Real.log (q n) at hl
  change (Nat.primeCounting ⌊(q n : ℝ)⌋₊ : ℝ) ≤ c * q n / Real.log (q n) at hn
  rw [Nat.floor_natCast] at hn
  have hcount : n ≤ Nat.primeCounting (q n) :=
    (Nat.primeCounting'_nth_eq n).ge.trans (Nat.monotone_primeCounting' (Nat.le_succ _))
  have hl' : 0 < Real.log (q n) := lt_of_le_of_lt (by positivity) hl
  have hn' := (le_div_iff₀ hl').mp ((show (n : ℝ) ≤ _ by exact_mod_cast hcount).trans hn)
  have cut : (n : ℝ) * (2 * C * c) < c * q n :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hl (by exact_mod_cast hn1 : (0 : ℝ) < n)) hn'
  have bound : (C : ℝ) * (n+1 : ℝ) < q n := by
    apply lt_of_mul_lt_mul_left _ cp.le
    have le : (n : ℝ)+1 ≤ 2*n := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
                                    linarith
    nlinarith [mul_le_mul_of_nonneg_left le (show 0 ≤ c*C by positivity)]
  exact_mod_cast bound

/-- D n is the debut index, L n the epoch length. Long record epochs
occur arbitrarily late since at least q−1 terms precede a debut. -/
theorem record (D : ℕ → ℕ) (mono : Monotone D)
    (low : ∀ n, 2 ≤ n → Nat.nth Nat.Prime n ≤ D n + 1)
    (N B : ℕ) :
    ∃ n ≥ N, B < D (n+1) - D n ∧
      D (n+1) ≤ D 0 + (n+1)*(D (n+1) - D n) := by
  obtain ⟨k, hk, hk'⟩ := ((sparse (D 0 + D N + B + 2)).and
    (eventually_ge_atTop 2)).exists
  let L (n : ℕ) := D (n+1) - D n
  obtain ⟨n, hn, hmax⟩ := exists_max_image (range (k+1)) L (nonempty_range_iff.mpr (by omega))
  have up (j : ℕ) (hj : j ≤ k+1) : D j ≤ D 0 + j * L n := by
    induction j with
    | zero => simp
    | succ i ih =>
      have step := hmax i (mem_range.mpr hj)
      have := ih (by omega)
      rw [Nat.succ_mul]
      change D (i+1) - D i ≤ L n at step
      omega
  have big : D N + B < L n := by
    by_contra! h
    have hl := low k hk'
    have h1 := up k (by omega)
    nlinarith [Nat.mul_le_mul_left k h]
  refine ⟨n, ?_, by change B < L n; omega, up _ (mem_range.mp hn)⟩
  by_contra! h
  have := mono (show n+1 ≤ N by omega)
  unfold L at big
  omega


noncomputable def primeAt (n : ℕ) := Nat.nth Nat.Prime n

/-- Only the least-multiple and debut-order properties are assumed here.
The particular symmetric-difference rule is not needed for this estimate. -/
structure Data (a r D : ℕ → ℕ) : Prop where
  fresh : Function.Injective a
  order : Monotone D
  start : ∀ n, 2 ≤ n → 3 ≤ D n
  first : ∀ n, 2 ≤ n → primeAt n ∣ a (D n)
  before : ∀ n, 2 ≤ n → ∀ i < D n, ¬ primeAt n ∣ a i
  horizon : ∀ n, 2 ≤ n → ∀ i < D (n+1), ∀ p : ℕ, p.Prime → p ∣ a i → p ≤ primeAt n
  positive : ∀ i, 3 ≤ i → 0 < a i
  rule : ∀ i, 3 ≤ i → (r i).Prime ∧ r i ∣ a i ∧
    ∀ x, 0 < x → r i ∣ x → (∀ j < i, a j ≠ x) → a i ≤ x
  prior : ∀ i, 3 ≤ i → ∃ j < i, r i ∣ a j

variable {a r D : ℕ → ℕ}

theorem priorProducts (h : Data a r D) {i q : ℕ} (hi : 3 ≤ i)
    (pq : q.Prime) (div : q ∣ a i) (ne : r i ≠ q) :
    r i * q ∣ a i ∧ ∀ k < q - 1, ∃ j < i, a j = r i * (k+1) := by
  obtain ⟨pt,dt,least⟩ := h.rule i hi
  have dvd := ((Nat.coprime_primes pt pq).mpr ne).mul_dvd_of_dvd_of_dvd dt div
  refine ⟨dvd, ?_⟩
  intro k hk
  by_contra! no
  have lt := Nat.mul_lt_mul_of_pos_left (show k+1 < q by omega) pt.pos
  exact lt.not_ge ((Nat.le_of_dvd (h.positive i hi) dvd).trans
    (least _ (by have := pt.pos; positivity) (dvd_mul_right _ _) no))

theorem debutLower (h : Data a r D) (n : ℕ) (hn : 2 ≤ n) :
    primeAt n ≤ D n + 1 := by
  have hd := h.start n hn
  obtain ⟨i,hi,di⟩ := h.prior _ hd
  have ne : r (D n) ≠ primeAt n := by
    intro e
    exact h.before n hn i hi (e ▸ di)
  have old := (priorProducts h hd (Nat.prime_nth_prime n) (h.first n hn) ne).2
  let f (k : ℕ) := r (D n) * (k+1)
  have sub : (range (primeAt n - 1)).image f ⊆ (range (D n)).image a := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,e⟩ := old k (mem_range.mp hk)
    exact mem_image.mpr ⟨j,mem_range.mpr hj,e⟩
  have inj : Function.Injective f := fun _ _ e =>
    Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (h.rule _ hd).1.pos e)
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ inj, card_range, card_range] at le
  omega

noncomputable def interruptions (r a D : ℕ → ℕ) (n : ℕ) :=
  (Ico (D n) (D (n+1))).filter fun i => primeAt n ∣ a i ∧ r i ≠ primeAt n

theorem cost (h : Data a r D) (n : ℕ) (hn : 2 ≤ n) {m : ℕ}
    (hm : 0 < m) (many : 3*m ≤ (interruptions r a D n).card) :
    m * (primeAt n - 1) ≤ 2 * D (n+1) := by
  let I := interruptions r a D n
  let q := primeAt n
  have pq : q.Prime := Nat.prime_nth_prime n
  have spec (i : ℕ) (hi : i ∈ I) : 3 ≤ i ∧ i < D (n+1) ∧ q ∣ a i ∧ r i ≠ q := by
    obtain ⟨e,d⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp e
    exact ⟨(h.start n hn).trans lo,up,d⟩
  have exactProd (i : ℕ) (hi : i ∈ I) : a i = r i * q := by
    obtain ⟨lo,up,d,ne⟩ := spec i hi
    obtain ⟨pt,_,least⟩ := h.rule _ lo
    obtain ⟨Q,pQ,gt,le⟩ := Nat.exists_prime_lt_and_le_two_mul q pq.ne_zero
    have lt : Q < 2*q := le.lt_of_ne (by
      rintro rfl
      exact (Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) pq.ne_one) pQ)
    have bound : a i ≤ r i * Q := by
      apply least _ (Nat.mul_pos pt.pos pQ.pos) (dvd_mul_right _ _)
      intro k hk e
      exact gt.not_ge (h.horizon n hn k (hk.trans up) Q pQ (e ▸ dvd_mul_left _ _))
    obtain ⟨u,hu⟩ := (priorProducts h lo pq d ne).1
    have u1 : u = 1 := by
      have hy : a i < r i * q * 2 := bound.trans_lt (by
        rw [mul_assoc, mul_comm q 2]
        exact Nat.mul_lt_mul_of_pos_left lt pt.pos)
      rw [hu] at hy
      have v := Nat.lt_of_mul_lt_mul_left hy
      have hp := h.positive i lo
      rw [hu] at hp
      have := Nat.pos_of_mul_pos_left hp
      omega
    rwa [u1, mul_one] at hu
  have inj : Set.InjOn r (↑I) := by
    intro i hi j hj e
    exact h.fresh (by rw [exactProd i hi, exactProd j hj, e])
  have le : m * (q - 1) ≤ 2 * ((range (D (n+1))).image a).card := by
    apply charge (I.image r) _ hm (by rwa [card_image_of_injOn inj])
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact (h.rule i (spec i hi).1).1
    · intro t ht k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨lo,up,d,ne⟩ := spec i hi
      obtain ⟨j,hj,e⟩ := (priorProducts h lo pq d ne).2 k hk
      exact mem_image.mpr ⟨j,mem_range.mpr (hj.trans up),e⟩
  exact le.trans (Nat.mul_le_mul_left 2 (card_image_le.trans (card_range _).le))


/-- Interruptions have arbitrarily small proportion in arbitrarily
long record epochs. There is no bound on the size of the partner. -/
theorem rare (h : Data a r D) (K N : ℕ) (hk : 0 < K) :
    ∃ n ≥ N, 2 ≤ n ∧ K * ((interruptions r a D n).card + 1) < D (n+1) - D n := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (sparse (24*K + 2))
  obtain ⟨n, hn, long, up⟩ := record D h.order (debutLower h) (M+N+2) (D 0 + 6*K)
  refine ⟨n, by omega, by omega, ?_⟩
  let L := D (n+1) - D n
  let I := (interruptions r a D n).card
  change D 0 + 6*K < L at long
  change D (n+1) ≤ D 0 + (n+1)*L at up
  change K*(I+1) < L
  by_contra! big
  let m := I / 3
  have high : L ≤ 6*K*m := by
    have le : I + 1 ≤ 3*m+3 := by unfold m; omega
    nlinarith [Nat.mul_le_mul_left K le]
  have mp : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 6*K*m by omega)
  have pay := cost h n (by omega) mp (show 3*m ≤ I by unfold m; omega)
  have qlarge : 24*K*(n+1) < primeAt n - 1 := by
    have e := hM n (by omega)
    change (24*K+2)*(n+1) < primeAt n at e
    rw [add_mul] at e
    omega
  have bound : D (n+1) ≤ 2*((n+1)*L) := by nlinarith
  have lt := Nat.mul_lt_mul_of_pos_left qlarge mp
  nlinarith [Nat.mul_le_mul_left (n+1) high]


/-- If q divides the oldest but not the newest predecessor in its own
epoch, q is the largest differing prime. Only this direction is needed. -/
def Force (a r D : ℕ → ℕ) : Prop :=
  ∀ n, 2 ≤ n → ∀ i, D n + 3 ≤ i → i < D (n+1) →
    primeAt n ∣ a (i-3) → ¬ primeAt n ∣ a (i-1) → r i = primeAt n

theorem hits (h : Data a r D) (force : Force a r D) (n : ℕ) (hn : 2 ≤ n) :
    D (n+1) - D n ≤
      (((Ico (D n) (D (n+1))).filter fun i => primeAt n ∣ a i).card) * 3 := by
  let I := Ico (D n) (D (n+1))
  let H := I.filter fun i => primeAt n ∣ a i
  have prev (i : ℕ) (hi : i ∈ I) : ∃ j ∈ H, j ≤ i ∧ i < j+3 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      by_cases small : i < D n + 3
      · exact ⟨D n, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩, h.first n hn⟩,lo,small⟩
      obtain ⟨j,hj,hji,hij⟩ := ih (i-1) (by omega) (mem_Ico.mpr ⟨by omega,by omega⟩)
      by_cases close : i < j+3
      · exact ⟨j,hj,by omega,close⟩
      by_cases last : primeAt n ∣ a (i-1)
      · exact ⟨i-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,last⟩,by omega,by omega⟩
      have tr := force n hn i (by omega) up
        (by rw [show i-3 = j by omega]; exact (mem_filter.mp hj).2) last
      have dv := (h.rule i (by omega)).2.1
      rw [tr] at dv
      exact ⟨i,mem_filter.mpr ⟨hi,dv⟩,le_rfl,by omega⟩
  have sub : I ⊆ (H ×ˢ range 3).image (fun x => x.1+x.2) := by
    intro i hi
    obtain ⟨j,hj,lo,up⟩ := prev i hi
    exact mem_image.mpr ⟨(j,i-j), mem_product.mpr ⟨hj,mem_range.mpr (by omega)⟩,
      Nat.add_sub_of_le lo⟩
  have le := (card_le_card sub).trans card_image_le
  rw [card_product, card_range] at le
  simpa only [I, Nat.card_Ico] using le

noncomputable def direct (r a D : ℕ → ℕ) (n : ℕ) :=
  (Ico (D n) (D (n+1))).filter fun i => r i = primeAt n ∧ primeAt n ∣ a i

theorem abundance (h : Data a r D) (force : Force a r D) (K N : ℕ) :
    ∃ n ≥ N, 2 ≤ n ∧ K < (direct r a D n).card := by
  obtain ⟨n,hn,hn',rarely⟩ := rare h (3*(K+1)) N (by omega)
  refine ⟨n,hn,hn',?_⟩
  have sub : ((Ico (D n) (D (n+1))).filter fun i => primeAt n ∣ a i) ⊆
      direct r a D n ∪ interruptions r a D n := by
    intro i hi
    obtain ⟨e,d⟩ := mem_filter.mp hi
    by_cases t : r i = primeAt n
    · exact mem_union_left _ (mem_filter.mpr ⟨e,t,d⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨e,d,t⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  nlinarith [hits h force n hn']

/-- Arbitrarily late prime epochs consume an arbitrarily long initial
segment of that prime's multiples. No bounded-partner condition. -/
theorem completePrefix (h : Data a r D) (force : Force a r D) (K N : ℕ) :
    ∃ n ≥ N, 2 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ∃ i ∈ Ico (D n) (D (n+1)), a i = primeAt n * k := by
  obtain ⟨n,hn,hn',many⟩ := abundance h force K N
  refine ⟨n,hn,hn',?_⟩
  intro k hk hk'
  by_contra! no
  have sub : (direct r a D n).image a ⊆ (range K).image (fun j => primeAt n * (j+1)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨e,t,dv⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp e
    have hi' := (h.start n hn').trans lo
    obtain ⟨pt,_,least⟩ := h.rule i hi'
    rw [t] at pt least
    have le : a i ≤ primeAt n * k := by
      apply least _ (Nat.mul_pos pt.pos hk) (dvd_mul_right _ _)
      intro j hj eq
      by_cases h0 : D n ≤ j
      · exact no j (mem_Ico.mpr ⟨h0,hj.trans up⟩) eq
      exact h.before n hn' j (by omega) (eq ▸ dvd_mul_right _ _)
    obtain ⟨w,hw⟩ := dv
    have pos := h.positive i hi'
    rw [hw] at pos le
    have wp := Nat.pos_of_mul_pos_left pos
    have wk := Nat.le_of_mul_le_mul_left le pt.pos
    exact mem_image.mpr ⟨w-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel wp,hw]⟩
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ h.fresh, card_range] at le
  exact many.not_ge le

end PrimeEpoch
#print axioms PrimeEpoch.completePrefix
