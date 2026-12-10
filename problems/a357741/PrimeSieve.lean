import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace SemiprimePrimeSieve

/-- Primes are retained. A composite survives until its least prime factor
is processed. -/
def kept (cutoff limit : ℕ) : Finset ℕ :=
  (Finset.Icc 2 limit).filter fun n => n.Prime ∨ cutoff ≤ n.minFac

def count (cutoff limit : ℕ) : ℕ := (kept cutoff limit).card

private theorem kept_mono_limit (cutoff : ℕ) : Monotone (kept cutoff) := by
  intro a b hab n hn
  simp only [kept, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans hab⟩, hn.2⟩

private theorem kept_antitone_cutoff (limit : ℕ) : Antitone fun cutoff => kept cutoff limit := by
  intro a b hab n hn
  simp only [kept, Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.imp_right fun h => hab.trans h⟩

private theorem difference_bounds {p x k : ℕ} (hp : p.Prime) :
    k ∈ kept p x \ kept p (p - 1) ↔ p ≤ k ∧ k ≤ x ∧ p ≤ k.minFac := by
  simp only [Finset.mem_sdiff, kept, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hk, hmax⟩, hs⟩, hn⟩
    have hpk : p ≤ k := by
      by_contra! h
      exact hn ⟨⟨hk, by omega⟩, hs⟩
    refine ⟨hpk, hmax, hs.elim (fun h => ?_) id⟩
    simpa only [h.minFac_eq] using hpk
  · rintro ⟨hpk, hmax, hs⟩
    exact ⟨⟨⟨hp.two_le.trans hpk, hmax⟩, Or.inr hs⟩, fun h => by omega⟩

private theorem removed_mem {p x n : ℕ} :
    n ∈ kept p x \ kept (p + 1) x ↔
      2 ≤ n ∧ n ≤ x ∧ ¬ n.Prime ∧ n.minFac = p := by
  simp only [Finset.mem_sdiff, kept, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨bounds, hs⟩, hn⟩
    have np : ¬ n.Prime := fun h => hn ⟨bounds, Or.inl h⟩
    have hle := hs.resolve_left np
    have hlt : ¬ p + 1 ≤ n.minFac := fun h => hn ⟨bounds, Or.inr h⟩
    exact ⟨bounds.1, bounds.2, np, by omega⟩
  · rintro ⟨hn, hnx, np, hmin⟩
    exact ⟨⟨⟨hn, hnx⟩, Or.inr (by omega)⟩,
      fun h => h.2.elim np (fun h' => by omega)⟩

private theorem removed_image {p x : ℕ} (hp : p.Prime) :
    kept p x \ kept (p + 1) x =
      (kept p (x / p) \ kept p (p - 1)).image (fun k => p * k) := by
  ext n
  rw [removed_mem, Finset.mem_image]
  constructor
  · rintro ⟨hn, hnx, np, hmin⟩
    obtain ⟨k, rfl⟩ : p ∣ n := hmin ▸ Nat.minFac_dvd n
    have hk : p ≤ k := by
      have h := Nat.minFac_le_div (by omega : 0 < p * k) np
      rw [hmin] at h
      simpa [Nat.mul_comm p k, hp.pos] using h
    have hdiv : k.minFac ∣ p * k := dvd_mul_of_dvd_right (Nat.minFac_dvd k) p
    have hfac : p ≤ k.minFac := by
      rw [← hmin]
      exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by have := hp.two_le; omega)).two_le hdiv
    exact ⟨k, (difference_bounds hp).2 ⟨hk,
      (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [Nat.mul_comm] using hnx), hfac⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hpk, hmax, hfac⟩ := (difference_bounds hp).1 hk
    have hk2 := hp.two_le.trans hpk
    have hlarge : p < p * k := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < k by omega) hp.pos
    have hmin : (p * k).minFac = p := by
      apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p k))
      refine (Nat.le_minFac.2 ?_).resolve_left (by have := hp.two_le; omega)
      intro d hd hdiv
      rcases hd.dvd_mul.mp hdiv with h | h
      · rcases (Nat.dvd_prime hp).1 h with h | h
        · exact (hd.ne_one h).elim
        · omega
      · exact hfac.trans (Nat.minFac_le_of_dvd hd.two_le h)
    refine ⟨by have := hp.two_le; omega,
      by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).1 hmax, ?_, hmin⟩
    intro h
    rw [h.minFac_eq] at hmin
    omega

/-- The exact prime-sieve update. The removed composite numbers are indexed
by surviving cofactors at most `limit / p`, excluding those below `p`. -/
theorem count_step {p limit : ℕ} (hp : p.Prime) (hle : p - 1 ≤ limit / p) :
    count (p + 1) limit =
      count p limit - (count p (limit / p) - count p (p - 1)) := by
  have removal := Finset.card_sdiff_of_subset (kept_antitone_cutoff limit (show p ≤ p + 1 by omega))
  rw [removed_image hp, Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hp.pos h),
    Finset.card_sdiff_of_subset (kept_mono_limit p hle)] at removal
  change count p (limit / p) - count p (p - 1) =
    count p limit - count (p + 1) limit at removal
  have le : count (p + 1) limit ≤ count p limit :=
    Finset.card_le_card (kept_antitone_cutoff limit (by omega))
  omega

private theorem count_unchanged {p limit : ℕ}
    (noneRemoved : ∀ n, 2 ≤ n → n ≤ limit → ¬ n.Prime → n.minFac ≠ p) :
    count (p + 1) limit = count p limit := by
  have empty : kept p limit \ kept (p + 1) limit = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro n hn
    obtain ⟨hn, hmax, hp, hmin⟩ := removed_mem.1 hn
    exact noneRemoved n hn hmax hp hmin
  have diff := Finset.card_sdiff_add_card_eq_card
    (kept_antitone_cutoff limit (show p ≤ p + 1 by omega))
  simpa [count, empty] using diff

theorem count_skip {p limit : ℕ} (hp : ¬ p.Prime) :
    count (p + 1) limit = count p limit := by
  apply count_unchanged
  intro n hn _ _ hmin
  exact hp (hmin ▸ Nat.minFac_prime (by omega))

theorem count_below_square {p limit : ℕ} (h : limit < p ^ 2) :
    count (p + 1) limit = count p limit := by
  apply count_unchanged
  intro n hn hmax np hmin
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) np
  rw [hmin] at sq
  omega

theorem count_initial (limit : ℕ) : count 2 limit = limit - 1 := by
  have allKept : kept 2 limit = Finset.Icc 2 limit := by
    ext n
    simp only [kept, Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro hn
    exact Or.inr (Nat.minFac_prime (by omega)).two_le
  simp [count, allKept, Nat.card_Icc]

theorem count_detects_prime {p : ℕ} (hp : 2 ≤ p) :
    count p (p - 1) < count p p ↔ p.Prime := by
  have member (n : ℕ) :
      n ∈ kept p p \ kept p (p - 1) ↔ n = p ∧ p.Prime := by
    simp only [Finset.mem_sdiff, kept, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hn, hnp⟩, hs⟩, hn'⟩
      have eq : n = p := by
        by_contra! h
        exact hn' ⟨⟨hn, by omega⟩, hs⟩
      subst n
      exact ⟨rfl, hs.elim id
        (fun h => Nat.prime_def_minFac.2 ⟨hp, le_antisymm (Nat.minFac_le (by omega)) h⟩)⟩
    · rintro ⟨rfl, h⟩
      exact ⟨⟨⟨hp, le_rfl⟩, Or.inl h⟩, fun h' => by omega⟩
  have card := Finset.card_sdiff_of_subset (kept_mono_limit p (show p - 1 ≤ p by omega))
  change (kept p p \ kept p (p - 1)).card = count p p - count p (p - 1) at card
  by_cases prime : p.Prime
  · have eq : kept p p \ kept p (p - 1) = {p} := by
      ext n
      simp [member, prime]
    rw [eq, Finset.card_singleton] at card
    simp only [prime, iff_true]
    omega
  · have eq : kept p p \ kept p (p - 1) = ∅ := by
      ext n
      simp [member, prime]
    rw [eq, Finset.card_empty] at card
    simp only [prime, iff_false]
    omega

theorem kept_primes {cutoff limit : ℕ} (bound : limit.sqrt < cutoff) :
    kept cutoff limit = (Finset.Icc 2 limit).filter Nat.Prime := by
  ext n
  simp only [kept, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨?_, fun ⟨hn, hp⟩ => ⟨hn, Or.inl hp⟩⟩
  rintro ⟨hn, hp | rough⟩
  · exact ⟨hn, hp⟩
  · refine ⟨hn, by_contra fun hp => ?_⟩
    have small : n.minFac ≤ limit.sqrt := Nat.le_sqrt.mpr (by
      simpa only [pow_two] using (Nat.minFac_sq_le_self (by omega) hp).trans hn.2)
    omega

/-- The table stores all small keys and all large floor quotients. -/
def IsKey (limit value : ℕ) : Prop :=
  value ≤ limit.sqrt ∨ ∃ i : ℕ, 0 < i ∧ value = limit / i

theorem key_div {limit value p : ℕ} (key : IsKey limit value) (hp : 0 < p) :
    IsKey limit (value / p) := by
  rcases key with small | ⟨i, hi, rfl⟩
  · exact Or.inl ((Nat.div_le_self value p).trans small)
  · exact Or.inr ⟨i * p, Nat.mul_pos hi hp, Nat.div_div_eq_div_mul _ _ _⟩

private theorem large_key {limit value : ℕ} (key : IsKey limit value)
    (large : limit.sqrt < value) :
    limit / value ≤ limit.sqrt ∧ limit / (limit / value) = value := by
  have positive : 0 < value := by omega
  have bounded : limit / value ≤ limit.sqrt := by
    by_contra! h
    have product := Nat.mul_le_mul (show limit.sqrt + 1 ≤ limit / value by omega)
      (show limit.sqrt + 1 ≤ value by omega)
    exact (Nat.not_lt_of_ge (product.trans (Nat.div_mul_le_self limit value)))
      (Nat.lt_succ_sqrt limit)
  obtain ⟨i, hi, eq⟩ := key.resolve_left (by omega)
  have ile : i ≤ limit / value := (Nat.le_div_iff_mul_le positive).2 (by
    simpa [eq, Nat.mul_comm] using Nat.div_mul_le_self limit i)
  apply And.intro bounded
  apply le_antisymm
  · calc
      limit / (limit / value) ≤ limit / i := Nat.div_le_div_left ile hi
      _ = value := eq.symm
  · exact (Nat.le_div_iff_mul_le (hi.trans_le ile)).2 (by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self limit value)

structure Table where
  small : Array ℕ
  large : Array ℕ

namespace Table

def build (limit : ℕ) (value : ℕ → ℕ) : Table :=
  ⟨Array.ofFn (fun i : Fin (limit.sqrt + 1) => value i),
   Array.ofFn (fun i : Fin (limit.sqrt + 1) => value (limit / i))⟩

def read (table : Table) (limit value : ℕ) : ℕ :=
  if value ≤ limit.sqrt then table.small[value]! else table.large[limit / value]!

theorem read_build {limit value : ℕ} (key : IsKey limit value) (f : ℕ → ℕ) :
    (build limit f).read limit value = f value := by
  by_cases small : value ≤ limit.sqrt
  · simp only [read, if_pos small, build]
    rw [getElem!_pos _ _ (by simpa using Nat.lt_succ_of_le small), Array.getElem_ofFn]
  · obtain ⟨index, eq⟩ := large_key key (by omega)
    simp only [read, if_neg small, build]
    rw [getElem!_pos _ _ (by simpa using Nat.lt_succ_of_le index), Array.getElem_ofFn]
    simpa only using congrArg f eq

/-- Rebuild the table after one prime, reading every value from the old
snapshot. Composite steps keep the entire snapshot. -/
def step (limit p : ℕ) (table : Table) : Table :=
  if table.read limit (p - 1) < table.read limit p then
    build limit fun v =>
      if p * p ≤ v then
        table.read limit v - (table.read limit (v / p) - table.read limit (p - 1))
      else table.read limit v
  else table

theorem step_correct {limit p : ℕ} (hp : 2 ≤ p) (hmax : p ≤ limit.sqrt)
    (table : Table) (correct : ∀ v, IsKey limit v → table.read limit v = count p v)
    {v : ℕ} (key : IsKey limit v) :
    (step limit p table).read limit v = count (p + 1) v := by
  have primeTest : table.read limit (p - 1) < table.read limit p ↔ p.Prime := by
    rw [correct _ (Or.inl (by omega)), correct _ (Or.inl hmax)]
    exact count_detects_prime hp
  by_cases prime : p.Prime
  · rw [step, if_pos (primeTest.2 prime), read_build key]
    by_cases square : p * p ≤ v
    · rw [if_pos square, correct _ key, correct _ (key_div key prime.pos),
        correct _ (Or.inl (by omega)), count_step prime]
      exact (Nat.le_div_iff_mul_le prime.pos).2
        ((Nat.mul_le_mul_right p (Nat.sub_le p 1)).trans square)
    · rw [if_neg square, correct _ key, count_below_square (by simpa [pow_two] using square)]
  · rw [step, if_neg (mt primeTest.1 prime), correct _ key, count_skip prime]

def run (limit : ℕ) : ℕ → Table
  | 0 => build limit (fun v => v - 1)
  | steps + 1 => step limit (steps + 2) (run limit steps)

theorem run_correct {limit steps : ℕ} (bound : steps ≤ limit.sqrt - 1) {v : ℕ}
    (key : IsKey limit v) :
    (run limit steps).read limit v = count (steps + 2) v := by
  induction steps generalizing v with
  | zero => rw [run, read_build key, count_initial]
  | succ steps ih =>
      rw [run, step_correct (by omega) (by omega) _ (fun x hx => ih (by omega) hx) key]

theorem final_read {limit v : ℕ} (positive : 0 < limit) (key : IsKey limit v) :
    (run limit (limit.sqrt - 1)).read limit v =
      ((Finset.Icc 2 v).filter Nat.Prime).card := by
  have hroot : 1 ≤ limit.sqrt := Nat.le_sqrt.mpr (by omega)
  have size : v ≤ limit := by
    rcases key with h | ⟨i, hi, rfl⟩
    · exact h.trans (Nat.sqrt_le_self _)
    · exact Nat.div_le_self _ _
  rw [run_correct (le_refl _) key, count, kept_primes]
  have hmono : v.sqrt ≤ limit.sqrt := Nat.sqrt_le_sqrt size
  omega

end Table

private theorem prime_interval_count {p v : ℕ} (hp : 2 ≤ p) (h : p - 1 ≤ v) :
    ((Finset.Icc 2 v).filter Nat.Prime).card -
      ((Finset.Icc 2 (p - 1)).filter Nat.Prime).card =
      ((Finset.Icc p v).filter Nat.Prime).card := by
  have subset : (Finset.Icc 2 (p - 1)).filter Nat.Prime ⊆
      (Finset.Icc 2 v).filter Nat.Prime := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans h⟩, hq.2⟩
  rw [← Finset.card_sdiff_of_subset subset]
  congr 1
  ext q
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hq, hqv⟩, prime⟩, missing⟩
    refine ⟨⟨?_, hqv⟩, prime⟩
    by_contra! hlt
    exact missing ⟨⟨hq, by omega⟩, prime⟩
  · rintro ⟨⟨hqp, hqv⟩, prime⟩
    exact ⟨⟨⟨hp.trans hqp, hqv⟩, prime⟩, fun h => by omega⟩

/-- Count factorizations with ordered prime factors using the final sieve
table. The prime test is the jump in the prime count at p. -/
def semiprimeCount (limit : ℕ) : ℕ :=
  let table := Table.run limit (limit.sqrt - 1)
  ∑ p ∈ Finset.Icc 2 limit.sqrt,
    if table.read limit (p - 1) < table.read limit p then
      table.read limit (limit / p) - table.read limit (p - 1)
    else 0

theorem semiprimeCount_eq_sum {limit : ℕ} (positive : 0 < limit) :
    semiprimeCount limit =
      ∑ p ∈ (Finset.Icc 2 limit.sqrt).filter Nat.Prime,
        ((Finset.Icc p (limit / p)).filter Nat.Prime).card := by
  classical
  rw [semiprimeCount, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p member
  obtain ⟨hp, hmax⟩ := Finset.mem_Icc.1 member
  have endpoint : p ≤ limit / p := (Nat.le_div_iff_mul_le (by omega)).2 (Nat.le_sqrt.1 hmax)
  rw [Table.final_read positive (Or.inl (by omega)),
    Table.final_read positive (Or.inl hmax),
    Table.final_read positive (Or.inr ⟨p, by omega, rfl⟩)]
  have detect : ((Finset.Icc 2 (p - 1)).filter Nat.Prime).card <
      ((Finset.Icc 2 p).filter Nat.Prime).card ↔ p.Prime := by
    rw [← Nat.sub_pos_iff_lt, prime_interval_count hp (Nat.sub_le _ _)]
    by_cases h : p.Prime <;> simp [Finset.filter_singleton, h]
  by_cases prime : p.Prime
  · rw [if_pos (detect.2 prime), if_pos prime, prime_interval_count hp (by omega)]
  · rw [if_neg (mt detect.1 prime), if_neg prime]


private theorem count_eq_sum_up_to {limit cap : ℕ} (positive : 0 < limit)
    (bound : limit.sqrt ≤ cap) :
    semiprimeCount limit =
      ∑ p ∈ (Finset.Icc 2 cap).filter Nat.Prime,
        ((Finset.Icc p (limit / p)).filter Nat.Prime).card := by
  rw [semiprimeCount_eq_sum positive]
  apply Finset.sum_subset
  · intro p member
    simp only [Finset.mem_filter, Finset.mem_Icc] at member ⊢
    exact ⟨⟨member.1.1, member.1.2.trans bound⟩, member.2⟩
  · intro p member missing
    simp only [Finset.mem_filter, Finset.mem_Icc] at member missing
    have root : limit.sqrt < p := Nat.lt_of_not_ge (fun h => missing ⟨⟨member.1.1, h⟩, member.2⟩)
    have square : limit < p * p := by
      exact Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt root) (Nat.le_sqrt.mpr h))
    have quotient : limit / p < p := (Nat.div_lt_iff_lt_mul (by omega)).2 square
    rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.card_empty]

/-- Count a semiprime interval by summing prime counts in the quotient
intervals. Each prime on the outside is the smaller factor. -/
theorem semiprimeCount_sub_eq_interval_sum {lo hi : ℕ} (positive : 0 < lo)
    (ordered : lo ≤ hi) :
    semiprimeCount hi - semiprimeCount lo =
      ∑ p ∈ (Finset.Icc 2 hi.sqrt).filter Nat.Prime,
        ((Finset.Icc (max p (lo / p + 1)) (hi / p)).filter Nat.Prime).card := by
  rw [count_eq_sum_up_to (positive.trans_le ordered) (le_refl hi.sqrt),
    count_eq_sum_up_to positive (Nat.sqrt_le_sqrt ordered)]
  have subset (p : ℕ) : (Finset.Icc p (lo / p)).filter Nat.Prime ⊆
      (Finset.Icc p (hi / p)).filter Nat.Prime := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.div_le_div_right ordered)⟩, hq.2⟩
  rw [← Finset.sum_tsub_distrib]
  · apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.card_sdiff_of_subset (subset p)]
    congr 1
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, max_le_iff]
    by_cases h : q.Prime <;> (simp only [h, and_true, and_false, not_false_eq_true]; try omega)
  · intro p _
    exact Finset.card_le_card (subset p)

/-- Use one prime prefix-count function for all quotient intervals. Only
the upper quotient and the predecessor of the lower endpoint are queried. -/
theorem semiprimeCount_sub_from_prime_prefix {lo hi : ℕ} (positive : 0 < lo)
    (ordered : lo ≤ hi) (primeCount : ℕ → ℕ)
    (upper : ∀ p ∈ (Finset.Icc 2 hi.sqrt).filter Nat.Prime,
      primeCount (hi / p) = ((Finset.Icc 2 (hi / p)).filter Nat.Prime).card)
    (lower : ∀ p ∈ (Finset.Icc 2 hi.sqrt).filter Nat.Prime,
      primeCount (max (p - 1) (lo / p)) =
        ((Finset.Icc 2 (max (p - 1) (lo / p))).filter Nat.Prime).card) :
    semiprimeCount hi - semiprimeCount lo =
      ∑ p ∈ (Finset.Icc 2 hi.sqrt).filter Nat.Prime,
        (primeCount (hi / p) - primeCount (max (p - 1) (lo / p))) := by
  rw [semiprimeCount_sub_eq_interval_sum positive ordered]
  apply Finset.sum_congr rfl
  intro p member
  obtain ⟨bounds, prime⟩ := Finset.mem_filter.mp member
  obtain ⟨pmin, pmax⟩ := Finset.mem_Icc.mp bounds
  have pq : p ≤ hi / p := (Nat.le_div_iff_mul_le prime.pos).2 (Nat.le_sqrt.mp pmax)
  have cut : max p (lo / p + 1) - 1 = max (p - 1) (lo / p) := by omega
  have cut_le : max p (lo / p + 1) - 1 ≤ hi / p := by
    have := Nat.div_le_div_right (c := p) ordered
    omega
  rw [upper p member, lower p member, ← cut, prime_interval_count (by omega) cut_le]

end SemiprimePrimeSieve
