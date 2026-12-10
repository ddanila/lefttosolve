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

end SemiprimePrimeSieve
