import Factor6263Triples

namespace OMA.A284760

/-- A row is covered by a proper divisor, an excluded ordering or product,
or membership in the short list of pairs that still need a moment check. -/
def pairSlotCovered (floor limit : ℕ) (candidates : List (ℕ × ℕ)) (q slot divisor : ℕ) : Prop :=
  let r := partnerAtLeast floor q + 6262 * slot
  (1 < divisor ∧ divisor < q ∧ divisor ∣ q) ∨
    (1 < divisor ∧ divisor < r ∧ divisor ∣ r) ∨
    r < q ∨ limit ≤ q * r ∨ (q, slot) ∈ candidates

instance (floor limit : ℕ) (candidates : List (ℕ × ℕ)) (q slot divisor : ℕ) :
    Decidable (pairSlotCovered floor limit candidates q slot divisor) := by
  unfold pairSlotCovered
  infer_instance

/-- Divisor witnesses for a bounded grid cover every prime pair in the
surviving class. The candidate list records a smaller prime and a slot. -/
theorem mem_pair_candidates_of_slot_coverage
    (floor limit count slots q r : ℕ) (candidates : List (ℕ × ℕ))
    (hfloor : 2 < floor) (hodd : Odd floor)
    (hcount : limit ≤ (floor + 2 * count) ^ 2)
    (hslots : limit ≤ floor * (floor + 6262 * slots))
    (hq : q.Prime) (hr : r.Prime) (hlo : floor ≤ q) (hqr : q ≤ r)
    (hbound : q * r < limit) (hclass : q * r ≡ 3289 [MOD 6262])
    (hcert : ∀ i : Fin count, ∀ j : Fin slots, ∃ d,
      pairSlotCovered floor limit candidates (floor + 2 * i.val) j.val d) :
    ∃ j : Fin slots, r = partnerAtLeast floor q + 6262 * j.val ∧
      (q, j.val) ∈ candidates := by
  obtain ⟨j, hj⟩ := exists_partner_slot_of_mul_lt floor q r slots hlo (hlo.trans hqr)
    (hbound.trans_le hslots) hclass
  have hqhi : q < floor + 2 * count := by
    by_contra! h
    have hh := Nat.mul_le_mul h (h.trans hqr)
    rw [← pow_two] at hh
    exact (not_lt_of_ge (hcount.trans hh)) hbound
  obtain ⟨a, ha⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hodd
  let i : Fin count := ⟨(q - floor) / 2, by omega⟩
  have hi : floor + 2 * i.val = q := by dsimp [i]; omega
  obtain ⟨d, hd⟩ := hcert i j
  rw [hi] at hd
  unfold pairSlotCovered at hd
  dsimp only at hd
  rw [← hj] at hd
  refine ⟨j, hj, ?_⟩
  rcases hd with hd | hd | hd | hd | hd
  · rcases (Nat.dvd_prime hq).mp hd.2.2 with he | he <;> omega
  · rcases (Nat.dvd_prime hr).mp hd.2.2 with he | he <;> omega
  · omega
  · omega
  · exact hd

/-- The candidates between two cutoffs in a verified partner grid. -/
def pairCandidatesBetween (floor lower limit : ℕ) (candidates : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  candidates.filter fun (q, j) =>
    let product := q * (partnerAtLeast floor q + 6262 * j)
    decide (lower ≤ product ∧ product < limit)

/-- Extend a certified three-prime bound using any covered partner grid.
Only candidates between the old and new cutoffs need moment certificates. -/
theorem quartic_zero_three_prime_product_ge_of_covered_interval
    (floor window count slots lower limit : ℕ) (candidates : List (ℕ × ℕ))
    (hfloor : 2 < floor) (hodd : Odd floor)
    (hcount : window ≤ (floor + 2 * count) ^ 2)
    (hslots : window ≤ floor * (floor + 6262 * slots)) (hlimit : limit ≤ window)
    (hcoverage : ∀ i : Fin count, ∀ j : Fin slots, ∃ d,
      pairSlotCovered floor window candidates (floor + 2 * i.val) j.val d)
    (hprev : ∀ q r : ℕ, q.Prime → r.Prime → q ≤ r → q ≠ 6263 → r ≠ 6263 →
      let n := 6263 * (q * r)
      7 ≤ n → Odd n → n ^ 4 ∣ (∑ i ∈ Finset.Ico 1 n, i ^ (n - 2)) → lower ≤ q * r)
    (hcert : ∀ q j : ℕ, (q, j) ∈ pairCandidatesBetween floor lower limit candidates →
      let r := partnerAtLeast floor q + 6262 * j
      let n := 6263 * (q * r)
      q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Finset.Ico 1 n, i ^ (n - 2))
    (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r)
    (hqne : q ≠ 6263) (hrne : r ≠ 6263) (hqlo : floor ≤ q)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Finset.Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    limit ≤ q * r := by
  by_contra! hlt
  have hlo := hprev q r hq hr hqr hqne hrne hn ho hz
  have hc := quartic_zero_6263_class (6263 * (q * r)) hn ho (dvd_mul_right _ _) hz
  have hleft : 6263 * (q * r) ≡ q * r [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right (q * r)
  obtain ⟨j, he, hj⟩ := mem_pair_candidates_of_slot_coverage floor window count slots q r
    candidates hfloor hodd hcount hslots hq hr hqlo hqr (hlt.trans_le hlimit)
    (hleft.symm.trans hc) hcoverage
  have hm : (q, j.val) ∈ pairCandidatesBetween floor lower limit candidates := by
    apply List.mem_filter.mpr
    refine ⟨hj, ?_⟩
    change decide (lower ≤ q * (partnerAtLeast floor q + 6262 * j.val) ∧
      q * (partnerAtLeast floor q + 6262 * j.val) < limit) = true
    rw [← he]
    exact decide_eq_true ⟨hlo, hlt⟩
  exact hcert q j.val hm hq (he ▸ hr) (he ▸ hz)

end OMA.A284760
