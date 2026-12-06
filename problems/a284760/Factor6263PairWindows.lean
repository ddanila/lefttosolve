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

end OMA.A284760
