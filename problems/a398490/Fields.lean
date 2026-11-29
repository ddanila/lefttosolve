import ChordRoots

namespace A398490

private def shortNorm : Fin 3 → ℕ := ![5, 17, 25]

/-- The primes 5, 17, and 181 must each have a nonzero square root of −d
modulo that prime if the competing circuit has full rank. -/
def SplitTest (d p : ℕ) : Bool :=
  (List.range p).any fun a => a != 0 && (a * a + d) % p == 0

theorem splitTest_of_root {d p a : ℕ} (ha : a < p) (ha0 : a ≠ 0)
    (h : (a * a + d) % p = 0) : SplitTest d p = true := by
  unfold SplitTest
  exact List.any_eq_true.mpr ⟨a, List.mem_range.mpr ha, by simp [ha0, h]⟩

/-- Every prime in a primitive denominator has a nonzero root of `-d`
when the chord belongs to a squarefree class. -/
theorem splitTest_of_primitive_denominator {a b d M p : ℕ}
    (hd : Squarefree d) (hp : p.Prime) (hM : 0 < M) (hpM : p ∣ M)
    (hcop : a.Coprime b) (hnorm : a^2 + d * b^2 = M^2) :
    SplitTest d p = true := by
  obtain ⟨r, _, hr, _⟩ := primitive_chord_root hM hcop hnorm
  have hroot : M^2 ∣ r*r+d := Nat.dvd_of_mod_eq_zero hr
  have hpow : p^2 ∣ M^2 := pow_dvd_pow_of_dvd hpM 2
  have hr0 : r % p ≠ 0 := by
    intro hz
    have hrp : p ∣ r := Nat.dvd_of_mod_eq_zero hz
    have hrr : p*p ∣ r*r := mul_dvd_mul hrp hrp
    have hpd : p*p ∣ d := (Nat.dvd_add_iff_right hrr).mpr
      (by simpa only [pow_two] using hpow.trans hroot)
    exact (Nat.squarefree_iff_prime_squarefree.mp hd p hp) hpd
  apply splitTest_of_root (Nat.mod_lt r hp.pos) hr0
  have hrp : p ∣ r*r+d := (hpM.trans (dvd_pow_self M (by decide))).trans hroot
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using Nat.mod_eq_zero_of_dvd hrp

def candidateFields : Finset ℕ := {1, 59, 154, 219, 429, 1131, 2211, 2491}

private def fieldFrom (i : Fin 3) (a b : ℕ) : ℕ :=
  ((2 * shortNorm i)^2 - a^2) / b^2

private theorem finite_field_check :
    ∀ (i : Fin 3) (a : Fin 50) (b : Fin 51),
      a.val < 2 * shortNorm i → 0 < b.val →
      b.val^2 ∣ (2 * shortNorm i)^2 - a.val^2 →
      Squarefree (fieldFrom i a.val b.val) →
      SplitTest (fieldFrom i a.val b.val) 5 = true →
      SplitTest (fieldFrom i a.val b.val) 17 = true →
      SplitTest (fieldFrom i a.val b.val) 181 = true →
      fieldFrom i a.val b.val ∈ candidateFields := by
  decide +kernel

/-- The three short norms leave eight possible squarefree classes,
including the Gaussian class. -/
theorem mem_candidateFields {M a b d : ℕ} (hM : M = 5 ∨ M = 17 ∨ M = 25)
    (hb : 0 < b) (hd : Squarefree d) (hnorm : a^2 + d * b^2 = (2 * M)^2)
    (h5 : SplitTest d 5 = true) (h17 : SplitTest d 17 = true)
    (h181 : SplitTest d 181 = true) : d ∈ candidateFields := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hM' : M ≤ 25 := by rcases hM with h | h | h <;> omega
  have hb2 : b^2 ≤ d * b^2 := by
    simpa using Nat.mul_le_mul_right (b^2) (Nat.one_le_iff_ne_zero.mpr hdpos.ne')
  have hal : a < 2 * M := by
    by_contra! h
    have ha2 := Nat.pow_le_pow_left h 2
    have hp : 0 < d * b^2 := by positivity
    omega
  have hbl : b ≤ 2 * M := by
    by_contra! hh
    have hlt : (2 * M)^2 < b^2 := by gcongr
    omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, shortNorm i = M := by
    rcases hM with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let fa : Fin 50 := ⟨a, by omega⟩
  let fb : Fin 51 := ⟨b, by omega⟩
  have hdiff : (2 * M)^2 - a^2 = d * b^2 := by omega
  have he : fieldFrom i fa.val fb.val = d := by
    unfold fieldFrom
    change ((2 * shortNorm i)^2 - a^2) / b^2 = d
    rw [hi, hdiff, Nat.mul_div_cancel]
    positivity
  have hdiv : fb.val^2 ∣ (2 * shortNorm i)^2 - fa.val^2 := by
    change b^2 ∣ (2 * shortNorm i)^2 - a^2
    rw [hi, hdiff]
    exact dvd_mul_left _ _
  rw [← he]
  exact finite_field_check i fa fb (by simpa [fa, hi] using hal) hb hdiv
    (he.symm ▸ hd) (he.symm ▸ h5) (he.symm ▸ h17) (he.symm ▸ h181)

end A398490
