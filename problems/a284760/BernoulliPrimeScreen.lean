import PackedBernoulliInput

namespace OMA.A284760

open Finset

/-- Convert the Bernoulli index back to the admissible cube exponent. -/
def bernoulliCubeExponent (p r : ℕ) : ℕ :=
  p * ((r + 3) % (p - 1)) - 3

/-- The only cube tests needed after a Bernoulli check are its positive even zero rows. -/
def bernoulliCandidateRows (p base coefficients : ℕ) : List ℕ :=
  (zeroDigitRows p base (p - 2) 0 coefficients).filter
    (fun r => decide (2 ≤ r ∧ r % 2 = 0))

/-- Read just the digits of one candidate window. -/
def bernoulliCandidateWindow (p base start count coefficients : ℕ) : List ℕ :=
  (zeroDigitRows p base count start
    (coefficients / base ^ start % base ^ count)).filter (fun r => decide (2 ≤ r ∧ r % 2 = 0))

theorem bernoulliCandidateWindow_add (p base start n m coefficients : ℕ) :
    bernoulliCandidateWindow p base start (n + m) coefficients =
      bernoulliCandidateWindow p base start n coefficients ++
        bernoulliCandidateWindow p base (start + n) m coefficients := by
  simp only [bernoulliCandidateWindow, zeroDigitRows_mod_pow, zeroDigitRows_add,
    Nat.div_div_eq_div_mul, ← pow_add, List.filter_append]

theorem bernoulliCandidateWindow_join (p base start n m coefficients : ℕ)
    (low high : List ℕ)
    (hl : bernoulliCandidateWindow p base start n coefficients = low)
    (hh : bernoulliCandidateWindow p base (start + n) m coefficients = high) :
    bernoulliCandidateWindow p base start (n + m) coefficients = low ++ high := by
  rw [bernoulliCandidateWindow_add, hl, hh]

theorem bernoulliCandidateWindow_at_zero (p base coefficients : ℕ) :
    bernoulliCandidateWindow p base 0 (p - 2) coefficients =
      bernoulliCandidateRows p base coefficients := by
  simp only [bernoulliCandidateWindow, bernoulliCandidateRows, pow_zero, Nat.div_one,
    zeroDigitRows_mod_pow]

def bernoulliCubeRowCheck (p r : ℕ) : Bool :=
  decide ((∑ i ∈ range p, modularPower (p ^ 3) i (bernoulliCubeExponent p r)) % p ^ 3 ≠ 0)

def bernoulliPrimeCheck (p base coefficients : ℕ) : Bool :=
  (bernoulliCandidateRows p base coefficients).all (bernoulliCubeRowCheck p)

private theorem cube_residue_zero_of_dvd (p k : ℕ)
    (h : (p : ℤ) ^ 3 ∣ rangeMoment ℤ p k) :
    (∑ i ∈ range p, modularPower (p ^ 3) i k) % p ^ 3 = 0 := by
  let residue := (∑ i ∈ range p, modularPower (p ^ 3) i k) % p ^ 3
  have he := scaled_moment_eq_of_modular_sum p 0 3 k residue rfl
  change (p : ZMod (p ^ 3)) ^ 0 * _ = _ at he
  simp only [pow_zero, one_mul] at he
  rw [← Nat.cast_pow] at h
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  change Int.castRingHom (ZMod (p ^ 3)) _ = 0 at hm
  simp only [rangeMoment, map_sum, map_pow, map_natCast] at hm
  change rangeMoment (ZMod (p ^ 3)) p k = 0 at hm
  rw [he, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hm
  simpa only [residue, Nat.mod_mod] using hm

/-- The coprime branch needs only the zero rows whose reduced
index plus three is coprime to p−1. -/
def bernoulliPrimeCoprimeRows (p base coefficients : ℕ) : List ℕ :=
  (bernoulliCandidateRows p base coefficients).filter
    (fun r => decide ((r + 3).Coprime (p - 1)))

def bernoulliPrimeCoprimeCheck (p base coefficients : ℕ) : Bool :=
  (bernoulliPrimeCoprimeRows p base coefficients).all (bernoulliCubeRowCheck p)

private theorem not_quartic_zero_of_bernoulli_prime_rows (n p base coefficients : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hcoeff : ∀ i < p - 2,
      ((coefficients / base ^ i % base : ℕ) : ZMod p) = bernoulliModCoeff p i)
    (hcheck : ∀ r ∈ bernoulliCandidateRows p base coefficients, n ≡ r + 3 [MOD p - 1] →
      bernoulliCubeRowCheck p r = true) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  let r := (n - 3) % (p - 1)
  obtain ⟨hl, hh, heven, hnum⟩ := quartic_zero_bernoulli_index n p hn ho hp hpn hd
  change 2 ≤ r at hl
  change r ≤ p - 3 at hh
  have hrlt : r < p - 2 := by omega
  have hz : ((coefficients / base ^ r % base : ℕ) : ZMod p) = 0 :=
    (hcoeff r hrlt).trans (bernoulliModCoeff_eq_zero_of_num_dvd p r hnum)
  have hrow : r ∈ zeroDigitRows p base (p - 2) 0 coefficients := by
    apply (mem_zeroDigitRows_iff _ _ _ _ _ _).mpr
    exact ⟨Nat.zero_le _, by simpa using hrlt, by
      simpa only [Nat.sub_zero] using
        Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)⟩
  have hmem : r ∈ bernoulliCandidateRows p base coefficients := by
    exact List.mem_filter.mpr ⟨hrow, decide_eq_true ⟨hl, Nat.even_iff.mp heven⟩⟩
  obtain ⟨t, htodd, htmod, hc⟩ :=
    admissible_prime_cube_class_of_quartic_zero n p hn ho hp hpn hd
  have htlt := t.isLt
  have hpodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at htodd hpodd
  have htlt' : t.val < p - 1 := by omega
  have hrmod : n - 3 ≡ r [MOD p - 1] := by
    change r = r % (p - 1)
    exact (Nat.mod_eq_of_lt (by omega : r < p - 1)).symm
  have hnr := hrmod.add_right 3
  rw [show n - 3 + 3 = n by omega] at hnr
  have ht := htmod.symm.trans hnr
  change t.val % (p - 1) = (r + 3) % (p - 1) at ht
  rw [Nat.mod_eq_of_lt htlt'] at ht
  have hk : p * t.val - 3 = bernoulliCubeExponent p r := by
    unfold bernoulliCubeExponent
    rw [ht]
  have hnonzero := of_decide_eq_true (hcheck r hmem hnr)
  exact hnonzero (cube_residue_zero_of_dvd p (bernoulliCubeExponent p r) (hk ▸ hc))

/-- A checked Bernoulli vector and its cube shortlist exclude the prime factor. -/
theorem not_quartic_zero_of_bernoulli_prime_check (n p base coefficients : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hcoeff : ∀ i < p - 2,
      ((coefficients / base ^ i % base : ℕ) : ZMod p) = bernoulliModCoeff p i)
    (hcheck : bernoulliPrimeCheck p base coefficients = true) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) :=
  not_quartic_zero_of_bernoulli_prime_rows n p base coefficients hn ho hp hpn hcoeff
    (fun r hr _ => List.all_eq_true.mp hcheck r hr)

/-- A coprime predecessor lets the Bernoulli certificate omit cube
checks at every nonunit cofactor residue. -/
theorem not_quartic_zero_of_bernoulli_prime_coprime_check
    (n p base coefficients : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n) (hcop : n.Coprime (p - 1))
    (hcoeff : ∀ i < p - 2,
      ((coefficients / base ^ i % base : ℕ) : ZMod p) = bernoulliModCoeff p i)
    (hcheck : bernoulliPrimeCoprimeCheck p base coefficients = true) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_bernoulli_prime_rows n p base coefficients hn ho hp hpn hcoeff
  intro r hr hrmod
  have hc : (r + 3).Coprime (p - 1) := hrmod.gcd_eq.symm.trans hcop
  exact List.all_eq_true.mp hcheck r (List.mem_filter.mpr ⟨hr, decide_eq_true hc⟩)

end OMA.A284760
