import ChirpScreen
import PackedProduct

namespace OMA.A284760

open Finset Polynomial

def primeSquareBase (p m : ℕ) : ℕ := (2 * m) * (p ^ 2 - 1) ^ 2 + 1

/-- Pack the coefficients beginning at the first square-test row. -/
def primeSquarePacked (p m g : ℕ) (hg : g.Coprime (p ^ 2)) : ℕ :=
  let q := p ^ 2
  let base := primeSquareBase p m
  let u := npowBinRec (2 * p) (ZMod.unitOfCoprime g hg)
  let r := 3 * (p - 1)
  let w : ℕ → ZMod q := fun i =>
    let x := (npowBinRec i (g : ZMod p)).val
    npowBinRec r (x : ZMod q) + npowBinRec r ((p - x : ℕ) : ZMod q)
  let product := packCoefficients q m base (chirpLeft u m w) *
    packCoefficients q (2 * m - 1) base (chirpRight u m)
  product / npowBinRec (m - 1) base

/-- Return the row indices that pass the prime square filter. -/
def primeSquareRows (p m g : ℕ) (hg : g.Coprime (p ^ 2)) : List ℕ :=
  zeroDigitRows (p ^ 2) (primeSquareBase p m) m 0 (primeSquarePacked p m g hg)

/-- The executable shortlist agrees with the full moment modulo p². -/
theorem mem_primeSquareRows_iff (p m j g : ℕ) [Fact p.Prime] (hj : j < m)
    (hcard : 2 * m + 1 = p) (horder : orderOf (g : ZMod p) = p - 1)
    (hg : g.Coprime (p ^ 2)) :
    j ∈ primeSquareRows p m g hg ↔
      (∑ i ∈ Ico 1 p, (i : ZMod (p ^ 2)) ^ (3 * (p - 1) + 2 * p * j)) = 0 := by
  let q := p ^ 2
  let base := (2 * m) * (q - 1) ^ 2 + 1
  let u := ZMod.unitOfCoprime g hg ^ (2 * p)
  let r := 3 * (p - 1)
  let x : ℕ → ℕ := fun i => ((g : ZMod p) ^ i).val
  let w : ℕ → ZMod q := fun i => (x i : ZMod q) ^ r + ((p - x i : ℕ) : ZMod q) ^ r
  have hbase : (m - 1 + j + 1) * (q - 1) ^ 2 < base := by
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨_, hx, hgen, hinj⟩ := prime_chirp_generator p m g (by omega) hcard horder
  have hc := prime_chirp_coeff_eq_zero p m j r g hj hg x hcard hx hinj hgen
  dsimp only at hc
  rw [← chirp_left_polynomial u m w] at hc
  simp only [primeSquareRows, primeSquarePacked, npowBinRec_eq_pow, mem_zeroDigitRows_iff, Nat.zero_le, Nat.zero_add, hj,
    true_and, Nat.sub_zero, Nat.div_div_eq_div_mul, ← pow_add]
  change ((packCoefficients q m base (chirpLeft u m w) *
      packCoefficients q (2 * m - 1) base (chirpRight u m) / base ^ (m - 1 + j) % base) % q = 0) ↔ _
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff,
    packed_modular_product_coeff q m (2 * m - 1) base (m - 1 + j) _ _ hbase]
  exact hc.symm

end OMA.A284760
