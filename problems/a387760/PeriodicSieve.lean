import Mathlib

namespace A387760
set_option exponentiation.threshold 5040

def moduli : List ℕ :=
  [5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 97, 113, 127,
   181, 193, 211, 241, 271, 281, 337, 421, 547, 577, 631, 673, 757, 769,
   883, 1009, 1051, 1093, 1181]

def survives (r : ℕ) : Bool :=
  moduli.all fun p => decide ((64 * 3^r) % p ≠ 1 ∧ (64 * 3^r + 1) % p ≠ 0)

def survivingResidues : List ℕ := (List.range 5040).filter survives

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem surviving_count : survivingResidues.length = 756 := by decide

private theorem modulus_properties (p : ℕ) (hp : p ∈ moduli) :
    2 ≤ p ∧ p ≤ 1181 ∧ 3^5040 ≡ 1 [MOD p] := by
  simp only [moduli, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem period (k p : ℕ) (hp : 3^5040 ≡ 1 [MOD p]) :
    64 * 3^k ≡ 64 * 3^(k%5040) [MOD p] := by
  apply Nat.ModEq.mul_left
  calc
    3^k = 3^(k%5040)*(3^5040)^(k/5040) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 3^(k%5040)*1^(k/5040) [MOD p] := (hp.pow _).mul_left _
    _ = _ := by simp

/-- Beyond the reduction's finite prefix, primality of both terms forces
membership in the 756 surviving classes modulo 5040. -/
theorem twin_primes_require_survivor {k : ℕ} (hk : 256 < k)
    (hminus : (64*3^k-1).Prime) (hplus : (64*3^k+1).Prime) :
    k % 5040 ∈ survivingResidues := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), List.all_eq_true.mpr ?_⟩
  intro p hp
  obtain ⟨hp2, hpmax, hpperiod⟩ := modulus_properties p hp
  have he := period k p hpperiod
  have hlarge : 1182 < 64*3^k := by
    have hpow : 3^3 ≤ (3:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    omega
  apply decide_eq_true
  constructor
  · intro hm
    have h1 : (64 * 3^k) % p = 1 := Eq.trans he hm
    have hdm := Nat.div_add_mod (64*3^k) p
    have hd : p ∣ 64*3^k-1 := ⟨(64*3^k)/p, by omega⟩
    exact Nat.not_prime_of_dvd_of_lt hd hp2 (by omega) hminus
  · intro hm
    have he' := he.add_right 1
    have hd : p ∣ 64*3^k+1 := Nat.dvd_of_mod_eq_zero (Eq.trans he' hm)
    exact Nat.not_prime_of_dvd_of_lt hd hp2 (by omega) hplus

#print axioms surviving_count
#print axioms twin_primes_require_survivor

end A387760
