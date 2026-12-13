import OMAReductions.R_oeis_a337366_R1

/-! A bounded CRT search for three nonnegative cubes. -/
namespace CubeWindow

open OMA.R_oeis_a337366_R1

/-- For each d, each modular cube root in the indicated range gives just
one square test. The upper endpoint for z is strictly smaller than d. -/
def Test (N : ℕ) : Prop :=
  ∃ d : ℕ, N ≤ d^3 ∧ d^3 ≤ 4*N ∧
    ∃ z : ℕ, z < d ∧ 3*z^3 ≤ N ∧ z^3 ≡ N [MOD d] ∧
      let q := (N-z^3) / d
      let w := Nat.sqrt ((4*q - d^2) / 3)
      w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q

theorem test_iff_cubes {N : ℕ} (hN : 0 < N) :
    Test N ↔ ∃ x y z : ℕ, N = x^3 + y^3 + z^3 := by
  rw [← test_iff hN]
  constructor
  · rintro ⟨d, -, -, z, -, hz, hmod, htest⟩
    exact ⟨z, hz, d, Nat.mem_divisors.mpr
      ⟨(Nat.modEq_iff_dvd' (by omega : z^3 ≤ N)).mp hmod, by omega⟩, htest⟩
  rintro ⟨z, hz, d, hd, ht⟩
  let q := (N-z^3) / d
  let w := Nat.sqrt ((4*q - d^2) / 3)
  obtain ⟨hw, he⟩ : w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q := ht
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hq : d*q = N-z^3 := Nat.mul_div_cancel' hdiv
  have pos : 0 < d := Nat.pos_of_dvd_of_pos hdiv (by omega)
  have heq : d^3 + 3*d*w^2 = 4*(N-z^3) := by
    rw [← hq, show 4*(d*q) = d*(4*q) by ring, ← he]
    ring
  refine ⟨d, ?_, by omega, z, by omega, hz,
    (Nat.modEq_iff_dvd' (by omega : z^3 ≤ N)).mpr hdiv, ⟨hw, he⟩⟩
  have hl : 3*d*w^2 + 4*z^3 ≤ 3*d^3 := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hw
    rw [hu]
    ring_nf
    omega
  omega

end CubeWindow
#print axioms CubeWindow.test_iff_cubes
