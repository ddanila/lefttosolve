import A394500AnalyticCutoff
import A394500ProgressionEstimate

namespace A394500

/-- Above the cutoff only the progression estimate (including its exceptional
zero allowance) is needed. The witness matches exact_H4_of_prime_lt_primorial. -/
theorem large_base_witness {q a : ℕ} (hmin : 32768 ≤ q) (hq : q.Prime) (ha : a < q ^ 2)
    (hθ : let x : ℝ := primorial (q - 1)
          let u := Real.sqrt (Real.log x / 9.645908801)
          let φ : ℝ := Nat.totient (q ^ 2)
          let e := Real.exp (-(40 / (Real.sqrt q * (Real.log q) ^ 2)) * Real.log x)
          x / φ - 1.012 * x * e / φ - 1.4579 * x * u * Real.exp (-u)
            - 1.001 * Real.sqrt x < thetaAP (q ^ 2) a x) :
    ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧ p < primorial (q - 1) := by
  let x : ℝ := primorial (q - 1)
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (primorial_pos (q - 1))
  obtain ⟨hsize, hy⟩ := chebyshev_cutoff hq hmin
  have hm : (14369 : ℝ) ≤ q := by exact_mod_cast (by omega : 14369 ≤ q)
  have herr := progression_errors_lt_one hm (lt_of_lt_of_le zero_lt_one hx) hy hsize
  obtain ⟨p,hp,hmod,hbound⟩ := prime_of_progression_estimate hq hx le_rfl hθ herr
  refine ⟨p,hp,?_,prime_lt_primorial_of_le (by omega) hp ?_⟩
  · exact (show p % q ^ 2 = a % q ^ 2 from hmod).trans (Nat.mod_eq_of_lt ha)
  · dsimp [x] at hbound
    exact_mod_cast hbound

#print axioms large_base_witness

end A394500
