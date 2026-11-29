import CircuitMinors

namespace A398490

def chargeLimit : Fin 3 → ℤ := ![3, 3, 2]

private def corner (s : Fin 3 → Bool) (i : Fin 3) : ℤ :=
  if s i then chargeLimit i else -chargeLimit i

private theorem det_corner_left (a b c : Fin 3 → ℤ)
    (ha : ∀ i, |a i| ≤ chargeLimit i) :
    ∃ s : Fin 3 → Bool, |det3 a b c| ≤ |det3 (corner s) b c| := by
  let k : Fin 3 → ℤ := ![b 1*c 2-b 2*c 1, -(b 0*c 2-b 2*c 0), b 0*c 1-b 1*c 0]
  let s : Fin 3 → Bool := fun i => decide (0 ≤ k i)
  have he (x : Fin 3 → ℤ) : det3 x b c = x 0*k 0 + x 1*k 1 + x 2*k 2 := by
    simp [det3, k]
    ring
  have hs (i : Fin 3) : corner s i * k i = chargeLimit i * |k i| := by
    by_cases h : 0 ≤ k i
    · simp [corner, s, h, abs_of_nonneg h]
    · simp [corner, s, h, abs_of_neg (lt_of_not_ge h)]
  have hcoef (i : Fin 3) : |a i*k i| ≤ corner s i*k i := by
    rw [abs_mul, hs]
    exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
  refine ⟨s, ?_⟩
  calc
    |det3 a b c| ≤ |a 0*k 0| + |a 1*k 1| + |a 2*k 2| := by
      rw [he a]
      exact (abs_add_le (a 0*k 0 + a 1*k 1) (a 2*k 2)).trans
        (add_le_add (abs_add_le (a 0*k 0) (a 1*k 1)) le_rfl)
    _ ≤ corner s 0*k 0 + corner s 1*k 1 + corner s 2*k 2 :=
      add_le_add (add_le_add (hcoef 0) (hcoef 1)) (hcoef 2)
    _ ≤ |det3 (corner s) b c| := by rw [← he (corner s)]; exact le_abs_self _

private theorem det_rotate (a b c : Fin 3 → ℤ) : det3 a b c = det3 b c a := by
  unfold det3
  ring

private theorem corner_max :
    ∀ a b c : Fin 3 → Bool, |det3 (corner a) (corner b) (corner c)| ≤ 72 := by
  decide +kernel

/-- The largest absolute minor in the charge box is 72. The determinant
is linear in each column, so its absolute maximum is attained at corners. -/
theorem charge_det_le (a b c : Fin 3 → ℤ)
    (ha : ∀ i, |a i| ≤ chargeLimit i) (hb : ∀ i, |b i| ≤ chargeLimit i)
    (hc : ∀ i, |c i| ≤ chargeLimit i) : |det3 a b c| ≤ 72 := by
  obtain ⟨a', ha'⟩ := det_corner_left a b c ha
  obtain ⟨b', hb'⟩ := det_corner_left b c (corner a') hb
  obtain ⟨c', hc'⟩ := det_corner_left c (corner a') (corner b') hc
  calc
    _ ≤ |det3 (corner a') b c| := ha'
    _ = |det3 b c (corner a')| := by rw [det_rotate (corner a') b c]
    _ ≤ |det3 (corner b') c (corner a')| := hb'
    _ = |det3 c (corner a') (corner b')| := by rw [det_rotate (corner b') c (corner a')]
    _ ≤ |det3 (corner c') (corner a') (corner b')| := hc'
    _ ≤ 72 := corner_max c' a' b'

/-- A four-column circuit of length at least 77 has index at most three. -/
theorem circuit_divisor_le_three (v : Fin 4 → Fin 3 → ℤ)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i)
    (hlen : 77 ≤ ∑ j, primitiveCircuitWeight v j) : circuitDivisor v ≤ 3 := by
  have hminor (j : Fin 4) : (signedMinors v j).natAbs ≤ 72 := by
    have h : |signedMinors v j| ≤ 72 := by
      fin_cases j <;> simp [signedMinors, charge_det_le, hv]
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have h := Nat.mul_le_mul_left (circuitDivisor v) hlen
  rw [Finset.mul_sum] at h
  have hsum : (∑ j : Fin 4, circuitDivisor v * primitiveCircuitWeight v j) ≤ 288 := by
    calc
      _ ≤ ∑ _ : Fin 4, (72 : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [primitiveCircuitWeight, Nat.mul_comm, Nat.div_mul_cancel (circuitDivisor_dvd v j)]
        exact hminor j
      _ = 288 := by decide
  omega

/-- A linear term is maximized at an endpoint even after restricting
the coordinate to its original parity class. -/
theorem parity_endpoint_ge (x B c : ℤ) (hB : 0 < B) (hx : |x| ≤ B) :
    ∃ y : ℤ, y % 2 = x % 2 ∧ (|y| = B ∨ |y| = B-1) ∧ x*c ≤ y*c := by
  let R := if x % 2 = B % 2 then B else B-1
  have hR : 0 ≤ R ∧ R % 2 = x % 2 ∧ |x| ≤ R ∧ (R = B ∨ R = B-1) := by
    unfold R
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0] at hx ⊢
      split <;> omega
    · rw [abs_of_neg (lt_of_not_ge hx0)] at hx ⊢
      split <;> omega
  obtain ⟨h0, hpar, hbound, hend⟩ := hR
  by_cases hc : 0 ≤ c
  · exact ⟨R, hpar, by simpa only [abs_of_nonneg h0] using hend,
      mul_le_mul_of_nonneg_right ((le_abs_self x).trans hbound) hc⟩
  · have hle : -R ≤ x := (abs_le.mp hbound).1
    exact ⟨-R, by omega, by simpa only [abs_neg, abs_of_nonneg h0] using hend,
      mul_le_mul_of_nonpos_right hle (le_of_not_ge hc)⟩

end A398490
