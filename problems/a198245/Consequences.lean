import Examples
import OMAReductions.R_oeis_a198245_R1_H2_R1_H2_R1

/-! A family separating the existence of an Euler divisor from global vanishing.
A separate finite threshold from one large Euler witness. -/
namespace Vandiver

theorem bad (k : ℕ) : quarter (149 * 7^(k+1)) ≠ 0 := by
  let n := 149 * 7^(k+1)
  have hn : Odd n :=
    (show Odd (149 : ℕ) from ⟨74, by decide⟩).mul
      ((show Odd (7 : ℕ) from ⟨3, by decide⟩).pow)
  have h7 : (7 : ℕ).Prime := by decide
  have dv : 7 ∣ n := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  intro h
  have w := (local_test h7 (by decide) hn dv).mp (by rw [show quarter n = 0 from h, map_zero])
  rcases w with good | ⟨q,hq,e⟩
  · have a := (vanishes h7 (by decide)).mp good
    let : Fact (Nat.Prime 7) := ⟨h7⟩
    have nz : Intervals.total 7 (7/4) ≠ 0 := by
      norm_num [Intervals.total, Finset.sum_range_succ]
    exact nz a
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp hq
  obtain ⟨hq,d,_⟩ := Nat.mem_primeFactors.mp m
  rcases hq.dvd_mul.mp d with left | right
  · have eq := (Nat.prime_dvd_prime_iff_eq hq prime149).mp left
    subst q
    exact (by unfold Edge; decide +kernel : ¬ Edge 7 149) e
  exact ne ((Nat.prime_dvd_prime_iff_eq hq h7).mp (hq.dvd_of_dvd_pow right))

theorem counterexamples : Set.Infinite {n : ℕ | 45 < n ∧ Odd n ∧ n.Coprime 6 ∧
    (∃ p : ℕ, Good p ∧ p ∣ n) ∧ quarter n ≠ 0} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  have g : b < 7^(b+1) := by
    have := Nat.lt_two_pow_self (n := b+1)
    exact lt_trans (show b < b+1 by omega)
      (lt_of_lt_of_le this (Nat.pow_le_pow_left (by decide) _))
  have o : Odd (149 * 7^(b+1) : ℕ) := (show Odd (149 : ℕ) from ⟨74, by decide⟩).mul
    ((show Odd (7 : ℕ) from ⟨3, by decide⟩).pow)
  have c := (by decide : Nat.Coprime 149 6).mul_left
    ((by decide : Nat.Coprime 7 6).pow_left (b+1))
  exact ⟨149 * 7^(b+1), ⟨by omega, o, c, ⟨149, good149, dvd_mul_right _ _⟩, bad b⟩, by omega⟩

theorem threshold {p B : ℕ} (hp : p.Prime) : p.Coprime B.factorial ↔ B < p := by
  refine ⟨fun h => ?_, hp.coprime_factorial_of_lt⟩
  by_contra! hle
  have hd := Nat.dvd_gcd (dvd_refl p) (Nat.dvd_factorial hp.pos hle)
  rw [h.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

theorem hits {p : ℕ} (hp : Good p) (h : 3 < p) : quarter p = 0 := by
  have t := hp.1
  apply (squarefree (t.odd_of_ne_two (by omega)) _ t.squarefree).mpr
  · rw [Nat.Prime.primeFactors t]
    intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    exact Or.inl hp
  · simpa [t.primeFactors] using h

theorem window (B : ℕ) (hb : B < 17613227) :
    ∃ n : ℕ, 45 < n ∧ Odd n ∧ n.Coprime B.factorial ∧ quarter n = 0 :=
  ⟨17613227, by decide, ⟨8806613, by decide⟩, (threshold prime17613227).mpr hb,
    hits good17613227 (by decide)⟩

theorem finite_step : OMA.R_oeis_a198245_R1_H2_R1_H2_R1.H1 := by
  intro B _ hb
  exact window B (by omega)

#print axioms Vandiver.counterexamples
#print axioms Vandiver.window
#print axioms Vandiver.finite_step
end Vandiver
