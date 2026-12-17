import OMAReductions.R_oeis_a261304_R1
namespace A261304
open OMA.S_oeis_a261304 (a)
open OMA.R_oeis_a261304_R1

def D (n : ℕ) := 4 * a n + (4 * n + 3)
def g (n : ℕ) := Nat.gcd (a n) (4*n+3)
def energy (B n : ℕ) := (4*n+3 - a n) + 5 * (a n % (D n).minFac) + 5*B + 4

private theorem unit (B n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) (hg : g n = 1) :
    energy B (n+1) = energy B n := by
  unfold g at hg
  have he := step n hn ha
  have hd : D (n+1) = D n := by
    unfold D
    rw [candidate_step n hn ha, hg]
    simp
  have hm : 1 < D n := by unfold D; omega
  have hp := Nat.minFac_prime (show D n ≠ 1 by omega)
  have nz : a n % (D n).minFac ≠ 0 := by
    intro hz
    have h := gcd_candidate _ n _ (Nat.dvd_of_mod_eq_zero hz) (Nat.minFac_dvd (D n))
    rw [hg] at h
    exact hp.not_dvd_one h
  have hr : a (n+1) % (D n).minFac + 1 = a n % (D n).minFac := by
    have eq : a (n+1) + 1 = a n := by omega
    have h := Nat.mod_add_mod (a (n+1)) (D n).minFac 1
    rw [eq] at h
    have lt := Nat.mod_lt (a (n+1)) hp.pos
    rcases lt_or_eq_of_le (show a (n+1) % (D n).minFac + 1 ≤ (D n).minFac by omega) with l|e
    · rwa [Nat.mod_eq_of_lt l] at h
    · rw [e, Nat.mod_self] at h
      omega
  have := remainder_lt n hn
  unfold energy
  rw [hd]
  omega

private theorem double (B n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n)
    (hb : (D (n+1)).minFac ≤ B) : energy B (n+1) ≤ 2 * energy B n := by
  have ht := remainder_lt n hn
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt ht)
    (Nat.dvd_sub (Nat.gcd_dvd_right (a n) (4*n+3)) (Nat.gcd_dvd_left _ _))
  have hm := Nat.mod_lt (a (n+1)) (Nat.minFac_pos (D (n+1)))
  have he := step n hn ha
  unfold energy
  omega

def jumps (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => jumps s i + if g (s+1+i) = 1 then 0 else 1

private theorem block (s B i : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hB : 20*s+19 ≤ B^2)
    (pos : ∀ j < i, 0 < a (s+1+j)) :
    D (s+1+i) ≤ B^2 ∧
    (¬ (D (s+1+i)).Prime → energy B (s+1+i) ≤ (10*B+8)*2^jumps s i) := by
  induction i with
  | zero =>
    have h : a (s+1+0) = 4*s+3 := restart s hs hz
    have bound : D (s+1+0) ≤ B^2 := by unfold D; omega
    refine ⟨bound, fun hc => ?_⟩
    have hb := minFac_le_of_le_sq (by unfold D; omega) hc bound
    have hm := Nat.mod_lt (a (s+1+0)) (Nat.minFac_pos (D (s+1+0)))
    simp only [energy, jumps, pow_zero, mul_one]
    omega
  | succ i ih =>
    obtain ⟨bound, prev⟩ := ih (fun j hj => pos j (by omega))
    let n := s+1+i
    have hn : 1 ≤ n := by omega
    have ha : 0 < a n := pos i (by omega)
    have hd : D (n+1) = D n - 4*(g n - 1) := candidate_step n hn ha
    change D n ≤ B^2 at bound
    have hb : D (n+1) ≤ B^2 := by omega
    refine ⟨hb, fun hc => ?_⟩
    change ¬ (D (n+1)).Prime at hc
    have hc' : ¬ (D n).Prime := by
      intro hp
      have hgd : g n ∣ D n := gcd_dvd_candidate _ _
      rcases (Nat.dvd_prime hp).mp hgd with h|h
      · rw [h] at hd
        exact hc (by simpa [hd] using hp)
      · have hl : g n ≤ a n := Nat.gcd_le_left _ ha
        unfold D at h
        omega
    have old := prev hc'
    rw [jumps]
    by_cases h : g (s+1+i) = 1
    · rw [if_pos h, Nat.add_zero]
      exact (unit B n hn ha h).le.trans old
    · rw [if_neg h, pow_succ, ← mul_assoc, mul_comm _ 2]
      exact (double B n hn ha (minFac_le_of_le_sq (by unfold D; omega) hc hb)).trans
        (Nat.mul_le_mul_left 2 old)

/-- Consecutive zeros with a composite exit require logarithmically many jumps. -/
theorem necessary (s i : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (pos : ∀ j < i, 0 < a (s+1+j)) (exit : a (s+1+i) = 0)
    (bad : ¬ (4*(s+1+i)+3).Prime) :
    let B := (20*s+19).sqrt + 1
    4*(s+1+i)+3 + 5*B + 4 ≤ (10*B+8)*2^jumps s i := by
  let B := (20*s+19).sqrt + 1
  have hb : 20*s+19 ≤ B^2 := by
    rw [pow_two]
    exact (Nat.lt_succ_sqrt _).le
  have hc : ¬ (D (s+1+i)).Prime := by simpa [D, exit] using bad
  have h := (block s B i hs hz hb pos).2 hc
  simpa [energy, exit, B] using h

#print axioms necessary
end A261304
