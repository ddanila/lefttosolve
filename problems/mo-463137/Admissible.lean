import OMAStatements.S_mo_463137

namespace OMA.R_mo_463137_R1

open OMA.S_mo_463137

/-- It suffices to find infinitely many prime values in a single family whose
constant term has no common prime divisor with the modulus. -/
def H1 : Prop :=
  ∃ m r : ℕ, 2 ≤ m ∧ r < m ∧ Nat.Coprime (r ^ m / m) m ∧
    {t : ℕ | 0 < t ∧ Nat.Prime (value m r t)}.Infinite

/-- Strict growth transfers infinitely many prime inputs to infinitely many distinct primes. -/
def H2 : Prop := ∀ m r : ℕ, 2 ≤ m → StrictMono (value m r)

private theorem value_add (m r t : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, value m r t = r ^ m / m + m * k := by
  let f (i : ℕ) := (m*t)^i * r^(m-i) * m.choose i
  have hd : m ^ 2 ∣ ∑ i ∈ Finset.range m, f (i+1) := by
    apply Finset.dvd_sum
    intro i hi
    cases i with
    | zero =>
      simp only [zero_add, f, pow_one, Nat.choose_one_right]
      exact ⟨t * r^(m-1), by ring⟩
    | succ i =>
      have h : m ^ 2 ∣ (m*t)^(i+1+1) := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow m (by omega)) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  have e : (m*t+r)^m = r^m + m*(m*k) := by
    rw [add_pow, Finset.sum_range_succ']
    change (∑ i ∈ Finset.range m, f (i+1)) + f 0 = _
    rw [hk]
    simp [f]
    ring
  unfold value
  rw [e, Nat.add_mul_div_left _ _ hm]

theorem value_strict (m r : ℕ) (hm : 2 ≤ m) : StrictMono (value m r) := by
  apply strictMono_nat_of_lt_succ
  intro t
  have h : (m*t+r)^m + m ≤ (m*(t+1)+r)^m := calc
    _ ≤ (m*t+r)^m + m^m := Nat.add_le_add_left
      (by simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by omega : 1 ≤ m)) _
    _ ≤ ((m*t+r)+m)^m := pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by omega)
    _ = _ := by congr 1; ring
  have h' := Nat.div_le_div_right (c := m) h
  unfold value
  rw [show (m*t+r)^m + m = (m*t+r)^m + m*1 by simp, Nat.add_mul_div_left _ _ (by omega)] at h'
  omega

theorem necessary : type_of% @OMA.S_mo_463137.main → H1 := by
  rintro ⟨⟨m,r,hm,hr,hinf⟩, _⟩
  refine ⟨m,r,hm,hr,?_,hinf⟩
  by_contra h
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (r^m/m) m ≠ 1 from h)
  have hc := hpg.trans (Nat.gcd_dvd_left (r^m/m) m)
  have hd := hpg.trans (Nat.gcd_dvd_right (r^m/m) m)
  have hsub : {t : ℕ | 0 < t ∧ Nat.Prime (value m r t)} ⊆ {t | value m r t = p} := by
    intro t ht
    obtain ⟨k,hk⟩ := value_add m r t (by omega)
    have hdiv : p ∣ value m r t := hk ▸ dvd_add hc (dvd_mul_of_dvd_left hd k)
    exact (Nat.prime_dvd_prime_iff_eq hp ht.2).mp hdiv |>.symm
  have hs : Set.Subsingleton {t : ℕ | value m r t = p} :=
    fun a ha b hb => (value_strict m r hm).injective (ha.trans hb.symm)
  exact hinf (hs.finite.subset hsub)

theorem main : H1 → H2 → type_of% @OMA.S_mo_463137.main := by
  rintro ⟨m,r,hm,hr,_,hinf⟩ hmono
  refine ⟨⟨m,r,hm,hr,hinf⟩,?_⟩
  apply (hinf.image (hmono m r hm).injective.injOn).mono
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨ht.2, m,r,t,hm,hr,rfl⟩

end OMA.R_mo_463137_R1
