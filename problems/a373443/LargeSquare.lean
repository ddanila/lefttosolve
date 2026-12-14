import problems.a373443.Coverage
import OMAReductions.R_oeis_a373443_R1_H2_R1_H1_R1

/-! A normal form for the large-square branch of A373443.
The cofactor is squarefree even when the repeated prime divides it. -/

namespace A373443LargeSquare
open OMA.S_oeis_a373443

private theorem cofactor {n b r : ℕ} (e : 8*n+1 = b^2*r)
    (h9 : ¬ ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD 9]) :
    r % 8 = 1 ∧ (¬ ∃ x : ℕ, r ≡ x^2 [MOD 9]) ∧ 17 ≤ r := by
  have b8 : b^2 % 8 = 1 := by
    have ho : b%2 = 1 := by
      by_contra he
      have hd : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
      have : 2 ∣ 8*n+1 := e.symm ▸ dvd_mul_of_dvd_left (dvd_pow hd (by decide : 2 ≠ 0)) r
      omega
    rw [Nat.pow_mod]
    have hb : b%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases v : b%8 <;> first | rfl | omega
  have r8 : r%8 = 1 := by
    have h : b^2*r % 8 = 1 := by omega
    rwa [Nat.mul_mod, b8, one_mul, Nat.mod_mod] at h
  have r9 : ¬ ∃ x : ℕ, r ≡ x^2 [MOD 9] := by
    rintro ⟨x,hx⟩
    apply h9
    refine ⟨b*x,?_⟩
    rw [e,mul_pow]
    exact hx.mul_left _
  refine ⟨r8,r9,?_⟩
  by_contra! h
  apply r9
  rcases show r = 1 ∨ r = 9 by omega with h|h
  · exact ⟨1,by rw [h]; decide⟩
  · exact ⟨3,by rw [h]; decide⟩

theorem squarefree {n p r : ℕ} (e : 8*n+1 = p^2*r) (hr : r < 16*p^2)
    (h9 : ¬ ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD 9])
    (large : ∀ q : ℕ, q.Prime → q^2 ∣ 8*n+1 → n < 2*q^4) :
    Squarefree r := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hd
  rw [← pow_two] at hd
  obtain ⟨s,hs⟩ := hd
  have eq : 8*n+1 = (p*q)^2*s := by rw [e,hs]; ring
  have h := (cofactor eq h9).2.2
  have hlt : q^2 < p^2 := by nlinarith
  have hn := large q hq ⟨p^2*s,by rw [eq]; ring⟩
  have hle : q^4 ≤ (p*q)^2 := by
    rw [mul_pow,show q^4 = q^2*q^2 by ring]
    exact Nat.mul_le_mul_right _ hlt.le
  nlinarith

theorem unique {n p r q : ℕ} (e : 8*n+1 = p^2*r) (hp : p.Prime)
    (hr : Squarefree r) (hq : q.Prime) (hd : q^2 ∣ 8*n+1) : q = p := by
  by_contra h
  have hc := (Nat.coprime_primes hq hp).mpr h
  rw [e] at hd
  have hd' := ((hc.pow_left 2).pow_right 2).dvd_of_dvd_mul_left hd
  exact Nat.squarefree_iff_prime_squarefree.mp hr q hq (by rwa [← pow_two])

open OMA.R_oeis_a373443_R1_H2_R1.A373443Bridge

/-- For practical d the bound in Lifts is exact. Divisors used to sum to p-1
must all be coprime to p, so they already divide d. -/
theorem multiplier_iff {p d : ℕ} (hp : p.Prime) (hd : IsPractical d) :
    IsPractical (d*p*p) ↔ p ≤ (∑ i ∈ d.divisors, i) + 1 := by
  constructor
  · intro hm
    have hdp : p ≤ d*p := by simpa using Nat.mul_le_mul_right p hd.1
    have hm' : p-1 < d*p*p := by
      have h := Nat.mul_le_mul_right p hdp
      have hpp : p ≤ p*p := by simpa using Nat.mul_le_mul_right p hp.pos
      have := hp.pos
      omega
    obtain ⟨s,hs,he⟩ := hm.2 _ hm'
    have hsub : s ⊆ d.divisors := by
      intro i hi
      have hle : i ≤ ∑ j ∈ s, j := Finset.single_le_sum (f := id) (by simp) hi
      have hdiv := (Nat.mem_divisors.mp (hs hi)).1
      have hpos := Nat.pos_of_dvd_of_pos hdiv hm.1
      have hc : i.Coprime p := (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hpos (by omega))).symm
      exact Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_right
        (hc.dvd_of_dvd_mul_right hdiv),hd.1.ne'⟩
    have := Finset.sum_le_sum_of_subset (f := id) hsub
    change (∑ i ∈ s, i) ≤ ∑ i ∈ d.divisors, i at this
    omega
  · intro h
    have hd' := pracMul hd hp.pos h
    have hsum : d*p ≤ ∑ i ∈ (d*p).divisors, i := Finset.single_le_sum
      (f := id) (by simp) (Nat.mem_divisors_self _ hd'.1.ne')
    exact pracMul hd' hp.pos (by have := hd.1; nlinarith)

/-- An odd square in the cofactor determines the hexagonal index after scaling. -/
def Lifts (p r : ℕ) : Prop :=
  ∃ d u : ℕ, r = 8*d + u^2 ∧ p*u % 4 = 3 ∧ IsPractical d ∧
    p ≤ (∑ i ∈ d.divisors, i) + 1

theorem lift {n p r : ℕ} (e : 8*n+1 = p^2*r) (hp : p.Prime)
    (h : Lifts p r) : n ∉ S := by
  obtain ⟨d,u,hr,hu,hd,hp'⟩ := h
  have hp2 := (multiplier_iff hp hd).mpr hp'
  let k := (p*u+1)/4
  have hk : p*u+1 = 4*k := by unfold k; omega
  have hk' : 1 ≤ 2*k := by omega
  have eq : 8*n+1 = 8*(d*p*p)+(p*u)^2 := by rw [e,hr]; ring
  intro hn
  apply hn.2
  refine ⟨d*p*p,k,hp2,?_⟩
  have hsq : (p*u)^2 = 8*(k*(2*k-1))+1 := by
    have hu' : p*u = 4*k-1 := by omega
    rw [hu']
    have hk4 : 1 ≤ 4*k := by omega
    nlinarith [Nat.sub_add_cancel hk4, Nat.sub_add_cancel hk',
      congrArg (fun z : ℕ => z^2) (Nat.sub_add_cancel hk4),
      congrArg (fun z : ℕ => k*z) (Nat.sub_add_cancel hk')]
  omega

/-- At each cofactor the possible multipliers now lie in a finite interval. -/
theorem multiplier_bound {n p r : ℕ} (hn : n ∈ S) (e : 8*n+1 = p^2*r)
    (hr : 5 < r) (ho : Odd r) : p^2 < 2^80*r^3 := by
  have h : n < 2^77*r^4 :=
    lt_of_not_ge fun h => A373443Coverage.polynomial hr ho e h hn
  apply Nat.lt_of_mul_lt_mul_right (a := r)
  nlinarith only [e,h]

/-- An equivalent target with both a lower and an upper bound on p². -/
theorem normal_form : OMA.R_oeis_a373443_R1_H2_R1_H1_R1.H2 ↔
    ∀ n ∈ S, ∀ p r : ℕ, p.Prime → 8*n+1 = p^2*r →
      (¬ ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD 9]) →
      Squarefree r → r%8 = 1 → (¬ ∃ x : ℕ, r ≡ x^2 [MOD 9]) →
      17 ≤ r → r < 16*p^2 → p^2 < 2^80*r^3 → ¬ Lifts p r → n ≤ 1332329 := by
  constructor
  · intro h n hn p r hp e h9 hs _ _ _ hr _ _
    refine h n hn h9 ?_ ⟨p,r,hp,e,hr⟩
    intro q hq hd
    rw [unique e hp hs hq hd]
    nlinarith [Nat.mul_le_mul_left (p^2) hr.le]
  · rintro h n hn h9 hl ⟨p,r,hp,e,hr⟩
    obtain ⟨h8,h9',h17⟩ := cofactor e h9
    exact h n hn p r hp e h9 (squarefree e hr h9 hl) h8 h9' h17 hr
      (multiplier_bound hn e (by omega) ⟨r/2,by omega⟩) (fun h => lift e hp h hn)

end A373443LargeSquare

open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1.A373443Bridge in
example : 1980269 ∉ S := by
  apply A373443LargeSquare.lift (p := 101) (r := 1553) (by decide) (by decide)
  exact ⟨2^7,23,by decide,by decide,twoPrac 7,by
    have h : 2^7 ≤ ∑ i ∈ (2^7 : ℕ).divisors, i := Finset.single_le_sum
      (f := id) (by simp) (Nat.mem_divisors_self _ (by decide))
    omega⟩
