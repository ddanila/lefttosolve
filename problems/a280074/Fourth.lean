import OMAReductions.R_oeis_a280074_R2
import Mathlib

/-!
The fourth-power search and the residual cube problem as explicit
hypotheses. The numerical search is not used as a Lean axiom.
-/

namespace Fourth
open OMA.S_oeis_a280074 OMA.R_oeis_a280074_R2

def Gap : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 15629706728408103441368 →
    ∃ i : Fin 8, ∀ p : ℕ, p.Prime → ¬ p^4 ∣ k+i.val

/-- Only powers of orders 1, 2 and 3 need be considered. Each occurs
at every position. Odd primes used for squares cannot also supply cubes. -/
def Cubes : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < 15629706728408103441368 → 1 ≤ k%16 → k%16 ≤ 8 →
  ∀ p q : Fin 8 → ℕ, Function.Injective p → Function.Injective q →
    (∀ i j, p i = q j → p i = 2) →
    (∀ i, (p i).Prime ∧ (k+i.val).factorization (p i) = 3 ∧
      (q i).Prime ∧ (k+i.val).factorization (q i) = 2 ∧
      (∃ r : ℕ, r.Prime ∧ (k+i.val).factorization r = 1) ∧
      (∀ r : ℕ, (k+i.val).factorization r ≤ 3)) →
    ∃ i : ℕ, i < 8 ∧ sig (k+i) ≠ sig k

private theorem unique_slot {k d : ℕ} {i j : Fin 8} (hd : 8 ≤ d)
    (hi : d ∣ k+i.val) (hj : d ∣ k+j.val) : i = j := by
  apply Fin.ext
  rcases le_total i.val j.val with h | h
  · have hs := Nat.dvd_sub hj hi
    by_contra! hne
    have := Nat.le_of_dvd (by omega) hs
    omega
  · have hs := Nat.dvd_sub hi hj
    by_contra! hne
    have := Nat.le_of_dvd (by omega) hs
    omega

private theorem even_order {x : ℕ} (hx : x ≠ 0) (h : x.factorization 2 = 2) :
    x%8 = 4 := by
  have a : 4 ∣ x :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hx).mpr h.ge
  have b : ¬ 8 ∣ x := fun hd => by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) hx).mp hd
    omega
  omega

private theorem ceiling (gap : Gap) {k : ℕ} (hk : 1 ≤ k)
    (lt : k < 15629706728408103441368)
    (run : ∀ i : ℕ, i < 8 → sig (k+i) = sig k) (i : Fin 8) (r : ℕ) :
    (k+i.val).factorization r ≤ 3 := by
  by_contra! large
  have rp : r.Prime := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime _ bad] at large
    omega
  have rd : r ∣ k+i.val := by
    simpa using (rp.pow_dvd_iff_le_factorization (k := 1) (by omega : k+i.val ≠ 0)).mpr
      (by omega)
  obtain ⟨j,hj⟩ := gap k hk lt.le
  have mem : (k+i.val).factorization r ∈ sig (k+j.val) := by
    rw [run _ j.isLt, ← run _ i.isLt]
    exact Multiset.mem_map.mpr ⟨r, Nat.mem_primeFactors.mpr ⟨rp,rd,by omega⟩, rfl⟩
  obtain ⟨p,hp,eq⟩ := member mem
  exact hj p hp ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))

theorem reduce (gap : Gap) (cubes : Cubes) : H3 := by
  intro k hk lt e he _ p inj data
  by_contra! run
  have low := ceiling gap hk lt run
  have e3 : e = 3 := by
    have h := low 0 (p 0)
    rw [(data 0).2.1] at h
    omega
  subst e
  have avoid (i : Fin 8) : ¬ 16 ∣ k+i.val := by
    intro hd
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 4)
      (by omega : k+i.val ≠ 0)).mp hd
    have := low i 2
    omega
  have lower : 1 ≤ k%16 := by have := avoid 0; simp at this; omega
  have upper : k%16 ≤ 8 := by
    by_contra! h
    exact avoid ⟨16-k%16, by omega⟩ (by simp only; omega)
  let a := (6-k%4)%4
  have ha : a < 8 := by unfold a; omega
  have two : (k+a)%4 = 2 := by unfold a; omega
  have exactOne : (k+a).factorization 2 = 1 := by
    have lo := Nat.prime_two.factorization_pos_of_dvd (by omega : k+a ≠ 0) (by omega)
    have hi : ¬ 2 ≤ (k+a).factorization 2 := by
      rw [← Nat.prime_two.pow_dvd_iff_le_factorization (by omega)]
      norm_num
      omega
    omega
  have one : 1 ∈ sig k := by
    rw [← run a ha]
    exact Multiset.mem_map.mpr ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,by omega⟩,exactOne⟩
  choose q prime eq using fun i => (data i).2.2
  have div (i : Fin 8) : q i ^ 2 ∣ k+i.val :=
    ((prime i).pow_dvd_iff_le_factorization (by omega)).mpr (eq i).ge
  have distinct : Function.Injective q := by
    intro i j h
    by_cases small : q i = 2
    · have a1 := eq i
      have a2 := eq j
      rw [small] at a1
      rw [← h, small] at a2
      have := even_order (by omega) a1
      have := even_order (by omega) a2
      apply Fin.ext
      omega
    have big : 8 ≤ q i ^ 2 :=
      le_trans (by decide : 8 ≤ 3^2) (Nat.pow_le_pow_left (by have := (prime i).two_le; omega) 2)
    exact unique_slot big (div i) (by rw [h]; exact div j)
  have separate (i j : Fin 8) (h : p i = q j) : p i = 2 := by
    by_contra bad
    obtain ⟨hp,ep,_⟩ := data i
    have big : 8 ≤ p i ^ 2 :=
      le_trans (by decide : 8 ≤ 3^2) (Nat.pow_le_pow_left (by have := hp.two_le; omega) 2)
    have hd : p i ^ 2 ∣ k+i.val :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have same : i = j := unique_slot big hd (by rw [h]; exact div j)
    rw [h,same] at ep
    have := eq j
    omega
  obtain ⟨i,hi,ne⟩ := cubes k hk lt lower upper p q inj distinct separate fun i =>
    ⟨(data i).1, (data i).2.1, prime i, eq i, member (by rwa [run _ i.isLt]), low i⟩
  exact ne (run i hi)

#print axioms reduce

end Fourth
