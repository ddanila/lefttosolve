import OMAReductions.R_oeis_a227627_R1
import Mathlib

/-!
The quintuple expansion, monotonicity and divisibility under scaling
are adapted from @Chihiro-g, A227627 desk #141367. The Cassini calculation
uses the same sign recurrence as their power-of-five notes. Here we strip
all old primes simultaneously and characterize exactly when that operation
leaves the entire quotient.
-/

namespace A227627
open Nat
def T (n : ℕ) := fib (5*n) / (5*fib n)
def polynomial (z x : ℕ) := z^4 + 2*z^3*x + 4*z^2*x^2 + 3*z*x^3 + x^4
private lemma extend (k n : ℕ) :
    fib ((k+1)*(n+1)) = fib (k*(n+1))*fib n + fib (k*(n+1)+1)*fib (n+1) := by
  rw [show (k+1)*(n+1) = k*(n+1)+n+1 by ring, fib_add]
private lemma extend_succ (k n : ℕ) :
    fib ((k+1)*(n+1)+1) = fib (k*(n+1))*fib (n+1) +
      fib (k*(n+1)+1)*(fib n + fib (n+1)) := by
  rw [show (k+1)*(n+1) = k*(n+1)+(n+1) by ring, fib_add, fib_add_two]
lemma quintuple (n : ℕ) :
    fib (5*(n+1)) = (5*fib (n+1))*polynomial (fib n) (fib (n+1)) := by
  rw [extend 4 n]
  simp only [extend 3 n, extend_succ 3 n, extend 2 n, extend_succ 2 n,
    extend 1 n, extend_succ 1 n, one_mul, fib_add_two]
  unfold polynomial
  ring
lemma T_succ (n : ℕ) : T (n+1) = polynomial (fib n) (fib (n+1)) := by
  rw [T, quintuple, Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (fib_pos.2 (Nat.succ_pos n)))]
lemma exact_quotient {n : ℕ} (hn : 0 < n) : fib (5*n) = (5*fib n)*T n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [T_succ, quintuple]
lemma T_increasing {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) : T n < T m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [T_succ, T_succ]
  have hz : fib a ≤ fib b := fib_mono (by omega)
  have hx : fib (a+1) < fib (b+1) := fib_strictMonoOn hn (by change 2 ≤ b+1; omega) hnm
  unfold polynomial
  apply Nat.add_lt_add_of_le_of_lt
  · gcongr
  · gcongr

/-- Divisibility across indices with multiplier prime to five. -/
lemma T_dvd {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (hc : Nat.Coprime 5 r) :
    T d ∣ T (d*r) := by
  have hf := Nat.fib_pos.2 hd
  have hn := Nat.mul_pos hd hr
  obtain ⟨s, hs⟩ := Nat.fib_dvd _ _ (show d ∣ d*r from ⟨r,rfl⟩)
  have hg := (Nat.fib_gcd (5*d) (d*r)).symm
  rw [mul_comm 5 d, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one] at hg
  rw [mul_comm d 5, exact_quotient hd, hs, show 5*fib d*T d = fib d*(5*T d) by ring,
    Nat.gcd_mul_left] at hg
  have hcs : Nat.Coprime (5*T d) s := Nat.mul_left_cancel hf (hg.trans (Nat.mul_one _).symm)
  have hfdiv := Nat.fib_dvd _ _ (show 5*d ∣ 5*(d*r) from ⟨r, by ring⟩)
  rw [exact_quotient hd, exact_quotient hn, hs] at hfdiv
  have hscaled : (5*fib d)*T d ∣ (5*fib d)*(s*T (d*r)) := by
    convert hfdiv using 1
    ring
  exact (hcs.of_dvd_left (dvd_mul_left _ _)).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 5*fib d) hscaled)
private lemma sign_change (n : ℕ) :
    (fib n : ℤ)^2 + fib n*(fib (n+1) : ℤ) - (fib (n+1) : ℤ)^2 = (-1 : ℤ)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, fib_add_two, pow_succ (-1 : ℤ) (n+1)]
    push_cast
    linear_combination -ih

lemma clean {k : ℕ} (hk : 0 < k) : (T k).Coprime (5*fib k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have eq : T (n+1) = 1 + (5*fib (n+1)) * (fib (n+1)*fib n*(fib n + fib (n+1))) := by
    rw [T_succ, polynomial]
    apply Int.ofNat_inj.mp
    push_cast
    have h := congrArg (fun t : ℤ => t^2) (sign_change n)
    rw [← pow_mul, mul_comm (n+1) 2, pow_mul] at h
    rw [show (-1 : ℤ)^2 = 1 by decide, one_pow] at h
    linear_combination h
  rw [eq]
  simp

lemma split_index {k g : ℕ} (idx : k.Prime ∨ ∃ a : ℕ, k = 5^a)
    (hd : g ∣ 5*k) (hlt : g < 5*k) : g ∣ k ∨ g ∣ 5 := by
  rcases idx with hp | ⟨a,rfl⟩
  · by_cases h : k ∣ g
    · obtain ⟨t,rfl⟩ := h
      rw [mul_comm 5 k] at hd hlt
      have ht := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      rcases (Nat.dvd_prime Nat.prime_five).mp ht with h1 | h5
      · simp [h1]
      · simp [h5] at hlt
    · exact Or.inr (((hp.coprime_iff_not_dvd.mpr h).symm).dvd_of_dvd_mul_right hd)
  · rw [← pow_succ'] at hd hlt
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd
    exact Or.inl (pow_dvd_pow _ (by
      have : j ≠ a+1 := by rintro rfl; exact lt_irrefl _ hlt
      omega))

lemma new_primes {k : ℕ} (hk : 1 < k) (idx : k.Prime ∨ ∃ a : ℕ, k = 5^a)
    (i : ℕ) (hi : 0 < i) (hlt : i < 5*k) : (T k).Coprime (fib i) := by
  have ht : T k ∣ fib (5*k) := by
    rw [exact_quotient (by omega : 0 < k)]
    exact dvd_mul_left _ _
  apply Nat.coprime_of_dvd'
  intro p _ hp hpi
  have hg := Nat.dvd_gcd hpi (hp.trans ht)
  rw [← Nat.fib_gcd] at hg
  rw [← (clean (by omega : 0 < k)).gcd_eq_one]
  apply Nat.dvd_gcd hp
  rcases split_index idx (Nat.gcd_dvd_right i (5*k))
      ((Nat.gcd_le_left _ hi).trans_lt hlt) with h | h
  · exact hg.trans ((fib_dvd _ _ h).trans (dvd_mul_left _ _))
  · exact hg.trans ((fib_dvd _ _ h).trans (show fib 5 ∣ 5*fib k from dvd_mul_right 5 _))

lemma index_of_new {k : ℕ} (hk : 1 < k)
    (fresh : ∀ i : ℕ, 0 < i → i < 5*k → (T k).Coprime (fib i)) :
    k.Prime ∨ ∃ a : ℕ, k = 5^a := by
  by_cases hprime : k.Prime
  · exact Or.inl hprime
  right
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega : k ≠ 0) ?_⟩
  intro r hr hrk
  by_contra hne
  obtain ⟨d,rfl⟩ := hrk
  have hd : 1 < d := by
    by_contra hh
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  have hc : Nat.Coprime 5 r := Nat.prime_five.coprime_iff_not_dvd.mpr
    (fun h => hne ((hr.dvd_iff_eq (by decide : 5 ≠ 1)).mp h))
  have hlt : d < r*d := by
    simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (by omega : 0 < d)
  have old := fresh (5*d) (by omega) (by omega)
  rw [mul_comm r d, exact_quotient (by omega : 0 < d)] at old
  have hdiv := T_dvd (d := d) (by omega) hr.pos hc
  have one := Nat.dvd_gcd hdiv (dvd_mul_left (T d) (5*fib d))
  rw [old.gcd_eq_one, Nat.dvd_one] at one
  have h2 : 1 < T 2 := by decide
  rcases Nat.eq_or_lt_of_le (show 2 ≤ d from hd) with h | h
  · subst d; omega
  · have := T_increasing (n := 2) (by decide) (by omega : 2 < d)
    omega

end A227627
open A227627 Nat

theorem OMA.solution : OMA.R_oeis_a227627_R1.H1 := by
  intro k hk
  have pos : 0 < k := by omega
  constructor
  · intro idx d
    change d ∣ T k ↔ _
    constructor
    · intro hd
      refine ⟨hd.trans ?_,fun i hi hlt => (new_primes hk idx i hi hlt).of_dvd_left hd⟩
      rw [exact_quotient pos]
      exact dvd_mul_left _ _
    · rintro ⟨hd,hs⟩
      have h5 : d.Coprime 5 := hs 5 (by decide) (by omega)
      have hc := h5.mul_right (hs k pos (by omega))
      rw [exact_quotient pos] at hd
      exact hc.dvd_of_dvd_mul_left hd
  · intro law
    exact index_of_new hk ((law (T k)).mp dvd_rfl).2
