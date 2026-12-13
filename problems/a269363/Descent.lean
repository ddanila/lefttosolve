import Neighbor

/-!
A sufficient descent for the arithmetic hypothesis of the odd-part graph.
Neighbor is the checked common-neighbor file, unchanged. No bound on the
size of a multiplier is needed if its prime factors are all smaller.
-/

namespace A269363
open OMA.S_oeis_a269363

def Represented (n : ℕ) : Prop :=
  ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (n * L.prod = R.prod ∨ n * L.prod = 3 * R.prod)

/-- Apply the product argument of R2.H1.R1.classify only to primes dividing n. -/
lemma of_factors (n : ℕ) (hn : n % 2 = 1)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → Represented q) : Represented n := by
  induction n using induction_on_primes with
  | zero => omega
  | one => exact ⟨[], [], by simp⟩
  | prime_mul p m hp ih =>
    rw [Nat.mul_mod] at hn
    obtain ⟨L, R, hL, hR, he⟩ := h p hp (dvd_mul_right p m)
    have hm : m % 2 = 1 := by
      by_contra e
      simp [show m % 2 = 0 by omega] at hn
    obtain ⟨A, B, hA, hB, hf⟩ := ih hm (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd p))
    have hl : ∀ a ∈ L ++ A, a % 4 = 1 ∧ IsFibbinary a :=
      fun a ha => (List.mem_append.mp ha).elim (hL a) (hA a)
    have hr : ∀ a ∈ R ++ B, a % 4 = 1 ∧ IsFibbinary a :=
      fun a ha => (List.mem_append.mp ha).elim (hR a) (hB a)
    have eq : p*m*(L ++ A).prod = (p*L.prod)*(m*A.prod) := by rw [List.prod_append]; ring
    rcases he with e|e <;> rcases hf with f|f
    · exact ⟨L ++ A, R ++ B, hl, hr, .inl (by rw [eq, e, f, List.prod_append])⟩
    · exact ⟨L ++ A, R ++ B, hl, hr, .inr (by rw [eq, e, f, List.prod_append]; ring)⟩
    · exact ⟨L ++ A, R ++ B, hl, hr, .inr (by rw [eq, e, f, List.prod_append]; ring)⟩
    · refine ⟨L ++ A, 9 :: (R ++ B), hl, ?_, .inl ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨rfl, OMA.R_oeis_a269363_R2.first_compatible⟩
        · exact hr a ha
      · rw [eq, e, f, List.prod_cons, List.prod_append]
        ring

lemma remove_factor {p m : ℕ} (hm : Represented m) (hr : p*m % 4 = 1)
    (hf : IsFibbinary (p*m)) : Represented p := by
  obtain ⟨L, R, hl, hr', e⟩ := hm
  have ha : ∀ a ∈ p*m :: L, a % 4 = 1 ∧ IsFibbinary a := by
    intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨hr, hf⟩
    · exact hl a h
  rcases e with e|e
  · exact ⟨R, p*m :: L, hr', ha, .inl (by rw [List.prod_cons, ← e, mul_assoc])⟩
  · refine ⟨9 :: R, p*m :: L, ?_, ha, .inr ?_⟩
    · intro a h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨rfl, OMA.R_oeis_a269363_R2.first_compatible⟩
      · exact hr' a h
    · rw [List.prod_cons, List.prod_cons, mul_assoc p m, e]
      ring

def Descends (p : ℕ) : Prop :=
  ∃ m : ℕ, p*m % 4 = 1 ∧ IsFibbinary (p*m) ∧ ∀ q : ℕ, q.Prime → q ∣ m → q < p

theorem descent (h : ∀ p : ℕ, p.Prime → 3 < p → Descends p) :
    OMA.R_oeis_a269363_R2_H1_R1.H2 := by
  intro p hp h2
  change Represented p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have hp2 := hp.two_le
    by_cases h3 : p = 3
    · subst p
      exact ⟨[], [], by simp⟩
    obtain ⟨m, hr, hf, hs⟩ := h p hp (by omega)
    have hm : m % 2 = 1 := by
      rw [Nat.mul_mod] at hr
      have ho : p % 4 = 1 ∨ p % 4 = 3 := by
        have := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
        omega
      rcases ho with e|e <;> rw [e] at hr <;> omega
    apply remove_factor (of_factors m hm ?_) hr hf
    intro q hq hd
    exact ih q (hs q hq hd) hq (by rintro rfl; rw [Nat.mod_eq_zero_of_dvd hd] at hm; omega)

theorem connected (h : ∀ p : ℕ, p.Prime → 3 < p → Descends p) :
    OMA.R_oeis_a269363_R2.H1 :=
  OMA.R_oeis_a269363_R2_H1_R1.main OMA.solution (descent h)

lemma smaller {p m : ℕ} (hm : m < p) (hr : p*m % 4 = 1)
    (hf : IsFibbinary (p*m)) : Descends p := by
  refine ⟨m, hr, hf, fun q _ hd => lt_of_le_of_lt (Nat.le_of_dvd ?_ hd) hm⟩
  by_contra! h
  simp [show m = 0 by omega] at hr

lemma one_fib : IsFibbinary 1 := by
    intro i
    simp [Nat.testBit_eq_false_of_lt (show 1 < 2^(i+1) by
      have := Nat.lt_two_pow_self (n := i+1); omega)]

/-- For odd k > 1, use (2^k + 1)/3, giving a base-four repunit of length k. -/
theorem mersenne (k : ℕ) (ho : Odd k) (hk : 1 < k) : Descends (2^k - 1) := by
  have ht : 4 ∣ 2^k := pow_dvd_pow 2 hk
  have hu : 4 ≤ 2^k := Nat.le_of_dvd (by positivity) ht
  have hd : 3 ∣ 2^k + 1 := by
    obtain ⟨n, rfl⟩ := ho
    rw [pow_succ, pow_mul]
    have he : (2^2)^n ≡ 1 [MOD 3] := by
      simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow n
    change (2^2)^n % 3 = 1 at he
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, he]
  obtain ⟨m, hm⟩ := hd
  have h4 := Nat.mod_eq_zero_of_dvd ht
  apply smaller (m := m) (by omega)
  · rw [Nat.mul_mod, show (2^k-1)%4 = 3 by omega, show m%4 = 3 by omega]
  have eq : (2^k-1)*m = ∑ i ∈ Finset.range k, (2^2)^i := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      _ = (2^k-1)*(3*m) := by ring
      _ = 2^k*2^k-1 := by rw [← hm, Nat.sub_mul, one_mul, mul_add, mul_one]; omega
      _ = _ := by
        have h := geom_sum_mul_add (3 : ℕ) k
        change (∑ i ∈ Finset.range k, (2^2)^i) * 3 + 1 = (2^2)^k at h
        rw [← pow_mul, mul_comm 2 k, pow_mul, pow_two (2^k)] at h
        omega
  rw [eq]
  simpa only [one_mul] using repeated one_fib (k := 2) (by decide) k

/-- The multiplier 2^k + c produces three disjoint blocks, 1, 3c and c². -/
theorem near_power (k c : ℕ) (hc : c % 2 = 1) (hs : IsFibbinary (c*c))
    (ht : IsFibbinary (3*c)) (h₁ : 2*(c*c) < 2^k) (h₂ : 2*(3*c) < 2^(k+1)) :
    Descends (2^(k+1) + c) := by
  have hk : 2 ≤ k := by
    have := Nat.mul_pos (show 0 < c by omega) (show 0 < c by omega)
    by_contra! h
    interval_cases k <;> norm_num at h₁ <;> omega
  have h4 := Nat.mod_eq_zero_of_dvd (show 4 ∣ 2^k from pow_dvd_pow 2 hk)
  rw [pow_succ]
  apply smaller (m := 2^k+c) (by omega)
  · have h : c%4 = 1 ∨ c%4 = 3 := by omega
    rw [Nat.mul_mod, show (2^k*2+c)%4 = c%4 by omega, show (2^k+c)%4 = c%4 by omega]
    rcases h with e|e <;> rw [e]
  convert block hs (block ht one_fib h₂) h₁ using 1
  rw [pow_succ]
  ring

theorem three_above (k : ℕ) (hk : 5 ≤ k) : Descends (2^(k+1)+3) := by
  have ht : 32 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h9 := OMA.R_oeis_a269363_R2.first_compatible
  exact near_power k 3 rfl h9 h9 (by omega) (by rw [pow_succ]; omega)

/-- For B = 2^(r+1), the multiplier is the base-B repunit of length n+1.
The high and low blocks of the product are repunits of lengths n and n+1. -/
theorem below_power (r n : ℕ) (hr : 2 ≤ r) :
    Descends ((2^(r+1))^(n+1) + 1 - 2^r) := by
  let b := 2^r
  let X := (2^(r+1))^(n+1)
  let t := ∑ i ∈ Finset.range n, (2^(r+1))^i
  let m := ∑ i ∈ Finset.range (n+1), (2^(r+1))^i
  have hb : 4 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hm : m = 2*b*t+1 := by
    unfold m t b
    rw [geom_sum_succ, pow_succ 2 r, mul_comm (2^r) 2]
  have hpos : 1 ≤ m := by omega
  have he : m * (2*b-1) + 1 = X := by
    have e := geom_sum_mul_add (2*b-1) (n+1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*b), mul_comm 2 b] at e
    unfold m X
    rw [pow_succ 2 r]
    rw [mul_comm 2 b]
    exact e
  have hx : X = 2*b*m - m + 1 := by rw [← he, Nat.mul_sub, mul_one, mul_comm m]
  have hl : m < X + 1 - b := by
    have hbm : b ≤ b*m := Nat.le_mul_of_pos_right _ hpos
    have hmm : 4*m ≤ b*m := Nat.mul_le_mul_right m hb
    rw [mul_assoc] at hx
    omega
  have eq : (X + 1 - b)*m = b*(2*X*t+m)+1 := by
    have hh : X + m = 2*b*m + 1 := by
      rw [← he, Nat.mul_sub, mul_one, mul_comm m]
      have := Nat.mul_le_mul_right m (show 1 ≤ 2*b by omega)
      omega
    rw [Nat.sub_mul, add_mul, one_mul]
    have hxt : X*m = X*(2*b*t)+X := by rw [← mul_add_one, ← hm]
    rw [hxt]
    have hring : b*(2*X*t+m) = X*(2*b*t)+b*m := by ring
    rw [hring]
    rw [mul_assoc 2 b] at hh
    omega
  apply smaller hl
  · rw [eq, Nat.add_mod, Nat.mul_mod, show b%4 = 0 from
      Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hr)]
    simp
  rw [eq]
  have hs (j : ℕ) : IsFibbinary (∑ i ∈ Finset.range j, (2^(r+1))^i) := by
    simpa only [one_mul] using repeated one_fib (k := r+1) (by rw [pow_succ]; unfold b at hb; omega) j
  apply block one_fib _ (show 2*1 < 2^r by omega)
  have heq : 2*X = 2^((r+1)*(n+1)+1) := by
    unfold X
    rw [pow_succ 2 ((r+1)*(n+1)), pow_mul, mul_comm]
  rw [heq]
  exact block (hs _) (hs _) (by rw [← heq]; omega)

end A269363
#print axioms A269363.connected
#print axioms A269363.mersenne
#print axioms A269363.three_above
#print axioms A269363.below_power
