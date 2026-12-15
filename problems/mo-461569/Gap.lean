import Mathlib

/-! Necessary conditions for the two-power branch of MO 461569.
The period-60 tests leave five pairs. Fermat at 9901 and 27961 removes
two, then the period-120 tests at 73 and 137 restrict the remaining lifts. -/

namespace TwoPowers

/-- All the factors of five go to the same side of the difference of squares. -/
theorem split {x a b : ℕ} (hx : 32 < x) (hb : 10 ≤ b) (hba : b ≤ a)
    (e : x^2 = 10^a + 10^b + 1024) :
    32 * 5^b ∣ x-32 ∨ 32 * 5^b ∣ x+32 := by
  have common : 10^b ∣ 10^a + 10^b := dvd_add (pow_dvd_pow 10 hba) (dvd_refl _)
  have d : 32 ∣ x := by
    apply (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
    rw [e]
    exact dvd_add (dvd_trans (dvd_trans (by decide : 32^2 ∣ (10:ℕ)^10)
      (pow_dvd_pow 10 hb)) common) (by decide)
  have h : 5^b ∣ (x-32)*(x+32) := by
    rw [show (x-32)*(x+32) = 10^a+10^b by
      rw [Nat.sub_mul, mul_add, mul_add, mul_comm 32 x]; rw [← sq, e]; apply Nat.sub_eq_of_eq_add; ring]
    exact dvd_trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ (10:ℕ)) b) common
  have cop := (by decide : Nat.Coprime 32 5).pow_right b
  have prime : Nat.Prime 5 := by decide
  by_cases t : 5 ∣ x-32
  · have u : ¬ 5 ∣ x+32 := by omega
    exact .inl (cop.mul_dvd_of_dvd_of_dvd (by omega)
      ((prime.coprime_iff_not_dvd.mpr u).pow_left b |>.dvd_of_dvd_mul_right h))
  · exact .inr (cop.mul_dvd_of_dvd_of_dvd (by omega)
      ((prime.coprime_iff_not_dvd.mpr t).pow_left b |>.dvd_of_dvd_mul_left h))

theorem gap {x a b : ℕ} (hx : 32 < x) (hb : 10 ≤ b) (hba : b ≤ a)
    (e : x^2 = 10^a + 10^b + 1024) : 39*b + 56 < 28*a := by
  have m : 32 * 5^b ≤ x+32 := by
    rcases split hx hb hba e with h|h
    · have := Nat.le_of_dvd (by omega : 0 < x-32) h
      omega
    · exact Nat.le_of_dvd (by omega) h
  have t : 10^b ≤ 10^a := Nat.pow_le_pow_right (by decide) hba
  have z : 1024 ≤ 10^b := le_trans (by decide : 1024 ≤ (10:ℕ)^10)
    (Nat.pow_le_pow_right (by decide) hb)
  have w : 100 * 25^b < 10^a := by
    have q : 32 ≤ (5:ℕ)^b := le_trans (by decide : 32 ≤ (5:ℕ)^10)
      (Nat.pow_le_pow_right (by decide) hb)
    have l' : 30 * 5^b ≤ x := by omega
    rw [show 25 = (5:ℕ)^2 by decide, ← pow_mul, mul_comm 2 b, pow_mul]
    nlinarith
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
  rw [pow_add, pow_mul, show 56 = 2*28 by decide, pow_mul 10 2, mul_comm 28 a, pow_mul]
  have z' := Nat.pow_le_pow_left (by decide : (10:ℕ)^39 ≤ 25^28) b
  rw [← pow_mul 25, mul_comm 28 b, pow_mul] at z'
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ z')
  rw [← mul_pow, mul_comm]
  exact Nat.pow_lt_pow_left w (by decide)

private def passes (p a b : ℕ) : Prop :=
  ((10^a + 10^b + 1024) % p) ^ (p/2) % p ≤ 1

private instance (p a b : ℕ) : Decidable (passes p a b) := by
  unfold passes
  infer_instance

private lemma period {L : ℕ} (p n : ℕ) (h : 10^L ≡ 1 [MOD p]) :
    10^n ≡ 10^(n%L) [MOD p] := by
  have t := (h.pow (n/L)).mul_left (10^(n%L))
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at t

private lemma test {L : ℕ} {x a b : ℕ} (e : x^2 = 10^a + 10^b + 1024) (p : ℕ)
    (hp : 0 < p) (h : 10^L ≡ 1 [MOD p])
    (sq : ∀ i : Fin p, (i.val^2 % p) ^ (p/2) % p ≤ 1) :
    passes p (a%L) (b%L) := by
  have ht := ((period p a h).add (period p b h)).add (Nat.ModEq.refl 1024)
  unfold passes
  rw [← show _ % p = _ % p from ht, ← e, Nat.pow_mod x]
  exact sq ⟨x%p, Nat.mod_lt _ hp⟩

private def sieve (a b : ℕ) : Prop :=
  passes 37 a b ∧ passes 7 a b ∧ passes 13 a b ∧ passes 101 a b ∧
  passes 31 a b ∧ passes 41 a b ∧ passes 61 a b ∧ passes 271 a b ∧ passes 211 a b

private instance (a b : ℕ) : Decidable (sieve a b) := by
  unfold sieve
  infer_instance

private lemma table : ∀ i j : Fin 30, sieve (2*i.val+1) (2*j.val) →
    (i.val = 1 ∧ j.val = 0) ∨ (i.val = 16 ∧ j.val = 0) ∨
    (i.val = 2 ∧ (j.val = 1 ∨ j.val = 25)) ∨ (i.val = 17 ∧ j.val = 16) := by
  decide +kernel

private lemma exclude35 {x a b : ℕ} (e : x^2 = 10^a + 10^b + 1024)
    (ha : a%60 = 35) (hb : b%60 = 32) : False := by
  have per : 10^60 ≡ 1 [MOD 9901] := by decide
  have ht := ((period _ a per).add (period _ b per)).add (Nat.ModEq.refl 1024)
  rw [← e, ha, hb] at ht
  have he := ht.trans (by decide : 10^35 + 10^32 + 1024 ≡ 9835 [MOD 9901])
  have hz : (x : ZMod 9901)^2 = 9835 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have h0 : (0 : ZMod 9901) ≠ 9835 := by decide
  have h1 : (9835 : ZMod 9901)^4950 ≠ 1 := by
    rw [show 4950 = 50*99 by decide, pow_mul]
    decide +kernel
  have : Fact (Nat.Prime 9901) := ⟨by norm_num⟩
  have hn : (x : ZMod 9901) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hz
    exact h0 hz
  have hf := ZMod.pow_card_sub_one_eq_one hn
  rw [show 9901-1 = 2*4950 by decide, pow_mul, hz] at hf
  exact h1 hf

private lemma exclude50 {x a b : ℕ} (e : x^2 = 10^a + 10^b + 1024)
    (ha : a%60 = 5) (hb : b%60 = 50) : False := by
  have per : 10^60 ≡ 1 [MOD 27961] := by decide
  have ht := ((period _ a per).add (period _ b per)).add (Nat.ModEq.refl 1024)
  rw [← e, ha, hb] at ht
  have he := ht.trans (by decide : 10^5 + 10^50 + 1024 ≡ 17140 [MOD 27961])
  have hz : (x : ZMod 27961)^2 = 17140 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have h0 : (0 : ZMod 27961) ≠ 17140 := by decide
  have h1 : (17140 : ZMod 27961)^13980 ≠ 1 := by
    rw [show 13980 = 60*233 by decide, pow_mul]
    decide +kernel
  have : Fact (Nat.Prime 27961) := ⟨by norm_num⟩
  have hn : (x : ZMod 27961) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hz
    exact h0 hz
  have hf := ZMod.pow_card_sub_one_eq_one hn
  rw [show 27961-1 = 2*13980 by decide, pow_mul, hz] at hf
  exact h1 hf

theorem constraints {x a b : ℕ} (hx : 375501 < x) (hb : 4 ≤ b) (hba : b ≤ a)
    (ha : a%2 = 1) (he : b%2 = 0) (e : x^2 = 10^a + 10^b + 1024) :
    120 ≤ b ∧ 183 ≤ a ∧ 39*b + 56 < 28*a ∧
    ((a%60 = 3 ∧ b%120 = 0) ∨ (a%120 = 5 ∧ b%120 = 2)) := by
  have s : sieve (a%60) (b%60) := by
    unfold sieve
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      exact test e _ (by decide) (by decide) (by decide +kernel)
  have t := table ⟨a%60/2, by omega⟩ ⟨b%60/2, by omega⟩
  simp only at t
  rw [show 2*(a%60/2)+1 = a%60 by omega, show 2*(b%60/2) = b%60 by omega] at t
  specialize t s
  have exclude : ¬ (a%60 = 35 ∧ b%60 = 32) := fun h => exclude35 e h.1 h.2
  have ex50 : ¬ (a%60 = 5 ∧ b%60 = 50) := fun h => exclude50 e h.1 h.2
  have p := test (L:=120) e 73 (by decide) (by decide) (by decide +kernel)
  have q := test (L:=120) e 137 (by decide) (by decide) (by decide +kernel)
  have res : (a%60 = 3 ∧ b%120 = 0) ∨ (a%120 = 5 ∧ b%120 = 2) := by
    have sieve60 : (a%60 = 3 ∧ b%60 = 0) ∨ (a%60 = 33 ∧ b%60 = 0) ∨
        (a%60 = 5 ∧ b%60 = 2) := by omega
    clear t exclude ex50
    rcases sieve60 with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
    all_goals
      have u : a%120 = a%60 ∨ a%120 = a%60+60 := by omega
      have v : b%120 = b%60 ∨ b%120 = b%60+60 := by omega
      rw [i] at u
      rw [j] at v
      rcases u with u|u <;> rcases v with v|v
    all_goals rw [u,v] at p q
    all_goals first | (exfalso; revert p q; decide) | omega
  clear t exclude ex50
  have g := gap (by omega) (by omega) hba e
  exact ⟨by omega, by omega, g, res⟩

end TwoPowers
