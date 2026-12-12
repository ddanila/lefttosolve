import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

namespace A072340

/-- Numerator evolution while the reduced denominator is three. -/
def g (n : ℕ) : ℕ := n * (n / 3 + 1)

private theorem g_shift (n k : ℕ) :
    g (n + 3 * k) = g n + k * (n + 3 * (n / 3 + 1 + k)) := by
  have hd : (n + 3 * k) / 3 = n / 3 + k := by omega
  unfold g
  rw [hd]
  ring

/-- After j iterations the perturbation from changing the j-th ternary digit
is linear in that digit modulo three. If the base orbit has stayed outside
zero modulo three, its coefficient is a unit modulo three. -/
theorem iterate_shift (j n : ℕ)
    (h : ∀ i < j, (g^[i] n) % 3 ≠ 0) :
    ∃ c : ℕ, c % 3 ≠ 0 ∧ ∀ k : ℕ,
      g^[j] (n + 3 ^ j * k) ≡ g^[j] n + k * c [MOD 3] := by
  induction j generalizing n with
  | zero =>
    exact ⟨1, by decide, fun k => by simp [Nat.ModEq]⟩
  | succ j ih =>
    have hn : n % 3 ≠ 0 := by simpa using h 0 (Nat.zero_lt_succ j)
    have ht (i : ℕ) (hi : i < j) : (g^[i] (g n)) % 3 ≠ 0 := by
      rw [← Function.iterate_succ_apply]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨c, hc, hshift⟩ := ih (g n) ht
    refine ⟨n * c, ?_, ?_⟩
    · have h₁ : n % 3 < 3 := Nat.mod_lt _ (by decide)
      have h₂ : c % 3 < 3 := Nat.mod_lt _ (by decide)
      rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h₁ | h₁ <;>
        rcases (show c % 3 = 1 ∨ c % 3 = 2 by omega) with h₂ | h₂ <;>
        simp [Nat.mul_mod n c, h₁, h₂]
    · intro k
      let q := 3 ^ j * k
      have hp : 3 ^ (j + 1) * k = 3 * q := by dsimp [q]; rw [pow_succ]; ring
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hp, g_shift]
      let b := n + 3 * (n / 3 + 1 + q)
      have he : q * b = 3 ^ j * (k * b) := by dsimp [q]; ring
      change g^[j] (g n + q * b) ≡ g^[j] (g n) + k * (n * c) [MOD 3]
      rw [he]
      refine (hshift (k * b)).trans ?_
      have hb : b ≡ n [MOD 3] := by
        unfold Nat.ModEq
        dsimp [b]
        omega
      simpa only [Nat.mul_assoc] using ((Nat.ModEq.refl k).mul (hb.mul (Nat.ModEq.refl c))).add_left
        (g^[j] (g n))

/-- Each iteration consumes at most one ternary digit of precision. -/
theorem iterate_modEq (j M a b : ℕ) (h : a ≡ b [MOD 3 ^ j * M]) :
    g^[j] a ≡ g^[j] b [MOD M] := by
  induction j generalizing M with
  | zero => simpa using h
  | succ j ih =>
    have hpow : 3 ^ j * (3 * M) = 3 ^ (j + 1) * M := by ring
    have hr := ih (3 * M) (hpow ▸ h)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hv := Nat.ModEq.of_dvd (dvd_mul_left M 3) hr
    have hd : g^[j] a / 3 ≡ g^[j] b / 3 [MOD M] := by
      unfold Nat.ModEq at hr ⊢
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, hr]
    exact hv.mul (hd.add_right 1)

theorem lift_preserves_earlier_residue (j n k i : ℕ) (hi : i < j) :
    g^[i] (n + 3 ^ j * k) ≡ g^[i] n [MOD 3] := by
  apply iterate_modEq
  have hd : 3 ^ i * 3 ∣ 3 ^ j := by
    rw [← pow_succ]
    exact pow_dvd_pow 3 (by omega)
  obtain ⟨q, hq⟩ := hd
  unfold Nat.ModEq
  rw [hq, Nat.mul_assoc]
  simp

private theorem unique_digit :
    ∀ a c r : Fin 3, c ≠ 0 → ∃! k : Fin 3, (a.val + k.val * c.val) % 3 = r.val := by
  change ∀ a c r : Fin 3, c ≠ 0 → ∃ k : Fin 3, (a.val + k.val * c.val) % 3 = r.val ∧
    ∀ l : Fin 3, (a.val + l.val * c.val) % 3 = r.val → l = k
  decide

/-- Each next orbit residue is realized by exactly one ternary lift. -/
theorem unique_lift_for_residue (j n : ℕ) (h : ∀ i < j, (g^[i] n) % 3 ≠ 0) (r : Fin 3) :
    ∃! k : Fin 3, (g^[j] (n + 3 ^ j * k.val)) % 3 = r.val := by
  obtain ⟨c, hc, hshift⟩ := iterate_shift j n h
  let a : Fin 3 := ⟨(g^[j] n) % 3, Nat.mod_lt _ (by decide)⟩
  let b : Fin 3 := ⟨c % 3, Nat.mod_lt _ (by decide)⟩
  have hb : b ≠ 0 := fun he => hc (congrArg Fin.val he)
  have he (k : Fin 3) :
      (g^[j] (n + 3 ^ j * k.val)) % 3 = (a.val + k.val * b.val) % 3 := by
    calc
      _ = (g^[j] n + k.val * c) % 3 := hshift k.val
      _ = _ := by
        dsimp [a, b]
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  simpa only [he] using unique_digit a b r hb

/-- Any surviving finite prefix has a surviving extension in the same class
modulo its original precision. -/
theorem extend_prefix (j n : ℕ) (h : ∀ i < j, (g^[i] n) % 3 ≠ 0) :
    ∃ k < 2, ∀ i < j + 1, (g^[i] (n + 3 ^ j * k)) % 3 ≠ 0 := by
  obtain ⟨c, hc, hshift⟩ := iterate_shift j n h
  by_cases hn : (g^[j] n) % 3 = 0
  · refine ⟨1, by decide, fun i hi => ?_⟩
    by_cases hij : i < j
    · exact (lift_preserves_earlier_residue j n 1 i hij) ▸ h i hij
    · have he : i = j := by omega
      subst i
      have hm := hshift 1
      unfold Nat.ModEq at hm
      rw [one_mul, Nat.add_mod, hn, Nat.zero_add, Nat.mod_mod] at hm
      exact hm ▸ hc
  · exact ⟨0, by decide, fun i hi => by
      simp only [Nat.mul_zero, Nat.add_zero]
      by_cases hij : i < j
      · exact h i hij
      · have he : i = j := by omega
        simpa [he] using hn⟩

/-- The extension can be repeated to any finite depth while maintaining
the original residue class. -/
theorem arbitrarily_long_in_class (j n : ℕ) (h : ∀ i < j, (g^[i] n) % 3 ≠ 0)
    (extra : ℕ) :
    ∃ m ≥ n, m ≡ n [MOD 3 ^ j] ∧ ∀ i < j + extra, (g^[i] m) % 3 ≠ 0 := by
  induction extra with
  | zero => exact ⟨n, le_rfl, Nat.ModEq.refl n, by simpa using h⟩
  | succ extra ih =>
    obtain ⟨m, hm, hmod, hp⟩ := ih
    obtain ⟨k, _, hk⟩ := extend_prefix (j + extra) m hp
    have hshift : m + 3 ^ (j + extra) * k ≡ m [MOD 3 ^ j] := by
      unfold Nat.ModEq
      rw [pow_add, Nat.mul_assoc]
      simp
    exact ⟨m + 3 ^ (j + extra) * k, by omega, hshift.trans hmod, hk⟩

/-- Arbitrarily long survival occurs among positive inputs. -/
theorem arbitrarily_long_prefix (j : ℕ) :
    ∃ n ≥ 3, ∀ i < j, (g^[i] n) % 3 ≠ 0 := by
  induction j with
  | zero => exact ⟨3, le_rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ j ih =>
    obtain ⟨n, hn, h⟩ := ih
    obtain ⟨k, _, hk⟩ := extend_prefix j n h
    exact ⟨n + 3 ^ j * k, by omega, hk⟩

end A072340
