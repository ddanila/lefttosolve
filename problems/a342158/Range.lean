import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.Cofinite

namespace A342158

open Filter

/-- Decimal prefix with arbitrarily many trailing digits. -/
def Prefix (q r x : ℕ) : Prop :=
  0 < q ∧ q < 10 ∧ r < 10 ∧
    ∃ e m : ℕ, m < 10 ^ e ∧ x = (10 * q + r) * 10 ^ e + m

theorem prefix_large (q r d s B : ℕ) (hq : 0 < q) (hq' : q < 10) (hr : r < 10)
    (hd : 0 < d) (hs : s < d) :
    ∃ x > B, Prefix q r x ∧ x % d = s := by
  let e := B + 2 * d + 1
  have hp : B + 2 * d < 10 ^ e := by
    have h : e < 10 ^ e := Nat.lt_pow_self (by decide)
    have he : B + 2 * d < e := by dsimp [e]; omega
    exact he.trans h
  let base := (10 * q + r) * 10 ^ e
  let m := s + d - base % d
  have hm : m < 10 ^ e := by
    dsimp [m]
    omega
  have hb : 10 ^ e ≤ base := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨base + m, by omega, ⟨hq, hq', hr, e, m, hm, rfl⟩, ?_⟩
  have he : base + m = (base / d + 1) * d + s := by
    have hmod := Nat.mod_add_div base d
    have hsmall := Nat.mod_lt base hd
    change base + (s + d - base % d) = _
    rw [Nat.mul_comm (base / d + 1) d, Nat.mul_add, Nat.mul_one]
    omega
  rw [he, Nat.mul_comm (base / d + 1) d, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

/-- The two ways a candidate may follow the previous term. A one-digit
candidate creates a requirement on the first digit of the following term. -/
def Admissible (previous x : ℕ) : Prop :=
  (0 < x ∧ x < 10 ∧ 0 < previous % x) ∨
    ∃ d r, Prefix d r x ∧ previous % d = r

def Allowed (x : ℕ) : Prop :=
  (0 < x ∧ x < 10) ∨ ∃ d r, Prefix d r x ∧ r < d

theorem prefix_ten_admissible (previous x : ℕ) (hx : Prefix 1 0 x) :
    Admissible previous x :=
  Or.inr ⟨1, 0, hx, Nat.mod_one _⟩

/-- This part of the greedy rule applies whenever the preceding term
has two or more digits, so it leaves no pending first-digit requirement. -/
def GreedyAfterMulti (a : ℕ → ℕ) : Prop :=
  ∀ n x, 10 ≤ a n → (∀ i ≤ n, a i ≠ x) → Admissible (a n) x → a (n + 1) ≤ x

private theorem forces_value {a : ℕ → ℕ} (ha : Function.Injective a)
    (hg : GreedyAfterMulti a) (x : ℕ)
    (h : ∀ N, ∃ n ≥ N, 10 ≤ a n ∧ Admissible (a n) x) : ∃ n, a n = x := by
  by_contra! hx
  obtain ⟨N, hN⟩ := (eventually_atTop.1 (ha.nat_tendsto_atTop.eventually_ge_atTop (x + 1)))
  obtain ⟨n, hn, hmulti, hadm⟩ := h N
  have hle := hg n x hmulti (fun i _ => hx i) hadm
  have hgt := hN (n + 1) (by omega)
  omega

theorem range_contains_allowed {a : ℕ → ℕ} (ha : Function.Injective a)
    (hfirst : a 0 = 1) (hg : GreedyAfterMulti a) :
    ∀ x, Allowed x → ∃ n, a n = x := by
  have hten : ∀ x, Prefix 1 0 x → ∃ n, a n = x := by
    intro x hx
    apply forces_value ha hg x
    intro N
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ha.nat_tendsto_atTop.eventually_ge_atTop 10)
    refine ⟨max N M, le_max_left _ _, hM _ (le_max_right _ _), ?_⟩
    exact prefix_ten_admissible _ _ hx
  have hremainder (d r N : ℕ) (hd : 0 < d) (hr : r < d) :
      ∃ n ≥ N, 10 ≤ a n ∧ a n % d = r := by
    let B := max 9 ((Finset.range N).sup a)
    obtain ⟨x, hx, hp, hmod⟩ := prefix_large 1 0 d r B (by decide) (by decide) (by decide) hd hr
    obtain ⟨n, hn⟩ := hten x hp
    refine ⟨n, ?_, ?_, hn ▸ hmod⟩
    · by_contra! hlt
      have hle : a n ≤ (Finset.range N).sup a := Finset.le_sup (Finset.mem_range.mpr hlt)
      rw [hn] at hle
      exact (not_lt_of_ge (hle.trans (le_max_right _ _))) hx
    · rw [hn]
      exact Nat.succ_le_of_lt ((le_max_left 9 _).trans_lt hx)
  intro x hx
  rcases hx with ⟨hx0, hx10⟩ | ⟨d, r, hp, hr⟩
  · by_cases hx1 : x = 1
    · exact ⟨0, hfirst.trans hx1.symm⟩
    · apply forces_value ha hg x
      intro N
      obtain ⟨n, hn, hm, hmod⟩ := hremainder x 1 N hx0 (by omega)
      exact ⟨n, hn, hm, Or.inl ⟨hx0, hx10, by omega⟩⟩
  · apply forces_value ha hg x
    intro N
    obtain ⟨n, hn, hm, hmod⟩ := hremainder d r N hp.1 hr
    exact ⟨n, hn, hm, Or.inr ⟨d, r, hp, hmod⟩⟩

end A342158
