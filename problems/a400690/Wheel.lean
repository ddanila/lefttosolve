import Mathlib

/-!
A400690 R2.H1. Following @ordinarybob's twenty-block criterion,
use the two possible signs separately and lift the sieve to modulus 5005.
-/
namespace ClusterWheel

/-- Count the signs that survive division by 5, 7, 11 and 13.
Adding 5004 instead of subtracting 1 also works when t = 0. -/
def choices (t : ℕ) : ℕ :=
  (if Nat.gcd 5005 (6*t+5004) = 1 then 1 else 0) +
  (if Nat.gcd 5005 (6*t+1) = 1 then 1 else 0)

/-- Number of surviving assignments on the first k blocks. -/
def ways (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => choices (r+k) * ways r k

lemma transfer {p x : ℕ} (hp : p.Prime) (big : 5005 < p)
    (e : p % 5005 = x % 5005) : Nat.gcd 5005 x = 1 := by
  have hc : Nat.Coprime 5005 p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le.mpr big) (Nat.le_of_dvd (by decide) h))).symm
  rw [Nat.gcd_rec, ← e, ← Nat.gcd_rec]
  exact hc

theorem survives {b : ℕ} (hb : 1000000 < b)
    (hit : ∀ z : ℕ, b ≤ z → z ≤ b+19 → (6*z-1).Prime ∨ (6*z+1).Prime) :
    0 < ways (b%5005) 20 := by
  suffices ∀ k ≤ 20, 0 < ways (b%5005) k from this 20 le_rfl
  intro k hk
  induction k with
  | zero => simp [ways]
  | succ k ih =>
    rw [ways]
    apply Nat.mul_pos _ (ih (by omega))
    unfold choices
    rcases hit (b+k) (by omega) (by omega) with hp|hp
    · have h := transfer (x := 6*(b%5005+k)+5004) hp (by omega) (by omega)
      rw [if_pos h]
      omega
    · have h := transfer (x := 6*(b%5005+k)+1) hp (by omega) (by omega)
      rw [if_pos h]
      omega

def residues : List ℕ := (List.range 5005).filter (fun r => 0 < ways r 20)

theorem necessary {b : ℕ} (hb : 1000000 < b)
    (hit : ∀ z : ℕ, b ≤ z → z ≤ b+19 → (6*z-1).Prime ∨ (6*z+1).Prime) :
    b%5005 ∈ residues := by
  simp only [residues, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨Nat.mod_lt _ (by decide), survives hb hit⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem size : residues.length = 138 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem checked : residues.all (fun r => decide (4 ≤ ways r 20 ∧ ways r 20 ≤ 64)) = true := by
  decide +kernel

theorem limits {b : ℕ} (hb : 1000000 < b)
    (hit : ∀ z : ℕ, b ≤ z → z ≤ b+19 → (6*z-1).Prime ∨ (6*z+1).Prime) :
    4 ≤ ways (b%5005) 20 ∧ ways (b%5005) 20 ≤ 64 :=
  of_decide_eq_true (List.all_eq_true.mp checked _ (necessary hb hit))

/-- Blocks on which both signs survive this sieve. -/
def free (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => free r k + if choices (r+k) = 2 then 1 else 0

lemma ways_pow (r k : ℕ) (h : 0 < ways r k) : ways r k = 2 ^ free r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ways] at h ⊢
    have hl := Nat.pos_of_mul_pos_right h
    have hr := Nat.pos_of_mul_pos_left h
    have hc : choices (r+k) = 1 ∨ choices (r+k) = 2 := by
      unfold choices at hl ⊢
      split_ifs at * <;> omega
    rw [ih hr, free]
    rcases hc with h1|h2
    · simp [h1]
    · simp [h2, pow_succ, Nat.mul_comm]

/-- Every solution has between fourteen and eighteen forced signs. -/
theorem forced {b : ℕ} (hb : 1000000 < b)
    (hit : ∀ z : ℕ, b ≤ z → z ≤ b+19 → (6*z-1).Prime ∨ (6*z+1).Prime) :
    14 ≤ 20 - free (b%5005) 20 ∧ 20 - free (b%5005) 20 ≤ 18 := by
  have h := limits hb hit
  rw [ways_pow _ _ (survives hb hit)] at h
  have h1 : 2 ≤ free (b%5005) 20 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.1
  have h2 : free (b%5005) 20 ≤ 6 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.2
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem total : (residues.map (fun r => ways r 20)).sum = 2736 := by decide +kernel

end ClusterWheel
