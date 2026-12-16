import OMAReductions.R_oeis_a350877_R1

/-!
The potential time + value never increases during halving, and each
addition increases it by at most one plus the next unused prime.
Hence the next prime at time n has square at least n. A small value
one step later must have come from halving. Iterate this implication.
-/
namespace SisyphusWindow
open OMA.S_oeis_a350877

private noncomputable def state (n : ℕ) := step^[n] (1,0)

private theorem update (n : ℕ) : state (n+1) = step (state n) :=
  Function.iterate_succ_apply' step n (1,0)

private theorem budget (n : ℕ) : 0 < (state n).1 ∧
    n + (state n).1 ≤ 1 + (state n).2 * (Nat.nth Nat.Prime (state n).2 + 1) := by
  induction n with
  | zero => exact ⟨by decide,by simp [state]⟩
  | succ n ih =>
    rw [update]
    obtain ⟨hp,h⟩ := ih
    generalize state n = s at *
    rcases s with ⟨x,k⟩
    simp only [step] at *
    split
    · rename_i he
      obtain ⟨r,hr⟩ := he
      simp only
      omega
    · simp only
      have e : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (k+1) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
      have b := Nat.mul_le_mul_left k (Nat.add_le_add_right e 1)
      rw [Nat.add_mul,one_mul]
      omega

private theorem back (n : ℕ) (h : sisyphus (n+1)^2 < n) :
    sisyphus n = 2*sisyphus (n+1) := by
  change (state (n+1)).1^2 < n at h
  change (state n).1 = 2*(state (n+1)).1
  rw [update] at h ⊢
  obtain ⟨hp,hb⟩ := budget n
  generalize state n = s at *
  rcases s with ⟨x,k⟩
  simp only [step] at *
  split at h
  · rename_i he
    rw [if_pos he]
    obtain ⟨r,hr⟩ := he
    simp only
    omega
  · simp only at h
    have low := Nat.add_two_le_nth_prime k
    have bound := Nat.mul_le_mul_right (Nat.nth Nat.Prime k + 1) low
    nlinarith

theorem window (n d : ℕ) (h : (2^d*sisyphus (n+d))^2 < n) :
    sisyphus n = 2^d*sisyphus (n+d) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [show n+d.succ = n+1+d by omega,pow_succ' (2 : ℕ) d,mul_assoc] at h ⊢
    have b : (2^d*sisyphus (n+1+d))^2 < n := by nlinarith
    have e := ih (n+1) (by omega)
    rw [back n (by rw [e]; exact b), e]

end SisyphusWindow

theorem OMA.solution : OMA.R_oeis_a350877_R1.H1 :=
  SisyphusWindow.window
