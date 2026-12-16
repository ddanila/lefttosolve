import OMAReductions.R_oeis_a205989_R1_H2_R1
import Mathlib

/-
Wilson's conjecture, A205989. Work with the least covering denominator.
H1 bounds the first candidate for lengths 2 through 100. H2 restricts
the least cover to at most four distinct prime factors and replaces
arbitrarily late digit positions by fourteen residue tests per block.
H3 is the remaining exclusion, with no infinite decimal orbits.
Source https://oeis.org/A205989 (statement by Sudharsan Rajendiran).
-/
namespace OMA.R_oeis_a205989_R1_H2_R1_H2_R1
open OMA.S_oeis_a205989

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100 → ∃ p ∈ Cands n, 2*p ≤ 3*10^n

def H2 : Prop :=
  ∀ n k : ℕ, 100 < n → 0 < k → k < 14*10^n →
    IsLeast {x : ℕ | 0 < x ∧ ∀ a < 10^n, ∃ i : ℕ, 10^n * (10^i % x) / x = a} k →
    k.primeFactors.card ≤ 4 ∧
    (k < 2*10^n → orderOf (10 : ZMod k) = k.totient ∧
      ∃ r j : ℕ, r.Prime ∧ k = r^j ∧ 2*10^n < k+r ∧ 0 < j) ∧
    ∃ d q c m : ℕ, k = d*q ∧ (d = 1 ∨ (d = 2 ∧ 792*10^n ≤ 100*k)) ∧
      Nat.Coprime 10 q ∧ 10^4 = d*c ∧ 1 ≤ m ∧ d*m ≤ 14 ∧
      m * orderOf (10 : ZMod q) = q.totient ∧
      ∀ a < 10^n, (∃ i : Fin 4, 10^n * (10^i.val % k) / k = a) ∨
        ∃ j : Fin 14,
          let r := (a*q + 10^n - 1) / 10^n + j.val
          r < q ∧ 10^n*r/q = a ∧
          ∃ e : Fin m, ∃ w : (ZMod q)ˣ,
            (c : ZMod q) * (10^e.val * (w : ZMod q)^m) = r

def H3 : Prop :=
  ∀ n p : ℕ, 100 < n → IsLeast (Cands n) p → 2*10^n + 1 < p + p.sqrt →
    ∀ k : ℕ, 3*10^n ≤ 2*k → k < p → k < 7^(Nat.log 7 (2*10^n)+1) →
    ¬ (
    k.primeFactors.card ≤ 4 ∧
    (k < 2*10^n → orderOf (10 : ZMod k) = k.totient ∧
      ∃ r j : ℕ, r.Prime ∧ k = r^j ∧ 2*10^n < k+r ∧ 0 < j) ∧
    ∃ d q c m : ℕ, k = d*q ∧ (d = 1 ∨ (d = 2 ∧ 792*10^n ≤ 100*k)) ∧
      Nat.Coprime 10 q ∧ 10^4 = d*c ∧ 1 ≤ m ∧ d*m ≤ 14 ∧
      m * orderOf (10 : ZMod q) = q.totient ∧
      ∀ a < 10^n, (∃ i : Fin 4, 10^n * (10^i.val % k) / k = a) ∨
        ∃ j : Fin 14,
          let r := (a*q + 10^n - 1) / 10^n + j.val
          r < q ∧ 10^n*r/q = a ∧
          ∃ e : Fin m, ∃ w : (ZMod q)ˣ,
            (c : ZMod q) * (10^e.val * (w : ZMod q)^m) = r)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a205989_R1_H2_R1.H2 := by
  classical
  intro small classify exclude n p hn hp far k low lt limit _ cover
  have large : 100 < n := by
    by_contra! h
    obtain ⟨r,hr,hr'⟩ := small n hn h
    have := hp.2 hr
    omega
  have big : 0 < 10^n := by positivity
  let S := {x : ℕ | 0 < x ∧ ∀ a < 10^n, ∃ i : ℕ, 10^n * (10^i % x) / x = a}
  have hk : k ∈ S := ⟨by omega,cover⟩
  have ex : ∃ x, x ∈ S := ⟨k,hk⟩
  let j := Nat.find ex
  have least : IsLeast S j := ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  have jk : j ≤ k := least.2 hk
  have jl : 3*10^n ≤ 2*j := by
    by_contra! h
    have cand := OMA.R_oeis_a205989_R1.candidate_of_small (by omega : 1 ≤ n)
      least.1.1 h least.1.2
    have := hp.2 cand
    omega
  have cap : j < 14*10^n := by
    have := Nat.pow_log_le_self 7 (by omega : 2*10^n ≠ 0)
    rw [pow_succ] at limit
    omega
  exact exclude n p large hp far j jl (by omega) (by omega) (classify n j large least.1.1 cap least)

end OMA.R_oeis_a205989_R1_H2_R1_H2_R1
