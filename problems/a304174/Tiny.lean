import Delay

namespace LongPath

open OMA.S_oeis_a304174 CRecord

def test (n : Nat) : Bool :=
  let v := run 36 n
  let h := Nat.shiftRight v 9
  let t := Nat.land v 511
  Nat.ble v 999998 &&
    Nat.ble (Nat.add (Nat.shiftLeft (Nat.mul (Nat.pow 3 32) 993) h) 1)
      (Nat.shiftLeft (Nat.mul (Nat.pow 3 t) n) 61)

def tests : Nat → Bool
  | 0 => true
  | m+1 => (Nat.beq (m+1) 993 || Nat.beq (m+1) 1986 || test (m+1)) && tests m

set_option maxRecDepth 8192 in
theorem tiny_ok : tests 2773 = true := by decide +kernel

theorem testing {m n} (a : tests m = true) (b : 0 < n) (c : n ≤ m)
    (u : n ≠ 993) (v : n ≠ 1986) : test n = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [tests,Bool.and_eq_true] at a
    rcases Nat.eq_or_lt_of_le c with eq|lt
    · rw [← eq, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at a
      tauto
    · exact ih a.2 (by omega)

theorem tiny {n h t} (r : Reaches n h t) (hn : 0 < n) (s : n < 2774)
    (u : n ≠ 993) (w : n ≠ 1986) : (2:ℚ)^h < record * 3^t * n := by
  have hv := testing tiny_ok hn (by omega) u w
  unfold test at hv
  let v := run 36 n
  have d : Nat.land v 511 = v % 512 := low_eq _ 9
  have a : Nat.shiftRight v 9 = v/512 := Nat.shiftRight_eq_div_pow _ 9
  have vz : v ≤ 999998 := Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp hv).1
  obtain ⟨i,j,e,b,q⟩ := run_ok rows_ok last_ok 36 n hn (by change v < _; omega)
  change v = _ at e
  obtain ⟨rfl,rfl⟩ := unique r q
  have et : v%512 = t := by omega
  have eh : v/512 = h := by omega
  have p := Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp hv).2
  change (3^32 * 993) <<< (Nat.shiftRight v 9) + 1 ≤ (3^(Nat.land v 511) * n) <<< 61 at p
  rw [d,a,et,eh,Nat.shiftLeft_eq,Nat.shiftLeft_eq] at p
  have z : 3^32 * 993 * 2^h < 3^t * n * 2^61 := p
  have c : (3:ℚ)^32 * 993 * 2^h < 3^t * n * 2^61 := by exact_mod_cast z
  unfold record
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  rw [mul_comm ((2:ℚ)^h), mul_assoc ((2:ℚ)^61), mul_comm ((2:ℚ)^61)]
  exact c

theorem champ : Reaches 993 61 32 := by
  have e : run 36 993 = 512*61+32 := by decide +kernel
  obtain ⟨i,j,r,b,q⟩ := run_ok rows_ok last_ok 36 993 (by decide) (by omega)
  rw [show 61=i by omega, show 32=j by omega]
  exact q

end LongPath
