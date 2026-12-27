import OMAReductions.R_oeis_a373443_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Counterexample to H1 of the bounded discriminant reduction for A373443.
The original representation conjecture is separate from this sieve.
-/

namespace BoundedDiscriminant

private def misses (b m lo : ℕ) : Bool :=
  (List.range m).all fun y => decide (lo ≤ y → b % m ≠ y^2 % m)

private def small (n : ℕ) : Bool :=
  (List.range 24).all fun m =>
    decide (1 < m → m.Coprime 30 → misses (8*n+1) m 1 = true)

private def wide (n : ℕ) : Bool :=
  (List.range 14).all fun e => (List.range 250).all fun m =>
    let d := 2^e
    decide (2 ≤ d → m ≤ 8*d-3 →
      2*(3*d*m)^2 ≤ n → n ≤ (3*d*m)*((8*d-3)*m) →
      m%2 = 1 → Nat.Coprime 3 m → misses (8*n+1) m 0 = true)

private theorem unsquare {b m lo y : ℕ} (h : misses b m lo = true)
    (hy : lo ≤ y) (hu : y < m) : b % m ≠ y^2 % m := by
  unfold misses at h
  exact of_decide_eq_true (List.all_eq_true.mp h y (List.mem_range.mpr hu)) hy

-- The two inequalities already force 11989 ≤ d*m < 15956 throughout this band.
-- If e ≤ 5 then d ≤ 32 and m ≤ 253, too small. Hence d ≥ 64 and m < 250.
private theorem bounds {n d m e : ℕ} (nl : 3449504104 ≤ n) (nu : n ≤ 4582174489)
    (hd : d = 2^e) (hm : m ≤ 8*d-3) (lo : 2*(3*d*m)^2 ≤ n)
    (hi : n ≤ (3*d*m)*((8*d-3)*m)) : e < 14 ∧ m < 250 := by
  have cap : 2 * (3*(d*m))^2 ≤ 4582174489 := by
    rw [← Nat.mul_assoc]
    exact lo.trans nu
  have top : d*m < 15956 := by
    by_contra! h
    have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 h) 2
    omega
  have bot : 11989 ≤ d*m := by
    have b : 3449504104 ≤ 24*(d*m)^2 := calc
      _ ≤ (3*d*m)*((8*d-3)*m) := nl.trans hi
      _ ≤ (3*d*m)*(8*d*m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = _ := by ring
    by_contra! h
    have := Nat.pow_le_pow_left (show d*m ≤ 11988 by omega) 2
    omega
  have smallD : 6 ≤ e := by
    by_contra! h
    have d32 : d ≤ 32 := by
      rw [hd]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 5 by omega)
    have := Nat.mul_le_mul d32 (show m ≤ 253 by omega)
    omega
  have d64 : 64 ≤ d := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) smallD
  constructor
  · have pm : 0 < m := by
      by_contra! h
      have hm0 : m = 0 := by omega
      simp [hm0] at bot
    have h := Nat.le_mul_of_pos_right d pm
    by_contra! bad
    have d14 : 16384 ≤ d := by
      rw [hd]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  · have := Nat.mul_le_mul_right m d64
    omega

private theorem refutes {n x j : ℕ}
    (nl : 3449504104 ≤ n) (nu : n ≤ 4582174489)
    (hx : x%3 ≠ 0) (hj : 6*(x+j)+9 < 16*1024)
    (eq : (192*1024-9-12*j)^2 = 8*n+1+384*1024*(4*x+3))
    (five : (8*n+1)%5=2 ∨ (8*n+1)%5=3)
    (hs : small n = true) (hw : wide n = true) :
    ¬ OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h
  refine h 1024 x j n (Or.inl rfl) hx hj eq five ?_ ?_
  · intro m ml mu c y yl yu
    unfold small at hs
    have r := List.all_eq_true.mp hs m (List.mem_range.mpr (by omega))
    exact unsquare (of_decide_eq_true r ml c) yl yu
  · rintro d m ⟨e, hd⟩ dl odd c mu lo hi y yu
    obtain ⟨he,hm⟩ := bounds nl nu hd mu lo hi
    subst d
    unfold wide at hw
    have a := List.all_eq_true.mp hw e (List.mem_range.mpr he)
    have b := List.all_eq_true.mp a m (List.mem_range.mpr hm)
    exact unsquare (of_decide_eq_true b dl mu lo hi (Nat.odd_iff.mp odd) c) (Nat.zero_le y) yu

/-- The points found by a separate enumeration, in (x,j,n) order. -/
def examples : List (ℕ × ℕ × ℕ) :=
  [(1150, 39, 4582174489), (1046, 86, 4575007012),
   (170, 615, 4441907929), (241, 1436, 3974035102),
   (175, 1530, 3936588784), (817, 1786, 3674658544),
   (539, 2099, 3566597197), (187, 2466, 3449504104)]

private def passes (x j n : ℕ) : Bool :=
  decide (3449504104 ≤ n ∧ n ≤ 4582174489 ∧
    x%3 ≠ 0 ∧ 6*(x+j)+9 < 16*1024 ∧
    (192*1024-9-12*j)^2 = 8*n+1+384*1024*(4*x+3) ∧
    ((8*n+1)%5=2 ∨ (8*n+1)%5=3) ∧
    small n = true ∧ wide n = true)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem checked : examples.all (fun r => passes r.1 r.2.1 r.2.2) = true := by
  decide +kernel

theorem counterexample {x j n : ℕ} (h : (x,j,n) ∈ examples) :
    ¬ OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H1_R1.H1 := by
  have v : passes x j n = true := List.all_eq_true.mp checked (x,j,n) h
  unfold passes at v
  obtain ⟨nl,nu,hx,hj,eq,five,hs,hw⟩ := of_decide_eq_true v
  exact refutes nl nu hx hj eq five hs hw

end BoundedDiscriminant

theorem OMA.disproof : ¬ (OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H1_R1.H1) := by
  exact BoundedDiscriminant.counterexample (x := 1150) (j := 39) (n := 4582174489)
    (by decide)
