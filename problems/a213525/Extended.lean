import OMAReductions.R_oeis_a213525_R1_H2_R1_H4_R1_H3_R1

/-!
# A sharper delay bound

Reuse the bit table and the extraction lemmas of the signed proof in
this separate module. Keep only the first 43 levels and set aside five
candidate pairs. Delays.lean checks all five and decodes the indices.
-/
namespace ShortWindow

/-- Bitwise union of the first n sets. -/
private def combine (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => combine f n ||| f n

private def squares : ℕ := combine (fun x => 2^(x*x)) 1024
private def sums : ℕ := combine (fun y => squares <<< (3*y*y)) 588
private def norms : ℕ := ((sums &&& (2^1048576-1)) >>> 1) <<< 1

private def offset (u j : ℕ) : ℕ :=
  7*u*j - (49*j*j + 15*j)/2

private def window (u : ℕ) : ℕ := 2^(7*u+17)-1

private def stepThree : ℕ → ℕ
  | 0 => 0
  | n+1 => (stepThree n <<< 3) ||| 1

private def admissible (u : ℕ) : ℕ :=
  (stepThree 6100 <<< (u*u%3)) &&& window u

private theorem unpack {f : ℕ → ℕ} {n i : ℕ}
    (h : (combine f n).testBit i = true) : ∃ j < n, (f j).testBit i = true := by
  induction n with
  | zero => simp [combine] at h
  | succ n ih =>
    rw [combine, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, by omega, hj'⟩
    · exact ⟨n, by omega, h⟩

private theorem residue (n i : ℕ) (h : i < n) :
    (stepThree n).testBit (3*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [stepThree, Nat.testBit_or, Bool.or_eq_true]
    cases i with
    | zero => right; decide
    | succ i =>
      left
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega), by
        rw [show 3*(i+1)-3 = 3*i by omega]
        exact ih i (by omega)⟩

private theorem atQ (u q : ℕ) (hu : u ≤ 2600) (hq : q < 7*u+17)
    (hm : q % 3 = u*u % 3) : (admissible u).testBit q = true := by
  rw [admissible, Nat.testBit_and, Nat.testBit_shiftLeft, window,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true (by omega), ?_⟩, decide_eq_true hq⟩
  rw [show q - u*u%3 = 3*(q/3) by omega]
  exact residue _ _ (by omega)

private theorem extract (z : ℕ) (h : norms.testBit z = true) :
    0 < z ∧ ∃ x y : ℤ, (z:ℤ) = x^2+x*y+y^2 := by
  rw [norms, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight] at h
  obtain ⟨hz, h⟩ := h
  rw [show 1+(z-1) = z by omega, Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨y, _, hy⟩ := unpack (f := fun y => squares <<< (3*y*y)) h.1
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hy
  obtain ⟨x, _, hx⟩ := unpack (f := fun x => 2^(x*x)) hy.2
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hx
  have he : z = x*x+3*y*y := by omega
  refine ⟨hz, (x:ℤ)-y, 2*y, ?_⟩
  rw [he]
  push_cast
  ring

private theorem level (u j : ℕ) (hu : 1800 ≤ u) (hj : 42*j ≤ u) :
    2*(offset u j:ℤ) = 14*(u:ℤ)*j-49*(j:ℤ)^2-15*j := by
  have b : 49*j*j+15*j ≤ 2*(7*u*j) := by
    nlinarith [Nat.mul_le_mul_right j hj, Nat.mul_le_mul_right j hu]
  have p := Nat.even_mul_succ_self j
  obtain ⟨k,hk⟩ := p
  have eq : 49*j*j+15*j = 2*(49*k-17*j) := by
    rw [Nat.mul_sub_left_distrib]
    rw [mul_add,mul_one] at hk
    rw [mul_assoc 49 j j]
    omega
  have d : 2*((49*j*j+15*j)/2) = 49*j*j+15*j := by omega
  have r : 2*offset u j + (49*j*j+15*j) = 14*u*j := by
    unfold offset
    rw [Nat.mul_sub_left_distrib]
    rw [show 14*u*j=2*(7*u*j) by ring]
    omega
  zify at r
  linear_combination r

def late (u q : ℤ) : Prop :=
  (u = 1944 ∧ q = 11238) ∨ (u = 2110 ∧ q = 5797) ∨ (u = 2212 ∧ q = 11185) ∨
  (u = 2371 ∧ q = 9550) ∨ (u = 2388 ∧ q = 15936)

private def skipAt (a b u : ℕ) := if u = a then 2^b else 0
private def skip (u : ℕ) :=
  skipAt 1944 11238 u ||| skipAt 2110 5797 u ||| skipAt 2212 11185 u |||
  skipAt 2371 9550 u ||| skipAt 2388 15936 u
private def first (u : ℕ) : ℕ :=
  combine (fun j => (norms >>> offset u j) &&& window u) 43
private def enough (u : ℕ) : Bool :=
  ((first u ||| skip u) &&& admissible u) == admissible u

private theorem skipped (a b u q : ℕ) :
    (skipAt a b u).testBit q = true ↔ (u:ℤ) = a ∧ (q:ℤ) = b := by
  by_cases h : u = a
  · simp [skipAt, h, Nat.testBit_two_pow, eq_comm]
  · simp [skipAt, h]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem run0 : ∀ i : Fin 110, enough (1800+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem run110 : ∀ i : Fin 110, enough (1910+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem run220 : ∀ i : Fin 110, enough (2020+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem run330 : ∀ i : Fin 110, enough (2130+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem run440 : ∀ i : Fin 110, enough (2240+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem run550 : ∀ i : Fin 110, enough (2350+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem run660 : ∀ i : Fin 110, enough (2460+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem run770 : ∀ i : Fin 31, enough (2570+i.val) = true := by decide +kernel

private theorem adequate (u : ℕ) (lo : 1800 ≤ u) (hi : u ≤ 2600) : enough u = true := by
  by_cases h0 : u < 1910
  · have h := run0 ⟨u - 1800, by omega⟩
    dsimp only at h
    rwa [show 1800 + (u - 1800) = u by omega] at h
  by_cases h110 : u < 2020
  · have h := run110 ⟨u - 1910, by omega⟩
    dsimp only at h
    rwa [show 1910 + (u - 1910) = u by omega] at h
  by_cases h220 : u < 2130
  · have h := run220 ⟨u - 2020, by omega⟩
    dsimp only at h
    rwa [show 2020 + (u - 2020) = u by omega] at h
  by_cases h330 : u < 2240
  · have h := run330 ⟨u - 2130, by omega⟩
    dsimp only at h
    rwa [show 2130 + (u - 2130) = u by omega] at h
  by_cases h440 : u < 2350
  · have h := run440 ⟨u - 2240, by omega⟩
    dsimp only at h
    rwa [show 2240 + (u - 2240) = u by omega] at h
  by_cases h550 : u < 2460
  · have h := run550 ⟨u - 2350, by omega⟩
    dsimp only at h
    rwa [show 2350 + (u - 2350) = u by omega] at h
  by_cases h660 : u < 2570
  · have h := run660 ⟨u - 2460, by omega⟩
    dsimp only at h
    rwa [show 2460 + (u - 2460) = u by omega] at h
  have h := run770 ⟨u - 2570, by omega⟩
  dsimp only at h
  rwa [show 2570 + (u - 2570) = u by omega] at h

theorem first43 (u q : ℤ) (lo : 1800 ≤ u) (hi : u ≤ 2600)
    (hq : 0 ≤ q) (top : q < 7*u+17) (six : 6 ∣ 7*u^2+14*q-15*u) :
    late u q ∨ ∃ j v w : ℤ, 0 ≤ j ∧ j ≤ 42 ∧
      2*q+14*u*j-49*j^2-15*j = 2*(v^2+v*w+w^2) := by
  lift u to ℕ using (by omega)
  lift q to ℕ using hq
  have hm : q%3 = u*u%3 := by rw [sq] at six; omega
  have hl : 1800 ≤ u := by omega
  have hu : u ≤ 2600 := by omega
  have b := atQ u q hu (by omega) hm
  have h := adequate u hl hu
  rw [enough, beq_iff_eq] at h
  have hc := congrArg (fun m : ℕ => m.testBit q) h
  rw [Nat.testBit_and, Nat.testBit_or, b, Bool.and_true, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · right
    obtain ⟨j,hj,e⟩ := unpack (f := fun j => (norms >>> offset u j) &&& window u) hc
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at e
    obtain ⟨_,x,y,he⟩ := extract _ e.1
    refine ⟨j,x,y,by omega,by omega,?_⟩
    push_cast at he
    linear_combination 2*he - level u j hl (by omega)
  · left
    simpa only [skip, Nat.testBit_or, Bool.or_eq_true, skipped, or_assoc, late, Nat.cast_ofNat] using hc

end ShortWindow
#print axioms ShortWindow.first43
