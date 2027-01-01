import OMAReductions.R_oeis_a213525_R1_H2_R1_H4_R1_H3_R1

-- Step oeis-a213525.R1.H2.R1.H4.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a213525.R1.H2.R1.H4.R1.H3.R1
-- Credit: @ddanila
-- H1 := ∀ u q : ℤ, 1800 ≤ u → u ≤ 2600 → 0 ≤ q → q < 7*u+17 →     6 * 4194304 ≤ 7*u^2+14*q-15*u → 6 ∣ 7*u^2+14*q-15*u →     (∀ j : ℤ, 0 ≤ j → 42*j ≤ u →       ∃ d t p : ℕ, 2*q+14*u*j-49*j^2-15*j = 2*(d:ℤ)^2*t ∧         Squarefree t ∧ p.Prime ∧ p ∣ t ∧ p%3 = 2) →     u = 2371 ∧ q = 9550

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/185e1d178d643b0dd2bbe3710fd8e23d28528847/proofs/oeis-a213525.R1.H2.R1.H4.R1.H1.lean#L113-L137
-- Credit: @retiredrats for the lemma Delay213.inert, used here as inert.

/-!
# Classifying the finite obstruction in A213525

Encode sets as natural numbers. The table of x² + 3y² detects
Eisenstein norms via (x-y)² + (x-y)(2y) + (2y)². Keep only positive
entries. The upper bounds on x and y need no completeness argument:
every bit used gives an actual witness.

In row u, shift a copy of the table by the offset at each level j.
The union covers every q satisfying the residue and window constraints
except possibly the designated pair. In particular we need no lower
bound on 7u² + 14q - 15u. Each set bit excludes the obstruction by
descent on d in x² + xy + y² = d²t.
-/

namespace NormWindow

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

private def cover (u : ℕ) : ℕ :=
  combine (fun j => (norms >>> offset u j) &&& window u) (u/42+1)

private def stepThree : ℕ → ℕ
  | 0 => 0
  | n+1 => (stepThree n <<< 3) ||| 1

private def admissible (u : ℕ) : ℕ :=
  (stepThree 6100 <<< (u*u%3)) &&& window u

private def spare (u : ℕ) : ℕ := if u = 2371 then 2^9550 else 0

private def ok (u : ℕ) : Bool :=
  ((cover u ||| spare u) &&& admissible u) == admissible u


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

private theorem whereBit (u q : ℕ) (h : ok u = true) (b : (admissible u).testBit q = true) :
    (u = 2371 ∧ q = 9550) ∨ ∃ j : ℕ, 42*j ≤ u ∧
      norms.testBit (offset u j + q) = true := by
  rw [ok, beq_iff_eq] at h
  have hc := congrArg (fun m : ℕ => m.testBit q) h
  rw [Nat.testBit_and, Nat.testBit_or, b, Bool.and_true, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · right
    obtain ⟨j, hj, e⟩ := unpack (f := fun j => (norms >>> offset u j) &&& window u) hc
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at e
    exact ⟨j, by omega, e.1⟩
  · left
    unfold spare at hc
    split at hc
    · have spareBit (n : ℕ) (b : (2^n : ℕ).testBit q = true) : n = q := by
        simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using b
      exact ⟨by assumption, (spareBit 9550 hc).symm⟩
    · simp at hc

private theorem inert (p : ℕ) (hp : p.Prime) (hm : p%3=2) (v w : ℤ)
    (hd : (p:ℤ) ∣ v^2+v*w+w^2) : (p:ℤ) ∣ v ∧ (p:ℤ) ∣ w := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  have eq : (v:ZMod p)^3 = (w:ZMod p)^3 := by
    linear_combination ((v:ZMod p)-w)*hd
  have restore (x : ZMod p) : (x^3)^(2*(p/3)+1) = x := by
    rw [← pow_mul,show 3*(2*(p/3)+1)=p-1+p by omega,pow_add,ZMod.pow_card]
    by_cases h : x = 0
    · simp [h]
    · rw [ZMod.pow_card_sub_one_eq_one h,one_mul]
  have same : (v:ZMod p) = (w:ZMod p) := by
    calc
      _ = _ := (restore (v:ZMod p)).symm
      _ = _ := by rw [eq, restore]
  rw [same] at hd
  have nd : (3:ZMod p) ≠ 0 := by
    have h0 : ¬ p ∣ 3 := fun h =>
      (show (3:ℕ) ≠ p by omega) ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp h0
  have ez : (3:ZMod p)*(w:ZMod p)^2 = 0 := by linear_combination hd
  have zw : (w:ZMod p)=0 := by simpa using (mul_eq_zero.mp ez).resolve_left nd
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (same.trans zw),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zw⟩

/-- Cancel the common factor p in the two coordinates as long as it occurs
in d. Otherwise it would have to occur twice in the squarefree factor. -/
private theorem impossible {p t : ℕ} (hp : p.Prime) (hm : p%3 = 2)
    (ht : Squarefree t) (hd : p ∣ t) (d : ℕ) (pos : 0 < d)
    (x y : ℤ) (e : (d:ℤ)^2*t = x^2+x*y+y^2) : False := by
  induction d using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    have dvd : (p:ℤ) ∣ x^2+x*y+y^2 := by
      rw [← e]
      exact dvd_mul_of_dvd_right (Nat.cast_dvd_cast hd) _
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert p hp hm x y dvd
    have eq : (d:ℤ)^2*t = (p:ℤ)^2 * (a^2+a*b+b^2) := by
      rw [e]
      ring
    by_cases h : p ∣ d
    · obtain ⟨c,rfl⟩ := h
      have cp : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
      have cl : c < p*c := lt_mul_of_one_lt_left cp hp.one_lt
      rw [Nat.cast_mul, mul_pow, mul_assoc] at eq
      exact ih c cl cp a b (mul_left_cancel₀ (by exact_mod_cast pow_ne_zero 2 hp.ne_zero) eq)
    · have dd : p^2 ∣ d^2*t := by
        apply Int.natCast_dvd_natCast.mp
        push_cast
        exact ⟨_, eq⟩
      have sqd : p^2 ∣ t := ((hp.coprime_iff_not_dvd.mpr h).pow 2 2).dvd_of_dvd_mul_left dd
      exact Nat.squarefree_iff_prime_squarefree.mp ht p hp (by rwa [← sq])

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

-- Check in batches to bound the memory used by kernel reduction.
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem batch0 : ∀ i : Fin 110, ok (1800+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem batch110 : ∀ i : Fin 110, ok (1910+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem batch220 : ∀ i : Fin 110, ok (2020+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem batch330 : ∀ i : Fin 110, ok (2130+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem batch440 : ∀ i : Fin 110, ok (2240+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem batch550 : ∀ i : Fin 110, ok (2350+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem batch660 : ∀ i : Fin 110, ok (2460+i.val) = true := by decide +kernel
set_option maxRecDepth 11000 in
set_option maxHeartbeats 8000000 in
private theorem batch770 : ∀ i : Fin 31, ok (2570+i.val) = true := by decide +kernel

private theorem checked (u : ℕ) (lo : 1800 ≤ u) (hi : u ≤ 2600) : ok u = true := by
  by_cases h0 : u < 1910
  · have h := batch0 ⟨u - 1800, by omega⟩
    dsimp only at h
    rwa [show 1800 + (u - 1800) = u by omega] at h
  by_cases h110 : u < 2020
  · have h := batch110 ⟨u - 1910, by omega⟩
    dsimp only at h
    rwa [show 1910 + (u - 1910) = u by omega] at h
  by_cases h220 : u < 2130
  · have h := batch220 ⟨u - 2020, by omega⟩
    dsimp only at h
    rwa [show 2020 + (u - 2020) = u by omega] at h
  by_cases h330 : u < 2240
  · have h := batch330 ⟨u - 2130, by omega⟩
    dsimp only at h
    rwa [show 2130 + (u - 2130) = u by omega] at h
  by_cases h440 : u < 2350
  · have h := batch440 ⟨u - 2240, by omega⟩
    dsimp only at h
    rwa [show 2240 + (u - 2240) = u by omega] at h
  by_cases h550 : u < 2460
  · have h := batch550 ⟨u - 2350, by omega⟩
    dsimp only at h
    rwa [show 2350 + (u - 2350) = u by omega] at h
  by_cases h660 : u < 2570
  · have h := batch660 ⟨u - 2460, by omega⟩
    dsimp only at h
    rwa [show 2460 + (u - 2460) = u by omega] at h
  have h := batch770 ⟨u - 2570, by omega⟩
  dsimp only at h
  rwa [show 2570 + (u - 2570) = u by omega] at h


theorem unique (u q : ℤ) (lo : 1800 ≤ u) (hi : u ≤ 2600)
    (hq : 0 ≤ q) (top : q < 7*u+17)
    (six : 6 ∣ 7*u^2+14*q-15*u)
    (bad : ∀ j : ℤ, 0 ≤ j → 42*j ≤ u →
      ∃ d t p : ℕ, 2*q+14*u*j-49*j^2-15*j = 2*(d:ℤ)^2*t ∧
        Squarefree t ∧ p.Prime ∧ p ∣ t ∧ p%3 = 2) :
    u = 2371 ∧ q = 9550 := by
  lift u to ℕ using (by omega)
  lift q to ℕ using hq
  have hm : q%3 = u*u%3 := by
    rw [sq] at six
    omega
  have hu : u ≤ 2600 := by omega
  have hl : 1800 ≤ u := by omega
  rcases whereBit u q (checked u hl hu) (atQ u q hu (by omega) hm) with exc|⟨j,hj,h⟩
  · omega
  obtain ⟨pos, x, y, he⟩ := extract _ h
  obtain ⟨d,t,p,eq,ht,hp,hd,hmod⟩ := bad j (by omega) (by omega)
  have heq : ((offset u j + q : ℕ):ℤ) = (d:ℤ)^2*t := by
    push_cast
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination eq + level u j hl hj
  have dp : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega] at heq
    simp at heq
    omega
  exact (impossible hp hmod ht hd d dp x y (heq.symm.trans he)).elim

end NormWindow

theorem OMA.solution : OMA.R_oeis_a213525_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro u q lo hi hq top _ six bad
  exact NormWindow.unique u q lo hi hq top six bad
