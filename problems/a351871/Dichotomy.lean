import OMAStatements.S_oeis_a351871

open OMA.S_oeis_a351871

namespace A351871

/-- A bounded term forces the preceding pair into a finite box. -/
theorem previous_le_square (x y : ℕ) (n : ℕ) :
    (st x y n).1 ≤ term x y (n + 2) ^ 2 ∧
    (st x y n).2 ≤ term x y (n + 2) ^ 2 := by
  let p := (st x y n).1
  let q := (st x y n).2
  let g := p.gcd q
  let z := g + (p + q) / g
  change p ≤ z ^ 2 ∧ q ≤ z ^ 2
  have hd : g ∣ p + q := Nat.dvd_add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
  have hsum : p + q ≤ z ^ 2 := by
    calc
      p + q = (p + q) / g * g := (Nat.div_mul_cancel hd).symm
      _ ≤ z * z := Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      _ = z ^ 2 := (pow_two z).symm
  omega

theorem tendsTo_of_injective (x y : ℕ)
    (hinj : Function.Injective (st x y)) :
    Filter.Tendsto (term x y) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let box : Set (ℕ × ℕ) := Set.Iic (b ^ 2) ×ˢ Set.Iic (b ^ 2)
  have hfinite : (st x y ⁻¹' box).Finite :=
    (Set.finite_Iic (b ^ 2)).prod (Set.finite_Iic (b ^ 2)) |>.preimage hinj.injOn
  obtain ⟨bound, hbound⟩ := hfinite.bddAbove
  refine ⟨bound + 3, fun j hj => ?_⟩
  by_contra! hlt
  let k := j - 2
  have hkj : k + 2 = j := by dsimp [k]; omega
  have hpair := previous_le_square x y k
  rw [hkj] at hpair
  have hsq : term x y j ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hlt) 2
  have hmem : k ∈ st x y ⁻¹' box :=
    ⟨hpair.1.trans hsq, hpair.2.trans hsq⟩
  have := hbound hmem
  omega

theorem periodic_of_repeat (x y : ℕ) {i j : ℕ} (hij : i < j)
    (hrepeat : st x y i = st x y j) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n := by
  have hshift (k : ℕ) : st x y (i + k) = st x y (j + k) := by
    induction k with
    | zero => simpa using hrepeat
    | succ k ih =>
      exact congrArg (fun s : ℕ × ℕ =>
        (s.2, s.1.gcd s.2 + (s.1 + s.2) / s.1.gcd s.2)) ih
  refine ⟨i, j - i, by omega, fun n hn => ?_⟩
  have hleft : i + (n - i) = n := by omega
  have hright : j + (n - i) = n + (j - i) := by omega
  have h := hshift (n - i)
  rw [hleft, hright] at h
  exact congrArg Prod.fst h.symm

/-- Every seed either escapes to infinity or eventually repeats. -/
theorem dichotomy (x y : ℕ) :
    Filter.Tendsto (term x y) Filter.atTop Filter.atTop ∨
      (∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n) := by
  by_cases hinj : Function.Injective (st x y)
  · exact Or.inl (tendsTo_of_injective x y hinj)
  · right
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, h⟩ := hinj
    push Not at h
    rcases lt_or_gt_of_ne h.2 with hij | hji
    · exact periodic_of_repeat x y hij h.1
    · exact periodic_of_repeat x y hji h.1.symm

private theorem odd_state (x y : ℕ) (hx : Odd x) (hy : Odd y) (n : ℕ) :
    Odd (st x y n).1 ∧ Odd (st x y n).2 := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih =>
    let p := (st x y n).1
    let q := (st x y n).2
    let g := p.gcd q
    have hp : Odd p := ih.1
    have hq : Odd q := ih.2
    have hd₁ : g ∣ p := Nat.gcd_dvd_left p q
    have hd₂ : g ∣ q := Nat.gcd_dvd_right p q
    have hp' : Odd (p / g * g) := (Nat.div_mul_cancel hd₁).symm ▸ hp
    have hq' : Odd (q / g * g) := (Nat.div_mul_cancel hd₂).symm ▸ hq
    refine ⟨hq, ?_⟩
    change Odd (g + (p + q) / g)
    rw [Nat.add_div_of_dvd_right hd₁]
    exact (Nat.Odd.of_mul_right hp').add_even ((Nat.Odd.of_mul_left hp').add_odd (Nat.Odd.of_mul_left hq'))

private theorem restart (x y i k : ℕ) :
    st (st x y i).1 (st x y i).2 k = st x y (i + k) := by
  induction k with
  | zero => exact Prod.eta _
  | succ k ih =>
    exact congrArg (fun s : ℕ × ℕ =>
      (s.2, s.1.gcd s.2 + (s.1 + s.2) / s.1.gcd s.2)) ih

/-- To prove the odd branch, it suffices to rule out odd periodic points. -/
theorem odd_tendsTo_of_no_cycles
    (hcycle : ∀ u v p : ℕ, Odd u → Odd v → 0 < p → st u v p ≠ (u, v))
    (x y : ℕ) (hx : Odd x) (hy : Odd y) :
    Filter.Tendsto (term x y) Filter.atTop Filter.atTop := by
  apply tendsTo_of_injective
  have hrepeat (i j : ℕ) (hij : i < j) (heq : st x y i = st x y j) : False := by
    obtain ⟨hu, hv⟩ := odd_state x y hx hy i
    apply hcycle (st x y i).1 (st x y i).2 (j - i) hu hv (by omega)
    rw [restart, show i + (j - i) = j by omega, ← heq]
  intro i j heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hrepeat i j hij heq
  · exact hrepeat j i hji heq.symm

/-- Bounded returns for the mixed-parity seeds and absence of odd cycles imply the exact target. -/
theorem target_of_cycle_exclusion_and_returns
    (hcycle : ∀ u v p : ℕ, Odd u → Odd v → 0 < p → st u v p ≠ (u, v))
    (hreturn : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ¬ (Odd x ∧ Odd y) →
      ∃ b, ∀ N, ∃ n, N ≤ n ∧ term x y n ≤ b) :
    type_of% @OMA.S_oeis_a351871.main := by
  intro x y hx hy
  constructor
  · rintro ⟨hox, hoy⟩
    exact odd_tendsTo_of_no_cycles hcycle x y hox hoy
  · intro heven
    rcases dichotomy x y with hdiv | hperiod
    · obtain ⟨b, hreturns⟩ := hreturn x y hx hy heven
      obtain ⟨N, hs⟩ := Filter.tendsto_atTop_atTop.mp hdiv (b + 1)
      obtain ⟨n, hn, hb⟩ := hreturns N
      have := hs n hn
      omega
    · exact hperiod

end A351871
