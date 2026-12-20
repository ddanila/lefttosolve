import Compatibility

/-! Finite compatibility of signed residues. No summability hypothesis. -/
namespace Windows263
open Filter Topology Compatibility263 ReducedSeries263

def residue (b D : ℕ → ℕ) (J : ℕ → ℤ) (i : ℕ) : ℤ :=
  (b (i+1):ℤ)*((b i:ℤ)*J i-D i) - (D (i+1):ℤ)

def locked (b D : ℕ → ℕ) (J : ℕ → ℤ) (i : ℕ) : Prop :=
  J (i+1) = (b i:ℤ)*J i-D i

/-- Two consecutive tests force the intervening carry to vanish. -/
theorem adjacent (b D : ℕ → ℕ) (J : ℕ → ℤ) (i : ℕ)
    (small : |residue b D J i| *(b (i+2):ℤ) + |residue b D J (i+1)| + D (i+2)
      < (b (i+1):ℤ)*b (i+2)) : locked b D J i := by
  let z := J (i+1)-((b i:ℤ)*J i-D i)
  have eq : z*((b (i+1):ℤ)*b (i+2)) =
      residue b D J (i+1) + D (i+2) - residue b D J i*b (i+2) := by
    unfold z residue
    ring
  have lt : |z| *((b (i+1):ℤ)*b (i+2)) < (b (i+1):ℤ)*b (i+2) := by
    conv => lhs; rhs; rw [← abs_of_nonneg (show 0 ≤ (b (i+1):ℤ)*b (i+2) by positivity)]
    rw [← abs_mul,eq]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (b (i+2):ℤ) by positivity)]
    have h := abs_add_le (residue b D J (i+1)) (D (i+2):ℤ)
    rw [abs_of_nonneg (show 0 ≤ (D (i+2):ℤ) by positivity)] at h
    linarith
  have h : |z| < 1 := by
    by_contra! hz
    exact lt.not_ge (le_mul_of_one_le_left (by positivity) hz)
  rw [abs_lt] at h
  exact sub_eq_zero.mp (show z = 0 by omega)

theorem shift (b D : ℕ → ℕ) (J : ℕ → ℤ) (i : ℕ)
    (h : locked b D J i) (k : locked b D J (i+1)) :
    residue b D J i = J (i+2) := by
  unfold locked at h k
  unfold residue
  rw [← h,k]

def block (b : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => block b m k * b (m+k)

/-- Every start index imposes a congruence on the same endpoint. -/
theorem transport (b D : ℕ → ℕ) (J : ℕ → ℤ) (m k : ℕ)
    (step : ∀ i, D (i+1) = D i*b i)
    (h : ∀ i, m ≤ i → i < m+k → locked b D J i) :
    D (m+k) = D m*block b m k ∧
    (D m:ℤ) ∣ (block b m k:ℤ)*J m-J (m+k) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    obtain ⟨eq,a,ha⟩ := ih (fun i l r => h i l (by omega))
    have hj := h (m+k) (by omega) (by omega)
    unfold locked at hj
    rw [← Nat.add_assoc,step,hj,block,eq]
    refine ⟨by ring, (b (m+k):ℤ)*a+block b m k,?_⟩
    push_cast
    linear_combination (b (m+k):ℤ)*ha

def prefD (b : ℕ → ℕ) (q i : ℕ) := q * prodB b i

theorem nextD (b : ℕ → ℕ) (q i : ℕ) :
    prefD b q (i+1) = prefD b q i*b i := by
  simp [prefD,prodB,Finset.prod_range_succ,mul_assoc]

theorem signed (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (q : ℕ) (J : ℕ → ℤ) (i : ℕ) :
    (residue b (prefD b q) J i:ℝ) = -defect b q J i*b (i+1) := by
  have p : (0:ℝ) < b (i+1) := by exact_mod_cast hb _
  unfold residue defect
  rw [nextD]
  unfold prefD
  push_cast
  field_simp
  ring

/-- A fixed margin below one gives simultaneous compatibility on all
sufficiently late intervals, with no rate on the input. -/
theorem eventual (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (q : ℕ) (hq : 0 < q) (J : ℕ → ℤ) (c : ℝ) (cl : c < 1)
    (test : ∀ᶠ i in atTop, |defect b q J i| ≤ c) :
    ∀ᶠ i in atTop, locked b (prefD b q) J i := by
  let D := prefD b q
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have pos (i : ℕ) : (0:ℝ) < b i := by exact_mod_cast hb _
  have dp (i : ℕ) : 0 < (D i:ℝ) := by
    exact_mod_cast Nat.mul_pos hq (Finset.prod_pos (s := Finset.range i) (f := b) fun i _ => hb i)
  have tail : Tendsto (fun i => A i * (1/(b i:ℝ))) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using lim
  have zero : Tendsto (fun i => (D i:ℝ)*(1/(b (i+1):ℝ))) atTop (𝓝 0) :=
    Orbit263.remainder (fun i => b i) (fun i => D i) (fun i => 1/(b i:ℝ))
      dp (fun i => one_div_pos.mpr (pos i)) (fun i => by
        unfold D
        rw [nextD,Nat.cast_mul]) inv tail
  have large : Tendsto (fun i => (b i:ℝ)) atTop atTop := by
    have big : Tendsto A atTop atTop := by
      unfold A
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
    refine tendsto_atTop.2 fun C => ?_
    filter_upwards [lim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
      big.eventually (eventually_ge_atTop (2*C))] with i l r
    linarith [(div_lt_iff₀ (pos i)).mp l]
  have small := ((tendsto_const_nhds (x := c)).div_atTop large).add zero
  have late := (tendsto_add_atTop_nat 1).eventually
    (small.eventually (gt_mem_nhds (show (0:ℝ)+0 < 1-c by linarith)))
  filter_upwards [test,(tendsto_add_atTop_nat 1).eventually test,late] with i h k t
  change c / b (i+1) + D (i+1)*(1/(b (i+2):ℝ)) < 1-c at t
  apply adjacent
  have a := pos (i+1)
  have d := pos (i+2)
  have aux : c*b (i+2) + (D (i+2):ℝ) < (1-c)*b (i+1)*b (i+2) := by
    unfold D at *
    rw [nextD b q (i+1),Nat.cast_mul]
    field_simp at t
    linarith
  apply Int.cast_lt (R := ℝ) |>.mp
  push_cast
  rw [signed b hb,signed b hb,abs_mul,abs_mul,abs_neg,abs_neg,abs_of_pos a,abs_of_pos d]
  unfold D at aux
  linarith [mul_le_mul_of_nonneg_right h (mul_pos a d).le, mul_le_mul_of_nonneg_right k d.le]

theorem simultaneous (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (q : ℕ) (hq : 0 < q) (J : ℕ → ℤ) (c : ℝ) (cl : c < 1)
    (test : ∀ᶠ i in atTop, |defect b q J i| ≤ c) :
    ∃ N, ∀ m ≥ N, ∀ k : ℕ,
      residue b (prefD b q) J m = J (m+2) ∧
      (prefD b q m:ℤ) ∣ (block b m k:ℤ)*J m-J (m+k) := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (eventual b hb lim q hq J c cl test)
  refine ⟨N, fun m hm k => ⟨shift b _ J m (h m hm) (h _ (by omega)), ?_⟩⟩
  exact (transport b _ J m k (nextD b q) (fun i l _ => h i (by omega))).2

#print axioms adjacent
#print axioms shift
#print axioms transport
#print axioms eventual
#print axioms simultaneous
end Windows263
