import TraceRigidity

/-! No simultaneous small signed residues of consecutive offsets.
The common modulus may be even. -/
namespace DyadicGap263
open Finset Filter Joint263 Topology ReducedSeries263 Aggregate263 PolynomialGap263

def quad (c l a j : ℕ) := if j = 0 then c else if j = 1 then l else a
def scale (i : ℕ) : ℕ := 2^2^i

lemma eval (c l a b : ℕ) : evalAt 2 (quad c l a) b = c + l*b + a*b^2 := by
  simp [evalAt,sum_range_succ,quad]

lemma mass (c l a : ℕ) : weight 2 (quad c l a) = c+l+a := by
  simp [weight,sum_range_succ,quad]

lemma offsets {i B C a c s t M : ℕ}
    (l : B+a ≡ scale i+c [MOD M]) (r : C+s ≡ scale (i+1)+t [MOD M]) :
    C + evalAt 2 (quad (s+2*c*a) (2*c) 0) B ≡
      evalAt 2 (quad (a^2+c^2+t) (2*a) 1) B [MOD M] := by
  have sq : scale (i+1) = scale i ^ 2 := by
    unfold scale; rw [pow_succ (2:ℕ),pow_mul]
  rw [sq] at r
  rw [eval,eval]
  calc
    _ = C+s+2*c*(B+a) := by ring
    _ ≡ (scale i^2+t)+2*c*(scale i+c) [MOD M] := r.add (l.mul_left _)
    _ = (scale i+c)^2+(c^2+t) := by ring
    _ ≡ (B+a)^2+(c^2+t) [MOD M] := (l.symm.pow 2).add_right _
    _ = _ := by ring

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem repel (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ n ≥ m, n-m ≤ K*2^m → ∀ i ∈ Ico m n,
      ∀ a c s t : ℕ, b i+a ≡ scale i+c [MOD common v m n] →
        b (i+1)+s ≡ scale (i+1)+t [MOD common v m n] →
        common v m n < ((1+a+c)^2+1+s+t)^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.escape.eventually (eventually_gt_atTop 1))
  filter_upwards [eventually_ge_atTop N,TraceRigidity263.scaleBound h lim K 6]
    with m late bd n mn len i hi a c s t l r
  obtain ⟨mi,inn⟩ := mem_Ico.mp hi
  have z := localGap h 2 _ _ (hN (i+1) (by omega))
    (commonDvd (v := v) mi inn.le) (commonDvd (v := v) (by omega : m ≤ i+1) inn)
    (offsets l r)
  rw [mass,mass] at z
  have w : 1 + (s+2*c*a+2*c+0) + (a^2+c^2+t+2*a+1) = (1+a+c)^2+1+s+t := by ring
  rw [w] at z
  have y := Nat.pow_le_pow_left z 2
  rw [mul_pow,← pow_mul,sq (common v m n)] at y
  have sm := bd n mn len i (mem_Icc.mpr ⟨mi,inn.le⟩)
  by_contra! no
  have hp := Nat.pos_of_dvd_of_pos (commonDvd (v := v) le_rfl mn) (h.data m).2.1
  exact (lt_of_le_of_lt (Nat.mul_le_mul_right _ no)
    (Nat.mul_lt_mul_of_pos_left sm hp)).not_ge y

omit h in
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (k : ℕ)
    (often : ∀ N : ℕ, ∃ i ≥ N, ∃ M : ℕ, M ∣ ∏ j ∈ range i, b j ∧
      ∃ a c s t : ℕ, b i+a ≡ scale i+c [MOD M] ∧ b (i+1)+s ≡ scale (i+1)+t [MOD M] ∧
        ((1+a+c)^2+1+s+t)^k*2^i ≤ M^k) :
    Irrational (∑' i, (1:ℝ) / b i) := by
  apply PolynomialGap263.irrational b hb lim 2 k
  intro N
  obtain ⟨i,hi,M,dv,a,c,s,t,l,r,le⟩ := often N
  refine ⟨i,hi,M,dv,_,_,offsets l r,?_⟩
  rw [mass,mass,show 1 + (s+2*c*a+2*c+0) + (a^2+c^2+t+2*a+1) =
    (1+a+c)^2+1+s+t by ring]
  exact le

#print axioms offsets
#print axioms repel
#print axioms irrational
end DyadicGap263
