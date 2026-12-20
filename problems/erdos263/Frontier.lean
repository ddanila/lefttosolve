import Modulus
import Sparse

/-! A sufficient finite exclusion target. The observation sequence and
input may change between windows. -/
namespace Frontier263
open Filter Topology Expansion263 Modulus263 Triples263 ReducedSeries263

def window (b X : ℕ → ℕ) (n k : ℕ) : Prop :=
  follows b X n k ∧ X n ≤ 2^n ∧ X (n+1) ≤ 2^n ∧
  ∀ i, n ≤ i → i ≤ n+k → X (i+1) ≠ X i ∧
    7*X i ≤ 8*X (i+1) ∧ 8*X (i+1) ≤ 9*X i

theorem necessary (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ X : ℕ → ℕ, ∀ᶠ n in atTop, ∀ k, window b X n k ∧
      survives X n k (b n % modulus X n k : ℕ) := by
  obtain ⟨X,xp,ne,ratio,ev,_⟩ := observations b hb lim rat
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have support : ∀ᶠ i in atTop, band b i ∧
      pair (b i) (b (i+1)) (X i) (X (i+1)) (X (i+2)) ∧ X (i+1) ≠ X i ∧
      7*X i ≤ 8*X (i+1) ∧ 8*X (i+1) ≤ 9*X i := by
    have l : (7:ℝ)/8 < 1 := by norm_num
    have r : (1:ℝ) < 9/8 := by norm_num
    filter_upwards [ev,ne,inv.eventually (lt_mem_nhds l),inv.eventually (gt_mem_nhds r),
      ratio.eventually (lt_mem_nhds l),ratio.eventually (gt_mem_nhds r)] with i a d f g j h
    have p : 0 < (X i:ℝ) := by exact_mod_cast xp _
    refine ⟨⟨?_,?_⟩,a,d,?_,?_⟩
    · linarith [(lt_div_iff₀ (ap i)).mp f]
    · linarith [(div_lt_iff₀ (ap i)).mp g]
    · exact_mod_cast (show 7*(X i:ℝ) ≤ 8*X (i+1) by linarith [(lt_div_iff₀ p).mp j])
    · exact_mod_cast (show 8*(X (i+1):ℝ) ≤ 9*X i by linarith [(div_lt_iff₀ p).mp h])
  obtain ⟨N,hN⟩ := eventually_atTop.1 support
  have pow : ∀ᶠ i : ℕ in atTop, (3/2:ℝ)^i ≤ (7/8)*2^i := by
    have z := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ (3/2)/2) (by norm_num)
    filter_upwards [z.eventually (gt_mem_nhds (show (0:ℝ) < 7/8 by norm_num))] with i hi
    rw [div_pow] at hi
    exact (div_le_iff₀ (by positivity)).mp hi.le
  refine ⟨X,?_⟩
  filter_upwards [eventually_ge_atTop N, Sparse263.subexp X xp ratio 2 (by norm_num),
    Sparse263.subexp X xp ratio (3/2) (by norm_num),pow] with n hn cp cp2 pw
  intro k
  have f : follows b X n k :=
    ⟨fun i l _ => (hN i (hn.trans l)).1,fun i l _ => (hN i (hn.trans l)).2.1⟩
  have h : X (n+1) ≤ 2^n := by exact_mod_cast cp.le
  have sm := (hN n hn).2.2.2.1
  refine ⟨⟨f,?_,h,fun i l _ => (hN i (hn.trans l)).2.2⟩,?_⟩
  · have m : 7*(X n:ℝ) ≤ 8*X (n+1) := by exact_mod_cast sm
    exact_mod_cast (show (X n:ℝ) ≤ 2^n by linarith)
  · apply move X k n _ _ _ (exactPath b X n k f)
    let M := modulus X n k
    refine ⟨-((b n / M:ℕ):ℤ),?_⟩
    have e : ((b n % M:ℕ):ℤ)+(M:ℤ)*((b n / M:ℕ):ℤ) = b n := by
      exact_mod_cast Nat.mod_add_div (b n) M
    change ((b n % M:ℕ):ℤ)-b n = (M:ℤ)*_
    linarith

theorem exclusion (empty : ∀ N, ∃ n ≥ N, ∃ k, ∀ b X, ¬ window b X n k)
    (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨X,h⟩ := necessary b hb lim rat
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨n,hn,k,no⟩ := empty N
  exact no b X (hN n hn k).1

#print axioms necessary
#print axioms exclusion
end Frontier263
