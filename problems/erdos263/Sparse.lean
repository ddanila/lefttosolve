import Triples

/-! A sparse obstruction from rational approximations to successive input ratios. -/
namespace Sparse263
open Filter Topology Triples263 ReducedSeries263

def error (b c h k : ℕ) : ℤ := ((b:ℤ)+c)*k-(b:ℤ)^2*h

def close (b c h k : ℕ) (H : ℝ) : Prop :=
  H*(|(error b c h k:ℝ)|+2*k) ≤ (b:ℝ)^2

/-- On every close visit the candidate fraction has to equal the
ratio of successive observations, even if it is unreduced. -/
theorem matchRatio {b c u p t h k : ℕ} {H : ℝ}
    (pairing : pair b c u p t) (cap : (p:ℝ) < H) (hk : 0 < k)
    (test : close b c h k H) : u*k = p*h := by
  obtain ⟨_,hp,hb,_,ht,eq⟩ := pairing
  let z : ℤ := (u:ℤ)*k-(p:ℤ)*h
  have ident : (b:ℝ)^2*(z:ℝ) = p*(error b c h k:ℝ)-t*(k:ℝ) := by
    have e : ((b:ℝ)+c)*p = (b:ℝ)^2*u+t := by exact_mod_cast eq
    unfold z error
    push_cast
    linear_combination -(k:ℝ)*e
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  have pb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have size : (b:ℝ)^2*|(z:ℝ)| < (b:ℝ)^2 := by
    calc
      _ = |(b:ℝ)^2*(z:ℝ)| := by rw [abs_mul,abs_of_nonneg (sq_nonneg (b:ℝ))]
      _ ≤ |(p:ℝ)*(error b c h k:ℝ)| + |(t:ℝ)*k| := by rw [ident]; exact abs_sub _ _
      _ ≤ (p:ℝ)*(|(error b c h k:ℝ)|+2*k) := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg p),abs_of_nonneg
          (show (0:ℝ) ≤ t*(k:ℝ) by positivity)]
        linarith [mul_lt_mul_of_pos_right (show (t:ℝ) < 2*p by exact_mod_cast ht) pk]
      _ < H*(|(error b c h k:ℝ)|+2*k) := mul_lt_mul_of_pos_right cap (by positivity)
      _ ≤ _ := test
  have s : |(z:ℝ)| < 1 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (b:ℝ))
    simpa using size
  have a : |z| < 1 := by exact_mod_cast s
  rw [abs_lt] at a
  exact_mod_cast (sub_eq_zero.mp (show z = 0 by omega) :
    (u:ℤ)*k = (p:ℤ)*h)

theorem subexp (X : ℕ → ℕ) (xp : ∀ i, 0 < X i)
    (ratio : Tendsto (fun n => (X (n+1):ℝ)/X n) atTop (𝓝 1))
    (L : ℝ) (hl : 1 < L) :
    ∀ᶠ n in atTop, (X (n+1):ℝ) < L^n := by
  have lp : 0 < L := by linarith
  have r : (1+L)/2/L < 1 := (div_lt_iff₀ lp).mpr (by linarith)
  have z : Tendsto (fun n => (X (n+1):ℝ)/L^n) atTop (𝓝 0) := by
    apply Summable.tendsto_atTop_zero
    apply summable_of_ratio_norm_eventually_le r
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (ratio.eventually (gt_mem_nhds (show (1:ℝ) < (1+L)/2 by linarith)))] with i hi
    have x : (0:ℝ) < X (i+1) := by exact_mod_cast xp _
    have h := (div_lt_iff₀ x).mp hi
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),pow_succ]
    field_simp
    linarith
  filter_upwards [z.eventually (gt_mem_nhds zero_lt_one)] with i hi
  simpa using (div_lt_iff₀ (pow_pos lp i)).mp hi

theorem necessary (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n))
    (L ε : ℝ) (hl : 1 < L) (hp : 0 < ε) :
    ∀ᶠ n in atTop, ∀ h k : ℕ, 0 < k → close (b n) (b (n+1)) h k (L^n) →
      let e := error (b n) (b (n+1)) h k
      e ≠ (k:ℤ) ∧ |(e:ℝ)/k-1| < ε := by
  obtain ⟨X,xp,diff,ratio,ev,_⟩ := observations b hb lim rat
  filter_upwards [ev,subexp X xp ratio L hl,(tendsto_add_atTop_nat 1).eventually diff,
    (tendsto_add_atTop_nat 1).eventually (Metric.tendsto_nhds.mp ratio ε hp)] with n a z d r
  intro h k hk test
  have eq := matchRatio a z hk test
  have he : ((b n:ℝ)+b (n+1))*X (n+1) = (b n:ℝ)^2*X n+X (n+2) := by
    exact_mod_cast a.2.2.2.2.2
  have e : (X n:ℝ)*k = (X (n+1):ℝ)*h := by exact_mod_cast eq
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  have px : (0:ℝ) < X (n+1) := by exact_mod_cast xp _
  have iden : (error (b n) (b (n+1)) h k:ℝ)/k = (X (n+2):ℝ)/X (n+1) := by
    rw [div_eq_div_iff pk.ne' px.ne']
    unfold error
    push_cast
    linear_combination (k:ℝ)*he + (b n:ℝ)^2*e
  constructor
  · intro l
    rw [l, Int.cast_natCast, div_self pk.ne'] at iden
    apply d
    exact_mod_cast (div_eq_iff px.ne').mp iden.symm |>.trans (one_mul _)
  · rw [iden]
    simpa [Real.dist_eq] using r

/-- Only infinitely many isolated witnesses are needed. -/
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (L ε : ℝ) (hl : 1 < L) (hp : 0 < ε)
    (hits : ∀ N, ∃ n ≥ N, ∃ h k : ℕ, 0 < k ∧ close (b n) (b (n+1)) h k (L^n) ∧
      (error (b n) (b (n+1)) h k = (k:ℤ) ∨
        ε ≤ |(error (b n) (b (n+1)) h k:ℝ)/k-1|)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨N,hN⟩ := eventually_atTop.1 (necessary b hb lim rat L ε hl hp)
  obtain ⟨n,hn,h,k,hk,c,bad⟩ := hits N
  obtain ⟨ne,lt⟩ := hN n hn h k hk c
  exact bad.elim ne lt.not_ge

#print axioms matchRatio
#print axioms subexp
#print axioms necessary
#print axioms irrational
end Sparse263
