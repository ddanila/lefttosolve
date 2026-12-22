import InputGap
import PairSieve
import HiddenCost

/-! A uniform count for the next input modulo a divisor of the prefix
product, and a finite rejection test for hidden-denominator pairs. -/
namespace AdaptiveSieve263
open Filter Finset Joint263 Topology ReducedSeries263 PairSieve263 ModularCost263

def residues (M T : ℕ) : Finset ℤ :=
  (range T).biUnion fun i => hits M (i+1) (2*T)

theorem count {M : ℕ} (mp : 0 < M) (T : ℕ) :
    (residues M T).card ≤ 2*T^2 := by
  unfold residues
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ range T, 2*T :=
      sum_le_sum fun i _ => hitCount (by exact_mod_cast mp : (0:ℤ) < M) _ _
    _ = 2*T^2 := by simp; ring

theorem member {M B x y T : ℕ} (mp : 0 < M) (yp : 0 < y)
    (lt : y < 2*x) (le : x ≤ T) (rel : B*x ≡ y [MOD M]) :
    (B:ℤ)%M ∈ residues M T := by
  have pos : (0:ℤ) < M := by exact_mod_cast mp
  have r : (x:ℤ)*((B:ℤ)%M) ≡ y [ZMOD (M:ℤ)] := by
    refine ((Int.mod_modEq B M).mul_left (x:ℤ)).trans ?_
    rw [mul_comm,← Nat.cast_mul]
    exact Int.natCast_modEq_iff.mpr rel
  refine mem_biUnion.mpr ⟨x-1,mem_range.mpr (by omega),?_⟩
  rw [show ((x-1:ℕ):ℤ)+1 = x by omega]
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩,?_⟩
  unfold rep
  rw [(r.sub_right 1).eq]
  have := Int.emod_add_ediv_mul ((y:ℤ)-1) M
  have := mul_nonneg (Int.ediv_nonneg (show 0 ≤ (y:ℤ)-1 by omega) pos.le) pos.le
  omega

theorem irrational {b : ℕ → ℕ} (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) (k : ℕ) (kp : 0 < k)
    (often : ∃ᶠ i in atTop, ∃ M T : ℕ, 0 < M ∧ M ∣ ∏ j ∈ range i, b j ∧
       2^i ≤ T^k ∧ (b i:ℤ)%M ∉ residues M T) : Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  apply often
  filter_upwards [InputGap263.witnesses o k] with i h
  obtain ⟨x,y,yp,lt,_,small,ok⟩ := h
  rintro ⟨M,T,mp,dv,cap,no⟩
  have bound : x ≤ T := le_of_not_gt fun l =>
    (Nat.pow_lt_pow_left l kp.ne').not_ge (small.le.trans cap)
  exact no (member mp yp lt bound (ok M dv))

/-- If the middle residue is in the indicated gap, even one
unobserved pair of denominators cannot lower the product below T+1. -/
theorem costly {b u v f z : ℕ → ℕ} {i M T r : ℕ} {pin : ℕ → Prop}
    (dv : M ∣ b i) (rel : b (i+1) ≡ r [MOD M])
    (lo : T*u (i+2) < r*u (i+1)) (hi : T*(r*u (i+1)) < M)
    (p : path b u v pin M i (i+2) f z) : T < f i*f (i+1) := by
  obtain ⟨ap,cp,e⟩ := HiddenCost263.fromPath dv p
  have eq := ((rel.mul_right (u (i+1))).mul_left (f i)).symm.trans e
  by_contra! small
  have le := (Nat.le_mul_of_pos_right _ cp).trans small
  have x := (Nat.mul_le_mul_right (r*u (i+1)) le).trans_lt hi
  have y : f i*(f (i+1)*u (i+2)) < f i*(r*u (i+1)) := by
    rw [← mul_assoc]
    exact ((Nat.mul_le_mul_right _ small).trans_lt lo).trans_le (Nat.le_mul_of_pos_left _ ap)
  exact y.ne (eq.eq_of_lt_of_lt x (y.trans x)).symm

#print axioms count
#print axioms member
#print axioms irrational
#print axioms costly
end AdaptiveSieve263
