import SparseReuse
import ExitMass

/-! Exact dyadic accounting, delays, and the valuation forced at re-entry. -/
namespace ReturnCost263
open Filter Finset Joint263 RecordSeries263 Density263 Budget263 Overshoot263
  ReducedSeries263 Retained263 Topology LastExit263

variable {b u v g U p : ℕ → ℕ} {i m n K N r k : ℕ}

theorem balance (hb : ∀ j, 0 < b j) (mn : m ≤ n) :
    (∏ j ∈ Ico m n, (shared b j:ℝ)) * (B b n * W b n) =
      (∏ j ∈ Ico m n, B b j) * (B b m * W b m) := by
  have step (j : ℕ) : (shared b j:ℝ) * (B b (j+1)*W b (j+1)) =
      B b j * (B b j*W b j) := by
    have e : shared b j * lcmB b (j+1) = lcmB b j * b j := by
      rw [Finance263.advance]
      exact Nat.gcd_mul_lcm _ _
    have cast : (shared b j:ℝ) * lcmB b (j+1) = (lcmB b j:ℝ)*b j := by exact_mod_cast e
    unfold B W
    rw [ReducedSeries263.square]
    have := hb j
    have := hb (j+1)
    have := ap j
    field_simp
    linarith
  induction n,mn using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    rw [prod_Ico_succ_top le,prod_Ico_succ_top le,mul_assoc,step,mul_left_comm,ih]
    ring

theorem delayed (hb : ∀ j, 0 < b j) (low : last b m) (mn : m < n)
    (lo : 0 < B b n) (paid : ∃ t ∈ Ico m n, r ∣ shared b t) (rp : 0 < r) :
    r * B b n < (∏ j ∈ Ico m n, B b j) * B b m := by
  obtain ⟨t,ht,d⟩ := paid
  have dv := d.trans (dvd_prod_of_mem (shared b) ht)
  have bd : (r:ℝ) ≤ ∏ j ∈ Ico m n, (shared b j:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (prod_pos (fun j _ => Nat.gcd_pos_of_pos_right _ (hb j))) dv
  have pos := ExitMass263.wp b hb m
  apply lt_of_mul_lt_mul_right _ pos.le
  rw [mul_assoc,mul_assoc _ (B b m),← balance hb mn.le]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos bd
    (mul_lt_mul_of_pos_left (low _ mn) lo) (mul_pos lo pos).le ((show (0:ℝ) < r by exact_mod_cast rp).trans_le bd)

variable (o : Orbit b u v g U)
include o

theorem dual (mn : m ≤ n) :
    (∏ j ∈ Ico m n, g j)*u n*U m =
    (∏ j ∈ Ico m n, shared b j)*U n*u m := by
  have eq (j : ℕ) : g j*u (j+1)*U j = shared b j*U (j+1)*u j := by
    exact_mod_cast (show (g j:ℝ)*u (j+1)*U j = (shared b j:ℝ)*U (j+1)*u j by
      rw [o.ru,NearDouble263.scaled o]; ring)
  induction n,mn using Nat.le_induction with
  | base => simp [mul_comm]
  | succ n le ih =>
    rw [prod_Ico_succ_top le,prod_Ico_succ_top le]
    apply Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_mul_pos_right (show 0 < u n*U n from o.flow.hp n))
    linear_combination (norm := ring)
      (g n*u (n+1))*ih + (∏ j ∈ Ico m n, shared b j)*u m*eq n

theorem exactPower (hb : ∀ j, 0 < b j) (pr : r.Prime) (kp : 0 < k)
    (old : r^k ∣ lcmB b i) (top : ¬ r^(k+1) ∣ lcmB b i)
    (before : ¬ r ∣ U i) (after : r ∣ U (i+1))
    {q : ℕ} (cop : ¬ r ∣ q)
    (scale : ∀ j, (U j:ℝ) = q*lcmB b j*tail b j) :
    r^k ∣ b i ∧ ¬ r^(k+1) ∣ b i := by
  have f := (Reentry263.entry o hb pr kp old before after).1
  refine ⟨f.trans (Nat.gcd_dvd_right _ _),?_⟩
  intro hi
  obtain ⟨s,_,rel,e⟩ := relation o i
  have me : U i*v i = q*lcmB b i*u i := by
    exact_mod_cast (show (U i:ℝ)*v i = q*(lcmB b i:ℝ)*u i by
      rw [scale,(o.data i).2.2]; ring)
  have dv : r^(k+1) ∣ shared b i*U (i+1) := by rw [pow_succ]; exact mul_dvd_mul f after
  have dd := (Nat.dvd_add_right dv).mp (e.symm ▸ dvd_mul_of_dvd_left hi (U i))
  have pos : 0 < u i := Nat.pos_of_mul_pos_right (show 0 < u i*U i from o.flow.hp i)
  have eq := Nat.eq_of_mul_eq_mul_right pos (rel.symm.trans me)
  rw [eq] at dd
  exact top (((pr.coprime_iff_not_dvd.mpr cop).pow_left (k+1)).dvd_of_dvd_mul_left dd)

def repeats (b : ℕ → ℕ) (r i : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ r^k ∣ lcmB b i ∧ ¬ r^(k+1) ∣ lcmB b i ∧
    r^k ∣ b i ∧ ¬ r^(k+1) ∣ b i

omit o in
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (C : ℝ)
    (small : ∀ᶠ i in atTop, ∃ j > i, W b j ≤ W b i + C)
    (rare : ∀ K D : ℕ, 0 < K → ∃ p N, Group b p K N ∧
      ∀ l < K, D < p l ∧ ∀ᶠ i in atTop, ¬ repeats b (p l) i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,h⟩ := Joint263.necessary b hb lim rat
  obtain ⟨q,qp,scale⟩ := h.scale
  obtain ⟨K,kp,bd⟩ := Permanent263.transfer h hb lim rat C small
  obtain ⟨p,N,grp,s⟩ := rare K q kp
  obtain ⟨l,lk,t⟩ := Permanent263.repeated h hb kp grp bd
  obtain ⟨a,ha⟩ := eventually_atTop.1 (s l lk).2
  obtain ⟨i,ai,pre,post,_⟩ := t (max a N)
  have pos : 0 < lcmB b i := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have old : p l ∣ lcmB b i := (grp.old l lk).trans (Finset.lcm_dvd fun x hx =>
    dvd_lcm (f := b) (mem_range.mpr ((mem_range.mp hx).trans_le (by omega))))
  let k := (lcmB b i).factorization (p l)
  have one : 0 < k := ((grp.prime l lk).pow_dvd_iff_le_factorization pos.ne').mp (by simpa using old)
  have full : p l^k ∣ lcmB b i := (grp.prime l lk |>.pow_dvd_iff_le_factorization pos.ne').mpr le_rfl
  have top : ¬ p l^(k+1) ∣ lcmB b i := by
    rw [(grp.prime l lk).pow_dvd_iff_le_factorization pos.ne']
    exact Nat.not_succ_le_self _
  have cop : ¬ p l ∣ q := fun d => (s l lk).1.not_ge (Nat.le_of_dvd qp d)
  exact ha i (by omega) ⟨k,one,full,top,exactPower h hb (grp.prime l lk) one full top pre post cop scale⟩

#print axioms balance
#print axioms delayed
#print axioms dual
#print axioms exactPower
#print axioms irrational
end ReturnCost263
