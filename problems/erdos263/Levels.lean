import NearDouble

/-! Disjoint intervals between the last visits below s and 2s.
The entire gap after the clean rise is included in the product. -/
namespace Levels263
open Filter Topology Finset Budget263 Density263 Joint263 Finance263 NearDouble263

def edge (U : ℕ → ℕ) (s m : ℕ) : Prop := U m ≤ s ∧ ∀ j > m, s < U j

theorem unique {U : ℕ → ℕ} {s m n : ℕ} (a : edge U s m) (b : edge U s n) : m = n := by
  rcases lt_trichotomy m n with l | e | l
  · exact (b.1.not_gt (a.2 n l)).elim
  · exact e
  · exact (a.1.not_gt (b.2 m l)).elim

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem balance {m n : ℕ} (le : m ≤ n) :
    (∏ i ∈ Ico m n, rate b i)*U m = (∏ i ∈ Ico m n, (shared b i:ℝ))*U n := by
  induction n, le using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    rw [prod_Ico_succ_top le,prod_Ico_succ_top le,mul_right_comm,ih,
      mul_assoc,mul_assoc,scaled h,mul_comm (U n:ℝ)]

theorem select (hb : ∀ i, 0 < b i) {N s : ℕ}
    (cap : ∀ i ≥ N, rate b i < 11/10) (st : U N ≤ s) :
    ∃ m ≥ N, edge U s m ∧ 10*s < 11*U m ∧ Low U m := by
  classical
  have ex : ∃ k, ∀ j ≥ k, s < U j :=
    eventually_atTop.1 (h.escU.eventually (eventually_gt_atTop s))
  have start := Nat.find_spec ex
  have z : N < Nat.find ex := lt_of_not_ge (fun ge => (start N ge).not_ge st)
  have fail := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
  push Not at fail
  obtain ⟨m,lo,up⟩ := fail
  have ie : m < Nat.find ex := lt_of_not_ge fun ge => (start m ge).not_ge up
  have past (j : ℕ) (l : m < j) : s < U j := start j (by omega)
  refine ⟨m,by omega,⟨up,past⟩,?_,?_⟩
  · have f : (1:ℝ) ≤ shared b m := by
      exact_mod_cast (show 1 ≤ shared b m from Nat.gcd_pos_of_pos_right _ (hb m))
    have l := le_mul_of_one_le_left (show 0 ≤ (U (m+1):ℝ) by positivity) f
    rw [scaled h] at l
    have d : (s:ℝ) < U (m+1) := by exact_mod_cast past _ (by omega : m < m+1)
    have t := mul_le_mul_of_nonneg_right (cap m (by omega)).le (Nat.cast_nonneg (α := ℝ) (U m))
    exact_mod_cast (show (10:ℝ)*s < 11*U m by linarith)
  · intro j hj
    rcases hj.eq_or_lt with rfl | l
    · exact le_rfl
    exact up.trans (past j l).le

theorem blocks (hb : ∀ i, 0 < b i) :
    ∀ᶠ s in atTop, ∃ m n l : ℕ, m < n ∧ n < l ∧ edge U s m ∧ edge U (2*s) l ∧
      3*U m < 2*U n ∧ 11*U n < 10*U l ∧
      (∀ j ∈ Ico m n, g j = 1 ∧ shared b j = 1) ∧
      11*(∏ i ∈ Ico n l, (shared b i:ℝ)) < 10*(∏ i ∈ Ico n l, rate b i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.limit.eventually
    (gt_mem_nhds (show (1:ℝ) < 11/10 by norm_num))).and
    (crossing h hb (t := 3/2) (R := 11/10) (by norm_num) (by norm_num) (by norm_num)))
  filter_upwards [eventually_ge_atTop (U N)] with s hs
  obtain ⟨m,hm,a,_,low⟩ := select h hb (fun i hi => (hN i hi).1) hs
  obtain ⟨l,_,d,sz,_⟩ := select h hb (s := 2*s) (N := N)
    (fun i hi => (hN i hi).1) (by omega)
  obtain ⟨n,mn,r,t,c,same⟩ := (hN m hm).2 low
  have up : 0 < U n := Nat.pos_of_mul_pos_left (show 0 < u n*U n from h.flow.hp _)
  have mp : 0 < mult u U m := by
    have v := h.flow.hp m
    rw [height,multiple h m] at v
    exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left v)
  have gain : 3*U m < 2*U n := by
    rw [multiple h m,multiple h n,same n (mem_Icc.mpr ⟨mn.le,le_rfl⟩),
      mul_left_comm 3,mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (by exact_mod_cast
      (show (3:ℝ)*u m < 2*u n by linarith)) mp
  have top : 20*U n ≤ 33*U m := by
    rw [multiple h m,multiple h n,same n (mem_Icc.mpr ⟨mn.le,le_rfl⟩),
      mul_left_comm 20,mul_left_comm 33]
    exact Nat.mul_le_mul_left _ (by exact_mod_cast
      (show (20:ℝ)*u n ≤ 33*u m by linarith))
  have sm := a.1
  have gap : 11*U n < 10*U l := by omega
  have nl : n < l := by
    rcases lt_trichotomy n l with e | e | e
    · exact e
    · subst l; omega
    · have := d.2 n e; omega
  refine ⟨m,n,l,mn,nl,a,d,gain,gap,c,?_⟩
  have fp (i : ℕ) : (0:ℝ) < shared b i := by
    exact_mod_cast (show 0 < shared b i from Nat.gcd_pos_of_pos_right _ (hb i))
  have gp : (11:ℝ)*U n < 10*U l := by exact_mod_cast gap
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) (U n))
  rw [mul_assoc,mul_assoc,balance h nl.le]
  have z := mul_lt_mul_of_pos_left gp (prod_pos (s := Ico n l) (fun i _ => fp i))
  linarith

#print axioms unique
#print axioms balance
#print axioms select
#print axioms blocks
end Levels263
