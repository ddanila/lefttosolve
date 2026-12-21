import WordHeight
import Levels
import Reentry
import Repayment

/-! Count transitions per prime, including simultaneous transitions. -/
namespace Frequency263
open Filter Finset Joint263 RecordSeries263 Density263 Budget263 Retained263

def inside (U : ℕ → ℕ) (r i : ℕ) : ℕ := if r ∣ U i then 1 else 0
def enter (U : ℕ → ℕ) (r i : ℕ) : ℕ := if ¬ r ∣ U i ∧ r ∣ U (i+1) then 1 else 0
def leave (U : ℕ → ℕ) (r i : ℕ) : ℕ := if r ∣ U i ∧ ¬ r ∣ U (i+1) then 1 else 0
def arrivals (U p : ℕ → ℕ) (K i : ℕ) := ∑ l ∈ range K, enter U (p l) i
def total (U p : ℕ → ℕ) (K m n : ℕ) := ∑ i ∈ Ico m n, arrivals U p K i
noncomputable def excess (U : ℕ → ℕ) (K m n : ℕ) := ∑ i ∈ Ico m n, kept U K i
def C (p : ℕ → ℕ) (K : ℕ) := width p K + K

variable {b u v g U p : ℕ → ℕ} {K N m n i : ℕ}

theorem telescope (U : ℕ → ℕ) (r : ℕ) (mn : m ≤ n) :
    (∑ i ∈ Ico m n, leave U r i) + inside U r n =
    (∑ i ∈ Ico m n, enter U r i) + inside U r m := by
  induction n,mn using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    rw [sum_Ico_succ_top le,sum_Ico_succ_top le]
    have e : leave U r n + inside U r (n+1) = enter U r n + inside U r n := by
      unfold leave enter inside
      split_ifs <;> simp_all
    omega

theorem charges (b U p : ℕ → ℕ) (K : ℕ) (mn : m ≤ n) :
    ∑ i ∈ Ico m n, hit b U p K i ≤ total U p K m n + K := by
  have bound (i : ℕ) : hit b U p K i ≤ ∑ j ∈ range K, leave U (p j) i := by
    unfold hit
    split
    · rename_i h
      obtain ⟨j,hj,_,l,r⟩ := h
      exact le_trans (by simp [leave,l,r] : 1 ≤ leave U (p j) i)
        (single_le_sum (f := fun s => leave U (p s) i) (fun _ _ => Nat.zero_le _) hj)
    exact Nat.zero_le _
  apply le_trans (sum_le_sum (s := Ico m n) (fun i _ => bound i))
  unfold total arrivals
  rw [sum_comm,sum_comm (s := Ico m n)]
  have a : ∑ j ∈ range K, ∑ i ∈ Ico m n, leave U (p j) i ≤
      ∑ j ∈ range K, ((∑ i ∈ Ico m n, enter U (p j) i) + 1) := by
    apply sum_le_sum
    intro j _
    have t := telescope U (p j) mn
    have e : inside U (p j) m ≤ 1 := by unfold inside; split <;> omega
    omega
  simpa [sum_add_distrib] using a

variable (o : Orbit b u v g U)
include o

/-- Direct restart at the next attained minimum avoids multiplying the
cost of one exit by two copies of the CRT period. -/
theorem tight (kp : 0 < K) (h : Group b p K N) (nm : N ≤ m) (mn : m ≤ n)
    (last : Low U n) :
    U n ≤ U m + width p K + C p K *
      ∑ i ∈ Ico m n, (kept U K i + hit b U p K i) := by
  let w (i : ℕ) := kept U K i + hit b U p K i
  suffices ∀ d : ℕ, ∀ x ≥ N, x ≤ n → n ≤ x+d →
      U n ≤ U x + width p K + C p K * ∑ i ∈ Ico x n, w i from
    this n m nm mn (by omega)
  intro d
  induction d with
  | zero =>
    intro x _ le r
    rw [show x = n by omega]
    omega
  | succ d ih =>
    intro x nx xn dist
    by_cases sm : U n ≤ U x+width p K
    · exact sm.trans (Nat.le_add_right _ _)
    obtain ⟨i,j,xi,ij,jn,li,lj,bd,lt,c⟩ := cross o kp h nx xn last (lt_of_not_ge sm)
    change U i ≤ U x + width p K at bd
    have pay : U j ≤ U x + C p K * ∑ t ∈ Ico x j, w t := by
      have one (t : ℕ) (xt : x ≤ t) (tj : t < j) : w t ≤ ∑ l ∈ Ico x j, w l :=
        single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨xt,tj⟩)
      unfold C
      rw [add_mul]
      rcases c with big | ⟨cap,l,lk,t,ht,dv⟩
      · have val := one i xi ij
        conv_lhs at val => unfold w kept
        rw [li,lj,if_pos big] at val
        have aux : 1 ≤ ∑ t ∈ Ico x j, w t := by omega
        have := Nat.mul_le_mul_left (width p K) aux
        have := Nat.le_mul_of_pos_left (∑ t ∈ Ico x j, w t) kp
        omega
      obtain ⟨it,tj⟩ := mem_Ico.mp ht
      have val := one t (xi.trans it) tj
      conv_lhs at val => unfold w hit
      rw [if_pos (show ∃ r ∈ range K, p r ∣ shared b t ∧ p r ∣ U t ∧ ¬ p r ∣ U (t+1) from
        ⟨_,mem_range.mpr lk,dv⟩)] at val
      have aux : 1 ≤ ∑ t ∈ Ico x j, w t := by omega
      have := Nat.mul_le_mul_left (width p K) aux
      have := Nat.mul_le_mul_left K aux
      omega
    rw [← sum_Ico_consecutive (f := w) (show x ≤ j by omega) jn,mul_add]
    have := ih j (by omega) jn (by omega)
    omega

theorem frequency (kp : 0 < K) (h : Group b p K N) (nm : N ≤ m) (mn : m ≤ n)
    (last : Low U n) :
    U n ≤ U m + width p K + C p K * (excess U K m n + total U p K m n + K) := by
  have e := tight o kp h nm mn last
  rw [sum_add_distrib] at e
  apply e.trans
  rw [add_assoc (excess U K m n)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (charges b U p K mn) _)) _

theorem doubling (hb : ∀ i, 0 < b i) (kp : 0 < K) (h : Group b p K N) :
    ∀ᶠ s in atTop, ∃ m n, N ≤ m ∧ m < n ∧ Levels263.edge U s m ∧
      Levels263.edge U (2*s) n ∧ Low U m ∧ 10*s < 11*U m ∧
      s ≤ 4*C p K*(excess U K m n + total U p K m n) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1
    ((eventually_ge_atTop N).and (o.limit.eventually (gt_mem_nhds (show (1:ℝ)<11/10 by norm_num))))
  filter_upwards [eventually_ge_atTop (U a),eventually_ge_atTop
    (4*(width p K+C p K*K))] with s sa big
  obtain ⟨m,am,x,xl,l⟩ := Levels263.select o hb (fun i hi => (ha i hi).2) sa
  obtain ⟨n,_,y,yl,t⟩ := Levels263.select o hb (s := 2*s) (N := a)
    (fun i hi => (ha i hi).2) (by omega)
  have f := x.1
  have mn : m < n := by
    by_contra! no
    apply (show U m < U n by omega).not_ge
    exact t _ no
  have bnd := frequency o kp h (ha m am).1 mn.le t
  rw [mul_add (C p K)] at bnd
  refine ⟨m,n,(ha m am).1,mn,x,y,l,xl,?_⟩
  rw [mul_assoc]
  omega

#print axioms telescope
#print axioms charges
#print axioms tight
#print axioms frequency
#print axioms doubling
end Frequency263
