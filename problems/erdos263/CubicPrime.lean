import CubicTail
import Support
import CenterDivisor
import DyadicCover

/-! A retained modulus propagates zeros, even through changes of polynomial. -/
namespace CubicPrime263
open Filter Topology ReducedSeries263 Orbit263 OriginSignal263 OriginGrid263 CubicTail263
open Plateau263 (D E)

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

def form (X : ℕ → ℕ) (m : ℕ) (a : ℤ) {S : Type} [CommRing S] (u v : S) : S :=
  6*X m*v^3 + 6*(D X m:S)*u*v^2 + 3*(E X m:S)*u*(u-v)*v + (a:S)*u*(u-v)*(u-2*v)

include o hb lim

theorem persist {p n : ℕ} (dv : p ∣ P b n) (zero : (X n:ZMod p) = 0)
    (i : ℕ) (l : n ≤ i) : (X i:ZMod p) = 0 := by
  induction i,l using Nat.le_induction with
  | base => exact zero
  | succ i l ih =>
    have d : p ∣ P b i := dv.trans
      (Finset.prod_dvd_prod_of_subset _ _ b (Finset.range_mono l))
    have e := OriginFloor263.origin o i
    rw [OriginFloor263.exactOrigin o hb lim] at e
    change (b i:ℤ)*X i-X (i+1) = q*(P b i:ℤ) at e
    have r := congrArg (Int.cast : ℤ → ZMod p) e
    push_cast at r
    simpa [ih,(ZMod.natCast_eq_zero_iff _ _).mpr d] using r

theorem block {m n p len : ℕ} [Fact p.Prime] {a : ℤ}
    (dv : p ∣ P b (m+n)) (long : n+p ≤ len)
    (w : ∀ i, m ≤ i → i < m+len → change X i = a)
    (six : (6:ZMod p) ≠ 0) (root : ∃ t : ZMod p, form X m a t 1 = 0) :
    (a:ZMod p) = 0 := by
  obtain ⟨t,r⟩ := root
  obtain ⟨k,l,h,eq⟩ := DyadicCover263.align n t
  have f := newton (k := k) (fun i mi ik => w i mi (by omega))
  have g := congrArg (Int.cast : ℤ → ZMod p) f
  push_cast at g
  rw [← eq,form] at r
  have z : (X (m+k):ZMod p) = 0 := by
    apply (mul_eq_zero.mp (g.trans (by simpa using r))).resolve_left six
  have d : p ∣ P b (m+k) := dv.trans
    (Finset.prod_dvd_prod_of_subset _ _ b (Finset.range_mono (by omega)))
  have v := persist o hb lim d z
  rw [← w (m+k) (by omega) (by omega)]
  unfold change E D
  push_cast
  simp [z,v _ (Nat.le_succ _),v _ (show m+k ≤ m+k+1+1 by omega),
    v _ (show m+k ≤ m+k+1+1+1 by omega)]

omit lim in
theorem bounded {m : ℕ} {a : ℤ} (pos : 0 < a) (w : ∀ i ≥ m, change X i = a)
    (i : ℕ) (l : m ≤ i) : C b i ≤ a.toNat := by
  have d := (divides o i).2
  rw [w i l] at d
  have g := Int.le_of_dvd pos d
  have r := o.rep i
  rw [(weight hb i).1] at r
  have t : C b i ≤ G i := by exact_mod_cast r
  omega

theorem fresh {m : ℕ} {a : ℤ} (pos : 0 < a) (w : ∀ i ≥ m, change X i = a)
    (K : ℕ) : ∃ n p : ℕ, m ≤ n ∧ K < p ∧ p.Prime ∧ p ∣ P b n := by
  obtain ⟨N,big⟩ := eventually_atTop.1
    ((CenterDivisor263.large hb lim).eventually (eventually_gt_atTop 1))
  let n := m+N+a.toNat+K+2
  have l : m ≤ n := by unfold n; omega
  have h := Support263.fresh b hb big n
  have c := (Density263.charge _ (fun i => Nat.gcd_pos_of_pos_right
    ((Finset.range i).lcm b) (hb i)) n)
  have f := (Density263.count (Density263.shared b) n).lt_two_pow_self.trans_le
    (c.trans (bounded o hb pos w n l))
  by_contra! no
  have sub : (RecordSeries263.lcmB b n).primeFactors ⊆ Finset.range (K+1) := by
    intro p hp
    have t := Nat.prime_of_mem_primeFactors hp
    have d : p ∣ P b n := (Nat.dvd_of_mem_primeFactors hp).trans
      (Finset.lcm_dvd fun j hj => Finset.dvd_prod_of_mem b hj)
    exact Finset.mem_range.mpr (by by_contra! u; exact no n p l (by omega) t d)
  have e := Finset.card_le_card sub
  rw [Finset.card_range] at e
  unfold n at *
  omega

theorem noRoot {m : ℕ} {a : ℤ} (pos : 0 < a) (w : ∀ i ≥ m, change X i = a)
    (u : ℤ) (v : ℕ) (vp : 0 < v) : form X m a u (v:ℤ) ≠ 0 := by
  intro root
  obtain ⟨j,p,l,h,pr,d⟩ := fresh o hb lim pos w (6+v+a.toNat)
  let : Fact p.Prime := ⟨pr⟩
  have small (i : ℕ) (ip : 0 < i) (lt : i < p) : (i:ZMod p) ≠ 0 :=
    fun e => lt.not_ge (Nat.le_of_dvd ip ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have six : (6:ZMod p) ≠ 0 := by simpa using small 6 (by decide) (by omega)
  have vn := small v vp (by omega)
  have r := congrArg (Int.cast : ℤ → ZMod p) root
  unfold form at r
  push_cast at r
  have hit : form X m a ((u:ZMod p)/v) 1 = 0 := by
    unfold form
    field_simp
    linear_combination r
  have dv : p ∣ P b (m+(j-m)) := by rwa [Nat.add_sub_of_le l]
  have z := block o hb lim dv le_rfl (fun i mi _ => w i mi) six ⟨_,hit⟩
  apply small a.toNat (by omega) (by omega)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg pos.le,z]

omit lim in
theorem stabilize {m : ℕ} {a : ℤ} (pos : 0 < a) (w : ∀ i ≥ m, change X i = a) :
    ∃ n, ∀ i ≥ n, C b i = C b n ∧ Nat.Coprime (L b i) (b i) := by
  have bd : ∀ᶠ i in atTop, (C b i:ℤ) ≤ C b (i+1) ∧ (C b i:ℤ) ≤ a := by
    filter_upwards [eventually_ge_atTop m] with i l
    have := bounded o hb pos w i l
    have := (weight hb i).2.2
    omega
  obtain ⟨n,t⟩ := PlateauTail263.freeze (f := fun i => (C b i:ℤ)) bd
  refine ⟨n,fun i l => ?_⟩
  have e : C b i = C b n := by exact_mod_cast t i l
  have s : C b (i+1) = C b i := by rw [e]; exact_mod_cast t (i+1) (by omega)
  refine ⟨e,?_⟩
  unfold C at s
  rw [Finset.prod_range_succ] at s
  change Density263.shared b i = 1
  exact Nat.eq_of_mul_eq_mul_left (weight hb i).2.1 (s.trans (Nat.mul_one _).symm)

omit hb lim in
theorem backward {p : ℕ} (i : ℕ) (hit : (X (i+1):ZMod p) = 0) :
    (b i:ZMod p)^2 * X i = -(X (i+2):ZMod p) := by
  have r := congrArg (Nat.cast : ℕ → ZMod p) (o.edge i)
  push_cast at r
  rw [hit,mul_zero] at r
  exact eq_neg_of_add_eq_zero_left r

theorem backfill {m k : ℕ} {a : ℤ} {p : ℕ} (mk : m ≤ k)
    (w : ∀ i, m ≤ i → i ≤ k → change X i = a)
    (dv : p ∣ P b k) (hit : (X k:ZMod p) = 0) :
    ∀ i ≥ m, (X i:ZMod p) = 0 := by
  have v := persist o hb lim dv hit
  have e (i : ℕ) (mi : m ≤ i) (ik : i ≤ k) :
      (X (i+3):ZMod p) - 3*X (i+2) + 3*X (i+1) - X i = (a:ZMod p) := by
    have r := congrArg (Int.cast : ℤ → ZMod p) (w i mi ik)
    unfold change E D at r
    push_cast at r
    linear_combination r
  have z : (a:ZMod p) = 0 := by
    rw [← e k mk le_rfl,v _ (by omega),v _ (by omega),v _ (by omega),hit]
    ring
  have all (r : ℕ) : ∀ i ≥ m, k ≤ i+r → (X i:ZMod p) = 0 := by
    induction r with
    | zero => exact fun i _ l => v i l
    | succ r ih =>
      intro i mi l
      by_cases ik : k ≤ i
      · exact v i ik
      have h := e i mi (by omega)
      rw [z,ih (i+3) (by omega) (by omega),ih (i+2) (by omega) (by omega),
        ih (i+1) (by omega) (by omega)] at h
      simpa using h
  exact fun i mi => all k i mi (by omega)

omit lim in
theorem units {m : ℕ} {a : ℤ} (pos : 0 < a) (w : ∀ i ≥ m, change X i = a)
    (p : ℕ) (hp : 1 < p) : ∃ n ≥ m, ∀ i ≥ n, (b i:ZMod p) ≠ 0 := by
  obtain ⟨r,t⟩ := stabilize o hb pos w
  by_cases ex : ∃ j, p ∣ b j
  · obtain ⟨j,d⟩ := ex
    refine ⟨m+r+j+1,by omega,fun i l hit => ?_⟩
    have old : p ∣ L b i := d.trans (Finset.dvd_lcm (f := b) (Finset.mem_range.mpr (by omega)))
    have g := Nat.dvd_gcd old ((ZMod.natCast_eq_zero_iff _ _).mp hit)
    rw [(t i (by omega)).2.gcd_eq_one] at g
    exact hp.ne (Nat.eq_one_of_dvd_one g).symm
  exact ⟨m,le_rfl,fun i _ h => ex ⟨i,(ZMod.natCast_eq_zero_iff _ _).mp h⟩⟩

omit lim in
theorem smallPrime {s : ℕ} {a : ℤ} (pos : 0 < a) (fixed : ∀ i ≥ s, change X i = a)
    (p : ℕ) (small : p = 2 ∨ p = 3) : (a:ZMod p) = 0 := by
  obtain ⟨m,lm,unit⟩ := units o hb pos fixed p (by omega)
  have w (i : ℕ) (l : m ≤ i) := fixed i (by omega)
  by_contra nz
  rcases small with rfl|rfl
  · have one (j : ℕ) (l : m ≤ j) : (b j:ZMod 2) = 1 :=
      (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (unit j l)
    have step (j : ℕ) (l : m ≤ j) : (X (j+2):ZMod 2) = X j := by
      have h := congrArg (Nat.cast : ℕ → ZMod 2) (o.edge j)
      push_cast at h
      rw [one j l,one _ (by omega),show (1:ZMod 2)+1 = 0 by decide,zero_mul,one_pow,one_mul] at h
      exact (by decide : ∀ x y : ZMod 2, x+y = 0 → y = x) _ _ h
    apply nz
    rw [← w m le_rfl]
    unfold change E D
    push_cast
    rw [step (m+1) (by omega),step m le_rfl]
    exact (by decide : ∀ x y : ZMod 2, y-x-(x-y)-(x-y-(y-x)) = 0) _ _
  · have step (j : ℕ) (l : m ≤ j) : (X (j+3):ZMod 3) = X j+a := by
      have h := congrArg (Int.cast : ℤ → ZMod 3) (w j l)
      unfold change E D at h
      push_cast at h
      have three : (3:ZMod 3) = 0 := by decide
      linear_combination h + (X (j+2):ZMod 3) * three - (X (j+1):ZMod 3) * three
    have e (i : ℕ) (mi : m ≤ i) : (E X i:ZMod 3) = 0 := by
      have z (j : ℕ) (l : m ≤ j) (hit : (X (j+1):ZMod 3) = 0) : (E X j:ZMod 3) = 0 := by
        have h := backward o j hit
        rw [(by decide : ∀ x : ZMod 3, x ≠ 0 → x^2 = 1) _ (unit j l),one_mul] at h
        unfold E D
        push_cast
        rw [hit,h]
        ring
      have eq (j : ℕ) (l : m ≤ j) : (E X (j+3):ZMod 3) = E X j := by
        unfold E D
        push_cast
        rw [show j+3+1+1 = j+2+3 by omega,show j+3+1 = j+1+3 by omega,
          step (j+2) (by omega),step (j+1) (by omega),step j l]
        ring
      rcases (by decide : ∀ x y : ZMod 3, y ≠ 0 → x = 0 ∨ x+y = 0 ∨ x+y+y = 0)
          (X (i+1)) a nz with h|h|h
      · exact z i mi h
      · rw [← eq i mi]
        apply z _ (by omega)
        rwa [step (i+1) (by omega)]
      · rw [← eq i mi,← eq (i+3) (by omega)]
        apply z _ (by omega)
        rwa [step (i+1+3) (by omega),step (i+1) (by omega)]
    apply nz
    rw [← w m le_rfl,change,Int.cast_sub,e _ (by omega),e _ (by omega),sub_zero]

#print axioms units
#print axioms smallPrime
#print axioms backfill
#print axioms persist
#print axioms block
#print axioms bounded
#print axioms fresh
#print axioms noRoot
#print axioms stabilize
#print axioms backward
end CubicPrime263
