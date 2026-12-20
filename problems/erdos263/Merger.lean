import DoubleRise
import Nonresidue
import Repayment

/-! Local backwards propagation for an arbitrary constant increment d.
The two extra steps at the ends are essential. -/
namespace Merger263
open Finset Joint263

def Good (p L : ℕ) : Prop :=
  p.Prime ∧ L+1 < p ∧ ∀ k : ℕ, 1 ≤ k → k ≤ L →
    ¬ IsSquare (-((k : ZMod p)*(3*k+4)))

theorem supply (L N : ℕ) : ∃ p > N, Good p L := by
  obtain ⟨p,hp,pr,test⟩ := Nonresidue263.negative (L*(3*L+4)) (N+L+1)
  refine ⟨p,by omega,pr,by omega,?_⟩
  intro k lo hi
  have t := test (k*(3*k+4)) (by positivity) (Nat.mul_le_mul hi (by omega))
  push_cast at t
  exact t

theorem branch {F : Type*} [Field F] (k d y x a : F) (unit : d ≠ 0)
    (num : a * (-(k+1)*d) = y-k*d) (den : a*y = x)
    (bad : ¬ IsSquare (-(k*(3*k+4)))) : -k*d+x ≠ 0 := by
  intro eq
  have discr : (2*y-k*d)^2 = -(k*(3*k+4))*d^2 := by
    linear_combination -4*y*num - 4*(k+1)*d*den - 4*(k+1)*d*eq
  apply bad
  refine ⟨(2*y-k*d)/d,?_⟩
  rw [← sq,div_pow,discr,mul_div_cancel_right₀ _ (pow_ne_zero _ unit)]

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem cleanStep {d i : ℕ} (e : g i = 1 ∧ u (i+1) = u i+d) :
    v i+d = u i*(b i-1) ∧ v (i+1)+d = (b i-1)*(u i+v i) := by
  obtain ⟨_,x,y⟩ := h.move i
  rw [e.1,one_mul,e.2] at x
  rw [e.1,one_mul] at y
  have bp : 0 < b i := Nat.pos_of_mul_pos_right (show 0 < b i*v i by
    rw [y]; exact (h.data (i+1)).2.1)
  have a : v i+d = u i*(b i-1) := by rw [Nat.mul_sub,mul_one,mul_comm,x]; omega
  refine ⟨a,?_⟩
  rw [mul_add,mul_comm (b i-1) (u i),← a,← y,Nat.sub_mul,one_mul]
  have := Nat.mul_le_mul_right (v i) bp
  omega

theorem suffix {p a L j d : ℕ} (good : Good p L) (unit : ¬ p ∣ d)
    (ap : 0 < a) (left : L+1 ≤ j) (endpt : p^a ∣ u j)
    (run : ∀ i, j-(L+1) ≤ i → i ≤ j → g i = 1 ∧ u (i+1) = u i+d) :
    ∀ k : ℕ, 1 ≤ k → k ≤ L → p^a ∣ b (j-k)-1 := by
  obtain ⟨pr,large,test⟩ := good
  let : Fact p.Prime := ⟨pr⟩
  have ep : (u j : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    ((dvd_pow_self p ap.ne').trans endpt)
  have du : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp unit
  have height (k : ℕ) (hk : k ≤ L+1) : u j = u (j-k)+k*d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t := (run (j-(k+1)) (by omega) (by omega)).2
      rw [show j-(k+1)+1 = j-k by omega] at t
      rw [ih (by omega),t,Nat.succ_mul]; omega
  have phase (k : ℕ) (hk : k ≤ L+1) : (u (j-k):ZMod p) = -(k:ZMod p)*d := by
    have e := congrArg (fun x : ℕ => (x:ZMod p)) (height k hk)
    push_cast at e
    rw [ep] at e
    linear_combination -e
  have back (k : ℕ) (hk : k ≤ L) : p^a ∣ v (j-k)+d ∧ (1 ≤ k → p^a ∣ b (j-k)-1) := by
    induction k with
    | zero =>
      -- At the endpoint we only know divisibility of v+d.
      simp only [Nat.sub_zero]
      exact ⟨by rw [(cleanStep h (run j (by omega) le_rfl)).1]; exact dvd_mul_of_dvd_left endpt _,by omega⟩
    | succ k ih =>
      have ih' := (ih (by omega)).1
      let i := j-(k+1)
      have il : j-(L+1) ≤ i := by unfold i; omega
      have eq : i+1 = j-k := by unfold i; omega
      have prev := run (i-1) (by unfold i; omega) (by omega)
      have idx : i-1+1 = i := by unfold i; omega
      obtain ⟨_,num,den⟩ := h.move (i-1)
      rw [prev.1,one_mul,idx] at num den
      have n := congrArg (fun x : ℕ => (x:ZMod p)) num
      have e := congrArg (fun x : ℕ => (x:ZMod p)) den
      push_cast at n e
      have pi : (u i:ZMod p) = -((k+1:ℕ):ZMod p)*d := phase _ (by omega)
      have pp : (u (i-1):ZMod p) = -(((k+1:ℕ):ZMod p)+1)*d := by
        rw [show i-1 = j-(k+1+1) by unfold i; omega,phase _ (by omega)]
        push_cast; rfl
      rw [pi,pp,neg_mul ((k+1:ℕ):ZMod p),← sub_eq_add_neg] at n
      have cop : ¬ p ∣ u i+v i := by
        intro div
        have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
        rw [Nat.cast_add,pi] at z
        exact branch _ _ _ _ _ du n e (test (k+1) (by omega) hk) z
      obtain ⟨l,r⟩ := cleanStep h (run i il (by unfold i; omega))
      rw [← eq,r] at ih'
      have dv := ((pr.coprime_iff_not_dvd.mpr cop).pow_left a).dvd_of_dvd_mul_right ih'
      exact ⟨by rw [l]; exact dvd_mul_of_dvd_right dv _,fun _ => dv⟩
  exact fun k lo hi => (back k hi).2 lo

theorem joint (S : Finset ℕ) {a L j d : ℕ} (good : ∀ p ∈ S, Good p L)
    (unit : ∀ p ∈ S, ¬ p ∣ d) (ap : 0 < a) (left : L+1 ≤ j)
    (endpt : (∏ p ∈ S, p)^a ∣ u j)
    (run : ∀ i, j-(L+1) ≤ i → i ≤ j → g i = 1 ∧ u (i+1) = u i+d) :
    ∀ k : ℕ, 1 ≤ k → k ≤ L → (∏ p ∈ S, p)^a ∣ b (j-k)-1 := by
  intro k lo hi
  refine Repayment263.pack S (fun p hp => (good p hp).1) ?_
  intro p hp
  exact suffix h (good p hp) (unit p hp) ap left
    ((pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun i => i) hp) a).trans endpt) run k lo hi

open Filter Topology Nonresidue263

theorem propagate {i k : ℕ} (prev : g i = 1) (inc : u (i+1) = u i+3)
    (floor : u (i+1) ≤ u (i+2)+3*k) (big : 9*k < u (i+1))
    (cap : u (i+2) ≤ u (i+1)+3) (rateBound : rate b (i+1) < 4/3)
    (safe : Safe k (u (i+1))) : g (i+1) = 1 ∧ u (i+2) = u (i+1)+3 := by
  have clean : g (i+1) = 1 := by
    have pos := (h.move (i+1)).1
    by_contra bad
    have two : (2:ℝ) ≤ g (i+1) := by exact_mod_cast (show 2 ≤ g (i+1) by omega)
    have step : (2:ℝ)*u (i+1) < 3*u (i+2) :=
      by exact_mod_cast (show 2*u (i+1) < 3*u (i+2) by omega)
    nlinarith [h.ru (i+1), mul_le_mul_of_nonneg_right two (Nat.cast_nonneg (α := ℝ) (u (i+2))),
      mul_le_mul_of_nonneg_right rateBound.le (Nat.cast_nonneg (α := ℝ) (u (i+1)))]
  obtain ⟨_,x,y⟩ := h.move i
  have z := (h.move (i+1)).2.1
  rw [prev,one_mul] at x y
  rw [clean,one_mul] at z
  have eq : b i^2*u i + u (i+2) = (b i+b (i+1))*u (i+1) := by
    rw [sq,mul_assoc,x,mul_add,y,add_mul,z]
    ring
  have e : (b i:ℤ)^2*u i + u (i+2) = ((b i:ℤ)+b (i+1))*u (i+1) := by exact_mod_cast eq
  have j := Jump263.jump _ _ _ _ _ e
  rw [show (u (i+1):ℤ)-u i = 3 by omega] at j
  have ne : u (i+1) ≠ u (i+2) := by
    intro he
    have c : Nat.Coprime (u (i+1)) (u (i+2)) := OddCrossing263.adjacent h (i+1)
    rw [← he,Nat.coprime_self] at c
    omega
  have := safe _ _ (by omega) (by omega) (by omega) j
  exact ⟨clean,by omega⟩

theorem runs (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3)
    (L M r N : ℕ) (mc : Nat.Coprime 3 M) (mp : 0 < M) (fm : 4 ∣ M) (fr : 4 ∣ r) :
    ∃ s ≥ N, M ∣ u s+r ∧ ∀ k ≤ L, u (s+k) = u s+3*k ∧
      g (s+k) = 1 ∧ u (s+k+1) = u (s+k)+3 := by
  obtain ⟨P,a,big,cp,fp,fa,test⟩ := patternFrom L M r mc mp fm fr
  obtain ⟨C,hC⟩ := eventually_atTop.1 (cap.and
    ((h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 4/3 by norm_num))).and
      (h.escape.eventually (eventually_gt_atTop (9*L)))))
  obtain ⟨i,hi,div,_,out,_,clean,n,jn,high,after⟩ :=
    DoubleRise263.protectedRun h hb large cap (by omega : 1 < P) cp fp fa (N+C)
  obtain ⟨old,safe⟩ := test _ div
  let s := i+1
  have sc : C ≤ s := by unfold s; omega
  have sn : s ≤ n := by unfold s; omega
  change u s+3*P < u n at high
  refine ⟨s,by unfold s; omega,old,?_⟩
  have chain (k : ℕ) (le : k ≤ L) : s+k+1 ≤ n ∧ u (s+k) = u s+3*k ∧
      g (s+k) = 1 ∧ u (s+k+1) = u (s+k)+3 := by
    induction k with
    | zero => exact ⟨jn,by simp,clean,out⟩
    | succ k ih =>
      obtain ⟨bn,val,gk,uk⟩ := ih (by omega)
      have val' : u (s+k+1) = u s+3*(k+1) := by omega
      have bn' : s+k+2 ≤ n := by
        by_contra! bad
        rw [show n=s+k+1 by omega] at high
        omega
      have low : u s ≤ u (s+k+2) := after _ (by unfold s; omega) bn'
      obtain ⟨up,rate',hu⟩ := hC (s+k+1) (by omega)
      have sf : Safe (k+1) (u (s+k+1)) := by rw [val']; exact safe _ (by omega) le
      exact ⟨bn',val',propagate h (i:=s+k) (k:=k+1) gk uk (by omega) (by omega) up rate' sf⟩
  exact fun k le => (chain k le).2

theorem aligned (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3)
    (S : Finset ℕ) (L a N : ℕ) (good : ∀ p ∈ S, Good p L)
    (gt : ∀ p ∈ S, 3 < p) (ap : 0 < a) :
    ∃ j ≥ N+L+1, (∏ p ∈ S, p)^a ∣ u j ∧
      (∀ i, j-(L+1) ≤ i → i ≤ j → g i = 1 ∧ u (i+1) = u i+3) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L → (∏ p ∈ S, p)^a ∣ b (j-k)-1 := by
  let Q := (∏ p ∈ S, p)^a
  have cop (r : ℕ) (rp : r.Prime) (small : r ≤ 3) : r.Coprime Q := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes rp (good p hp).1).mpr (by have := gt p hp; omega)
  have cq : Nat.Coprime 4 Q := (cop 2 Nat.prime_two (by decide)).pow_left 2
  obtain ⟨r,l,t⟩ := Nat.chineseRemainder cq 0 (3*(L+1))
  have pos : 0 < Q := pow_pos (prod_pos fun p hp => (good p hp).1.pos) _
  obtain ⟨s,ns,d,chain⟩ := runs h hb large cap (L+1) (4*Q) r N
    (Nat.Coprime.mul_right (by decide) (cop 3 Nat.prime_three le_rfl))
    (by positivity) (dvd_mul_right _ _) (Nat.modEq_zero_iff_dvd.mp l)
  let j := s+(L+1)
  have jl : N+L+1 ≤ j := by unfold j; omega
  have endpt : Q ∣ u j := by
    rw [show j = s+(L+1) by rfl,(chain _ le_rfl).1]
    exact ((t.add_left (u s)).dvd_iff (dvd_refl _)).mp ((dvd_mul_left _ _).trans d)
  have run : ∀ i, j-(L+1) ≤ i → i ≤ j → g i = 1 ∧ u (i+1) = u i+3 := by
    intro i lo hi
    unfold j at lo hi
    have e := (chain (i-s) (by omega)).2
    rwa [Nat.add_sub_of_le (by omega : s ≤ i)] at e
  exact ⟨j,jl,endpt,run,joint h S good
    (fun p hp e => (gt p hp).not_ge (Nat.le_of_dvd (by decide) e))
    ap (by omega) endpt run⟩

open ReducedSeries263 OMA.R_Erdos263_erdos_263_parts_i_R2
omit h in
theorem necessary (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ u v g U, Orbit b u v g U ∧
      ((∀ᶠ i in atTop, u (i+1) ≤ u i+3) →
        ∀ L N : ℕ, ∃ p > N, Good p L ∧ ∀ a : ℕ, 0 < a → ∀ T : ℕ,
          ∃ j ≥ T+L+1, p^a ∣ u j ∧ ∀ k : ℕ, 1 ≤ k → k ≤ L → p^a ∣ b (j-k)-1) := by
  obtain ⟨u,v,g,U,orbit⟩ := Joint263.necessary b hb lim rat
  have inv : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa [A, Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have hs : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb inv
  have large : ∀ᶠ i in atTop, 1 < b i := by
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with i small
    by_contra bad
    have eq : b i = 1 := by have := hb i; omega
    simp [eq] at small
  refine ⟨u,v,g,U,orbit,?_⟩
  intro cap L N
  obtain ⟨p,hp,good⟩ := supply L (N+3)
  refine ⟨p,by omega,good,?_⟩
  intro a ap T
  obtain ⟨j,jl,d,_,e⟩ := aligned orbit hb large cap {p} L a T
    (by simpa) (by simp; omega) ap
  exact ⟨j,jl,by simpa using d,by simpa using e⟩

#print axioms joint
#print axioms supply
#print axioms branch
#print axioms cleanStep
#print axioms suffix
#print axioms propagate
#print axioms runs
#print axioms aligned
#print axioms necessary
end Merger263
