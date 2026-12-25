import SignDensity
import FiniteStrides

/-! Simultaneous lower bounds on the cost of sign correction and on both masses. -/
namespace FiniteOscillation263
open Filter Topology ReducedSeries263 Orbit263 OriginSignal263 AdaptiveWeighted263
open StrideSwitch263 FiniteScales263 StrideMass263 SignMask263

def Rich (g : ℕ → ℤ) (n : ℕ) : Prop :=
  let h := diff g 1 (2*n)
  h (7*n) ≠ 0 ∧
  8^n*|h (7*n)| ≤ min (plus h n 0) (minus h n 0) + 4^n*2^(n/2) ∧
  ∀ cs : List ℕ, cs.Nodup → 2*(7*n) ∉ cs → (∀ c ∈ cs, c ≤ 32*n) →
    ((∀ j ≤ 14*n, 0 ≤ mask cs j*h j) ∨ (∀ j ≤ 14*n, mask cs j*h j ≤ 0)) →
    n < 32*cs.length

theorem rich (g : ℕ → ℤ) (n : ℕ) (hn : 64 ≤ n)
    (bound : ∀ j ≤ 16*n, |g j| < 2^(n/2))
    (hit : diff g 1 (2*n) (7*n) ≠ 0) : Rich g n := by
  refine ⟨hit,?_,?_⟩
  · simpa only [zero_add] using (mass g n 0 (M := 2^(n/2))
      (fun j _ l => (bound j (by omega)).le)).2
  intro cs dup nz cuts signs
  rcases signs with p|p
  · exact SignDensity263.density cs g n hn dup nz cuts bound p hit
  apply SignDensity263.density cs (-g) n hn dup nz cuts
  · simpa using bound
  · intro j l
    rw [MovingRigidity263.flip,mul_neg]
    exact neg_nonneg.mpr (p j l)
  · simpa [MovingRigidity263.flip] using hit

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o hb lim

theorem window (W : ℕ) : ∀ᶠ n in atTop, ∀ s, 0 < s → s ≤ W → ∀ j,
    8*(W*n) ≤ j → j ≤ 12*(W*n)+10*W → diff (fun t => (X t:ℤ)) s (2*n) j ≠ 0 →
    ∃ i, i+s*(7*n)=j ∧ n ≤ i ∧ i+s*(14*n) ≤ 22*(W*n)+10*W ∧
      Rich (fun t => (X (i+s*t):ℤ)) n := by
  let g := fun t => (X t:ℤ)
  have sm : ∀ᶠ y : ℝ in 𝓝[>] 1, y^(96*W) < 2 :=
    ((continuousAt_id.pow (96*W)).continuousWithinAt).eventually (gt_mem_nhds (by simp))
  have hi : ∀ᶠ y : ℝ in 𝓝[>] 1, 1 < y := self_mem_nhdsWithin
  obtain ⟨L,hL,pL⟩ := (hi.and sm).exists
  change 1 < L at hL
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (Sparse263.subexp X (OriginPath263.pos o hb) (OriginPath263.ratioLimit o hb lim) L hL)
  filter_upwards [eventually_ge_atTop (m+64)] with n hn
  intro s st hs j lo up hit
  let i := j-s*(7*n)
  have sw := Nat.mul_le_mul_right n hs
  have nw : n ≤ W*n := by simpa using Nat.mul_le_mul_right n (st.trans_le hs)
  have wn : W ≤ W*n := by simpa using Nat.mul_le_mul_left W (show 1 ≤ n by omega)
  have eq : s*(7*n) = 7*(s*n) := by ring
  have il : n ≤ i := by unfold i; omega
  have mid : i+s*(7*n)=j := by unfold i; omega
  have small : ∀ t ≤ 16*n, |g (i+s*t)| < 2^(n/2) := by
    intro t l
    have low : n ≤ i+s*t := by omega
    have high : i+s*t ≤ (32*W)*n := by
      have v := Nat.mul_le_mul_left s l
      rw [show s*(16*n)=16*(s*n) by ring] at v
      rw [Nat.mul_assoc]
      omega
    have v := hm (i+s*t-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at v
    have high' : i+s*t ≤ (96*W)*(n/2) := by
      have z := Nat.mul_le_mul_left (32*W) (show n ≤ 3*(n/2) by omega)
      exact high.trans (z.trans_eq (by ring))
    have e := v.trans_le (pow_le_pow_right₀ hL.le (show i+s*t-1 ≤ (96*W)*(n/2) by omega))
    rw [pow_mul] at e
    simp only [g,Int.abs_natCast]
    exact_mod_cast e.trans_le (pow_le_pow_left₀ (by positivity) pL.le (n/2))
  refine ⟨i,mid,il,?_,rich (fun t => g (i+s*t)) n (by omega) small ?_⟩
  · rw [show s*(14*n)=14*(s*n) by ring]
    omega
  · rw [StrideOperators263.restrictDiff,mid]
    exact hit

theorem simultaneous (S : List ℕ) (pos : ∀ s ∈ S, 0 < s) (w : 0 < S.sum)
    (no : ∀ s ∈ S, ¬ Tail X s) :
    ∃ᶠ n in atTop, ∀ m ≤ n, 5*n ≤ 6*m → ∀ s ∈ S, ∃ i, m ≤ i ∧
      i+s*(14*m) ≤ 22*(S.sum*m)+10*S.sum ∧ Rich (fun t => (X (i+s*t):ℤ)) m := by
  have bad : ¬ Cover (fun i => (X i:ℤ)) S := by
    intro h
    obtain ⟨s,u,v⟩ := selection pos w h
    exact no s u v
  obtain ⟨M,h⟩ := eventually_atTop.1 (window o hb lim S.sum)
  unfold Cover at bad
  refine ((not_eventually.mp bad).and_eventually (eventually_ge_atTop (2*M))).mono ?_
  rintro n ⟨fail,hn⟩ m l r s hs
  have t : ¬ Flat (fun i => (X i:ℤ)) S.sum m s := fun f => fail ⟨m,l,r,s,hs,f⟩
  unfold Flat at t
  push Not at t
  obtain ⟨j,a,c,d⟩ := t
  obtain ⟨i,_,u,v⟩ := h m (by omega) s (pos s hs)
    (List.single_le_sum (fun x _ => Nat.zero_le x) s hs) j a c d
  exact ⟨i,u,v⟩

#print axioms rich
#print axioms window
#print axioms simultaneous
end FiniteOscillation263
