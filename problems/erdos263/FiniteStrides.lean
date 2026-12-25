import FiniteScales
import StrideMass

/-! Uniform one-sided tests and simultaneous cancellation on finite stride families. -/
namespace FiniteStrides263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263
open AdaptiveWeighted263 OriginScale263 MovingOrder263 StrideSwitch263 FiniteScales263

def GoodAt (W : ℕ) (b : ℕ → ℕ) (k n s : ℕ) : Prop :=
  ∀ a < s,
    (∀ j, n ≤ j → j ≤ 22*(W*n)+10*W → j%s = a → -repetition b j < k*sample b s n j) ∨
    (∀ j, n ≤ j → j ≤ 22*(W*n)+10*W → j%s = a → k*sample b s n j < repetition b j)

def CoveredAt (b : ℕ → ℕ) (S : List ℕ) : Prop :=
  ∀ k, ∀ᶠ n in atTop, ∃ m ≤ n, 5*n ≤ 6*m ∧ ∃ s ∈ S, GoodAt S.sum b k m s

def Runs (b : ℕ → ℕ) (S : List ℕ) : Prop :=
  ∃ k : ℕ, ∃ᶠ n in atTop, ∀ m ≤ n, 5*n ≤ 6*m → ∀ s ∈ S,
    ∃ i j, m ≤ i ∧ i ≤ 22*(S.sum*m)+10*S.sum ∧
      m ≤ j ∧ j ≤ 22*(S.sum*m)+10*S.sum ∧ i%s = j%s ∧
      k*sample b s m i ≤ -repetition b i ∧ repetition b j ≤ k*sample b s m j

theorem failed {b : ℕ → ℕ} {S : List ℕ} (h : ¬ CoveredAt b S) : Runs b S := by
  obtain ⟨k,v⟩ := not_forall.mp h
  refine ⟨k,(not_eventually.mp v).mono ?_⟩
  intro n bad m l r s hs
  have t : ¬ GoodAt S.sum b k m s := fun z => bad ⟨m,l,r,s,hs,z⟩
  unfold GoodAt at t
  push Not at t
  obtain ⟨a,_,⟨i,u,p,e,y⟩,j,w,q,f,x⟩ := t
  exact ⟨i,j,u,p,w,q,e.trans f.symm,y,x⟩

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

private theorem room (n : ℕ) (hn : 16 ≤ n) : 16*n ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; omega

include o hb lim

theorem localZero (W : ℕ) : ∀ᶠ n in atTop, ∀ s, 0 < s → s ≤ W →
    GoodAt W b (2*q) n s → Flat (fun t => (X t:ℤ)) W n s := by
  let g := fun t => (X t:ℤ)
  have sm : ∀ᶠ y : ℝ in 𝓝[>] 1, y^(32*W) < 2 :=
    ((continuousAt_id.pow (32*W)).continuousWithinAt).eventually (gt_mem_nhds (by simp))
  have hi : ∀ᶠ y : ℝ in 𝓝[>] 1, 1 < y := self_mem_nhdsWithin
  obtain ⟨L,hL,pL⟩ := (hi.and sm).exists
  change 1 < L at hL
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (Sparse263.subexp X (OriginPath263.pos o hb) (OriginPath263.ratioLimit o hb lim) L hL)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (CriticalPrime263.tiny o hb lim)
  filter_upwards [eventually_ge_atTop (m+a+16)] with n hn
  intro s st hs good j lo up
  let i := j-s*(7*n)
  have sw := Nat.mul_le_mul_right n hs
  have nw : n ≤ W*n := by simpa using Nat.mul_le_mul_right n (st.trans_le hs)
  have wn : W ≤ W*n := by simpa using Nat.mul_le_mul_left W (show 1 ≤ n by omega)
  have eq : s*(7*n) = 7*(s*n) := by ring
  have il : n ≤ i := by unfold i; omega
  have mid : i+s*(7*n)=j := by unfold i; omega
  have small : ∀ t ≤ 16*n, |g (i+s*t)| < 2^n := by
    intro t l
    have low : n ≤ i+s*t := by omega
    have high : i+s*t ≤ (32*W)*n := by
      have v := Nat.mul_le_mul_left s l
      rw [show s*(16*n)=16*(s*n) by ring] at v
      rw [Nat.mul_assoc]
      omega
    have v := hm (i+s*t-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at v
    have e := v.trans_le (pow_le_pow_right₀ hL.le (show i+s*t-1 ≤ (32*W)*n by omega))
    rw [pow_mul] at e
    simp only [g,Int.abs_natCast]
    exact_mod_cast e.trans_le (pow_le_pow_left₀ (by positivity) pL.le n)
  have bound (t : ℕ) (nt : n ≤ t) : 8*((2*n:ℕ):ℝ) ≤ A t := by
    have p := room n (by omega)
    have bnd := p.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (nt.trans (Nat.lt_two_pow_self (n := t)).le))
    unfold A
    exact_mod_cast (show 8*(2*n) ≤ 2^2^t by omega)
  have est (t : ℕ) (nt : n ≤ t) :
      0 < (diff g s (2*n) t:ℝ) - q*sample b s n t ∧
        (diff g s (2*n) t:ℝ) - q*sample b s n t < 1/2 := by
    have z := ha t (by omega) (List.replicate (2*n) s)
      (by intro x hx; exact (List.mem_replicate.mp hx).2.symm ▸ st) (by simpa using bound t nt)
    unfold sample g
    rw [← evenOrder,decomposition o,add_sub_cancel_left]
    exact z
  have key (t : ℕ) (nt : n ≤ t) (nz : diff g s (2*n) t ≠ 0) :
      (G t:ℝ) ≤ |(diff g s (2*n) t:ℝ)| := by
    apply CriticalOrder263.gap _ nz
    rw [← evenOrder]
    exact lattice o _ _ _ le_rfl
  have upper (t : ℕ) (ht : t ≤ 14*n) : i+s*t ≤ 22*(W*n)+10*W := by
    have v := Nat.mul_le_mul_left s ht
    rw [show s*(14*n)=14*(s*n) by ring] at v
    omega
  have modEq (t : ℕ) : (i+s*t)%s = i%s := by simp
  rw [← mid]
  apply strideVanish g i s n small
  rcases good (i%s) (Nat.mod_lt i st) with lower|higher
  · left
    intro t ht
    have v := lower _ (by omega) (upper t ht) (modEq t)
    push_cast at v
    by_contra! h
    have w := key _ (by omega) h.ne
    rw [abs_of_neg (by exact_mod_cast h : (diff g s (2*n) (i+s*t):ℝ) < 0)] at w
    linarith [(est (i+s*t) (by omega)).1,o.rep (i+s*t)]
  · right
    intro t ht
    have v := higher _ (by omega) (upper t ht) (modEq t)
    push_cast at v
    by_contra! h
    have w := key _ (by omega) h.ne'
    rw [abs_of_pos (by exact_mod_cast h : (0:ℝ) < diff g s (2*n) (i+s*t))] at w
    have a1 : (1:ℝ) ≤ G (i+s*t) := by exact_mod_cast (show 1 ≤ G (i+s*t) from o.gp _)
    linarith [(est (i+s*t) (by omega)).2,o.rep (i+s*t)]

theorem toCover {S : List ℕ} (pos : ∀ s ∈ S, 0 < s) (h : CoveredAt b S) :
    Cover (fun i => (X i:ℤ)) S := by
  obtain ⟨M,t⟩ := eventually_atTop.1 (localZero o hb lim S.sum)
  filter_upwards [h (2*q),eventually_ge_atTop (2*M)] with n u l
  obtain ⟨m,r,v,s,hs,z⟩ := u
  exact ⟨m,r,v,s,hs,t m (by omega) s (pos s hs)
    (List.single_le_sum (fun x _ => Nat.zero_le x) s hs) z⟩

theorem alternatives (S : List ℕ) (pos : ∀ s ∈ S, 0 < s) (w : 0 < S.sum) :
    (∃ s ∈ S, Tail X s) ∨ Runs b S := by
  by_cases h : CoveredAt b S
  · exact Or.inl (selection pos w (toCover o hb lim pos h))
  · exact Or.inr (failed h)

omit o in
theorem irrational (S : List ℕ) (pos : ∀ s ∈ S, 0 < s) (w : 0 < S.sum)
    (no : ¬ Runs b S) (bad : ∀ s ∈ S, ¬ StridePeriod263.Periodic b s) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,t,h⟩ := data b hb lim rat
  obtain ⟨s,u,v⟩ := (alternatives h hb lim S pos w).resolve_right no
  exact bad s u (StridePeriod263.required h hb lim (pos s u) v)

#print axioms failed
#print axioms localZero
#print axioms toCover
#print axioms alternatives
#print axioms irrational
end FiniteStrides263
