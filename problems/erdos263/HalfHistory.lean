import Locked
import FirstCost
import SignedSeed

/-! A finite criterion with half-index history at a future minimum.
The bound at each later index retains all accumulated row content. -/
namespace HalfHistory263
open Filter Topology Budget263 ReducedSeries263 Frontier263 Seed263

def content (Y : ℕ → ℕ) (i : ℕ) := Nat.gcd (Y i) (Y (i+1))
def red (Y : ℕ → ℕ) (i : ℕ) := Y i / content Y i

variable {b Y : ℕ → ℕ} {n m i : ℕ}

theorem floor (p : path b Y n) (nm : n ≤ m) {r : ℕ} (low : ∀ j ≥ m, r ≤ red Y j)
    (mi : m ≤ i) : ∀ j ≥ i, content Y i * r ≤ Y j := by
  intro j ij
  have grow : content Y i ≤ content Y j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      have a := (p (j+1)).1.2 j (by omega) (by omega)
      exact ih.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ a.2.1) (SignedSeed263.nested a))
  have e : content Y j * red Y j = Y j :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact (Nat.mul_le_mul grow (low j (mi.trans ij))).trans e.le

theorem barrier (p : path b Y n) (nm : n ≤ m) {r : ℕ} (low : ∀ j ≥ m, r ≤ red Y j)
    (mi : m ≤ i) : A i * (content Y i * r : ℕ) ≤ (b i:ℝ)*Y i := by
  by_contra! h
  let T : ℝ := ↑(content Y i * r)
  have tp : 0 < T := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) h) (ap i).le
  have a := (p (i+1)).1.2 i (by omega) (by omega)
  have x : 0 < (Y i:ℝ) := by exact_mod_cast a.1
  have u : 0 < (b i:ℝ) := by exact_mod_cast (show 0 < b i by have := a.2.2.1; omega)
  let e := A i*T/((b i:ℝ)*Y i)-1
  have ep : 0 < e := sub_pos.mpr ((lt_div_iff₀ (mul_pos u x)).mpr (by rw [one_mul]; exact h))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(7*e)) (show (1:ℝ) < 2 by norm_num)
  have long : 1 < 7*(2^k*e) := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 7*e)).mp hk]
  have w : Expansion263.follows b Y i k :=
    ⟨fun j l r => (p (i+k)).1.1 j (by omega) (by omega),
     fun j l r => (p (i+k)).1.2 j (by omega) (by omega)⟩
  have seed : (1+e)*b i*Y i ≤ A i*T := by
    unfold e
    rw [add_sub_cancel, mul_assoc, div_mul_cancel₀ _ (mul_pos u x).ne']
  obtain ⟨j,l,_,lt⟩ := Locked263.deadline w tp ep.le seed long
  exact lt.not_ge (by unfold T; exact_mod_cast floor p nm low mi j l)

theorem escape (p : path b Y n) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) :
    Tendsto (red Y) atTop atTop := by
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim (Seed263.rational p hb lim)
  apply o.escape.congr'
  filter_upwards [HankelOrbit263.pairs o hb lim,eventually_ge_atTop n] with i a ni
  have e := Triples263.unique _ _ _ _ _ _ _ _ ((p (i+1)).1.2 i ni (by omega)) a
  let Z := HankelOrbit263.X g u
  have eq : Z i * content Y i = Y i * HistoryPrimes263.G g i := by
    rw [← FirstCost263.content o i]
    unfold content
    rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left, mul_comm (Z i) (Y i),← e]
  have z : 0 < HistoryPrimes263.G g i := HankelOrbit263.gp o i
  have y := ((p (i+1)).1.2 i ni (by omega)).1
  have c : 0 < content Y i := Nat.gcd_pos_of_pos_left _ y
  have f : u i * content Y i = Y i := by
    apply Nat.eq_of_mul_eq_mul_left z
    rw [← mul_assoc, mul_comm _ (Y i)]
    exact eq
  unfold red
  exact (Nat.div_eq_of_eq_mul_left c f.symm).symm

theorem last (f : ℕ → ℕ) (esc : Tendsto f atTop atTop) (N : ℕ) :
    ∃ m ≥ N, ∀ j > m, f m < f j := by
  obtain ⟨i,hi,l⟩ := late f N
  obtain ⟨K,hK⟩ := eventually_atTop.1 (esc.eventually (eventually_gt_atTop (f i)))
  let P := fun j => f j = f i
  let m := Nat.findGreatest P (max K i)
  have e : f m = f i := Nat.findGreatest_spec (le_max_right K i) (show P i from rfl)
  have im : i ≤ m := le_of_not_gt fun h =>
    Nat.findGreatest_is_greatest (P := P) h (le_max_right K i) rfl
  refine ⟨m,hi.trans im,fun j hj => ?_⟩
  rw [e]
  by_cases jk : j ≤ max K i
  · exact lt_of_le_of_ne (l j (by omega)) (fun he => Nat.findGreatest_is_greatest hj jk (show P j from he.symm))
  exact hK j (by omega)

def live (m d L k : ℕ) := ∃ b Y : ℕ → ℕ, (∀ i, 0 < b i) ∧
  window b Y (m/2) (m-m/2+k) ∧
  (∀ i ≥ m, i ≤ m+k → red Y m + (if i = m then 0 else 1) ≤ red Y i ∧
    A i * (content Y i * (red Y m + if i = m then 0 else 1) : ℕ) ≤ (b i:ℝ)*Y i) ∧
  ∀ i ≥ m+L, i ≤ m+k → FiniteTarget263.close b i d

def empty (m : ℕ) := ∃ d : ℕ, ∀ L : ℕ, ∀ᶠ k in atTop, ¬live m d L k

theorem target :
    (∀ b : ℕ → ℕ, (∀ i, 0 < b i) → Tendsto (fun i => A i / b i) atTop (𝓝 1) →
      Irrational (∑' i, (1:ℝ) / b i)) ↔ ∀ᶠ m in atTop, empty m := by
  constructor
  · intro root
    apply Eventually.of_forall
    intro m
    have ban : FiniteTarget263.empty (m/2) := (FiniteTarget263.finite _).mpr
      (fun b Y hb p lim => Seed263.rational p hb lim (root b hb lim))
    obtain ⟨d,test⟩ := ban
    refine ⟨d,fun L => ?_⟩
    obtain ⟨K,hK⟩ := eventually_atTop.1 (test (m+L))
    filter_upwards [eventually_ge_atTop K] with k hk
    rintro ⟨c,Z,hc,w,_,fine⟩
    exact hK _ (show K ≤ m-m/2+k by omega) _ (WindowGlue263.mem w)
      ⟨c,Z,hc,w,rfl,fun i l r => fine i (by omega) (by omega)⟩
  intro stop c hc lim
  by_contra rat
  obtain ⟨Z,hZ⟩ := Frontier263.necessary c hc lim rat
  obtain ⟨N,hN⟩ := eventually_atTop.1 hZ
  obtain ⟨M,hM⟩ := eventually_atTop.1 stop
  obtain ⟨j,hj,low⟩ := last (red Z) (escape (n := N) (fun k => (hN N le_rfl k).1) hc lim) (M+2*N)
  have p : path c Z (j/2) := fun k => (hN _ (by omega) k).1
  obtain ⟨d,test⟩ := hM j (by omega)
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp lim (1/((d:ℝ)+1)) (by positivity))
  obtain ⟨k,hk⟩ := (test L).exists
  refine hk ⟨c,Z,hc,p _,?_,fun i l _ => hL i (by omega)⟩
  intro i l _
  have bound : ∀ t ≥ i, red Z j + (if i = j then 0 else 1) ≤ red Z t := by
    intro t ht
    by_cases e : t = j
    · simp [e,show i = j by omega]
    have := low t (by omega)
    split <;> omega
  exact ⟨bound i le_rfl,barrier p (by omega) bound le_rfl⟩

#print axioms floor
#print axioms barrier
#print axioms escape
#print axioms last
#print axioms target
end HalfHistory263
