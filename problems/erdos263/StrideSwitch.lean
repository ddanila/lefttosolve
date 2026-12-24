import StrideOperators

/-! A choice of stride per scale and a separate one-sided bound per residue. -/
namespace StrideSwitch263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263
open AdaptiveWeighted263 OriginScale263 MovingOrder263 StrideOperators263

noncomputable def sample (b : ℕ → ℕ) (s n j : ℕ) :=
  mixed (scaledPrefix b) (List.replicate (2*n) s) j

def Good (b : ℕ → ℕ) (k n s : ℕ) : Prop :=
  ∀ a < s,
    (∀ j, n ≤ j → j ≤ 52*n+35 → j%s = a → -repetition b j < k*sample b s n j) ∨
    (∀ j, n ≤ j → j ≤ 52*n+35 → j%s = a → k*sample b s n j < repetition b j)

def Switching (b : ℕ → ℕ) : Prop :=
  ∀ k, ∀ᶠ n in atTop, Good b k n 2 ∨ Good b k n 3

/-- Good scales may have multiplicative gaps up to 37/34. -/
def Covered (b : ℕ → ℕ) : Prop :=
  ∀ k, ∀ᶠ n in atTop, ∃ m ≤ n, 34*n ≤ 37*m ∧ (Good b k m 2 ∨ Good b k m 3)

theorem cover {b : ℕ → ℕ} (sw : Switching b) : Covered b := by
  intro k
  filter_upwards [sw k] with n h
  exact ⟨n,le_rfl,by omega,h⟩

def Returns (b : ℕ → ℕ) (s : ℕ) : Prop := ∀ k, ∃ᶠ n in atTop, Good b k n s

def Tail (X : ℕ → ℕ) (s : ℕ) : Prop :=
  ∃ r m, ∀ j ≥ m, diff (fun t => (X t:ℤ)) s r j = 0

theorem strideVanish (g : ℕ → ℤ) (i s n : ℕ)
    (small : ∀ t ≤ 16*n, |g (i+s*t)| < 2^n)
    (one : (∀ t ≤ 14*n, 0 ≤ diff g s (2*n) (i+s*t)) ∨
           (∀ t ≤ 14*n, diff g s (2*n) (i+s*t) ≤ 0)) :
    diff g s (2*n) (i+s*(7*n)) = 0 := by
  let f := fun t => g (i+s*t)
  rw [← restrictDiff]
  have z : ∀ j, 0 ≤ j → j ≤ 0+16*n → |f j| < 2^n :=
    fun j _ hj => small j (by omega)
  rcases one with p|p
  · have e := MovingRigidity263.vanish f n 0 z (by
      intro t _ ht
      rw [restrictDiff]
      exact p t (by omega))
    simpa [f] using e
  · have e := MovingRigidity263.vanish (-f) n 0
      (fun j l r => by simpa using z j l r) (by
        intro t _ ht
        rw [MovingRigidity263.flip,neg_nonneg,restrictDiff]
        exact p t (by omega))
    rw [MovingRigidity263.flip,neg_eq_zero] at e
    simpa [f] using e
theorem evenOrder (g : ℕ → ℤ) (s n i : ℕ) :
    mixed g (List.replicate (2*n) s) i = diff g s (2*n) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ 2,List.replicate_succ,List.replicate_succ]
    simp only [mixed,ih,diff,span]
    ring

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

private theorem room (n : ℕ) (hn : 16 ≤ n) : 16*n ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; omega

include o hb lim

theorem localZero : ∀ᶠ n in atTop, ∀ s, (s=2 ∨ s=3) → Good b (2*q) n s →
    ∀ j, 22*n ≤ j → j ≤ 25*n+35+(6-s)*(2*n) →
      diff (fun t => (X t:ℤ)) s (2*n) j = 0 := by
  let g := fun t => (X t:ℤ)
  have sm : ∀ᶠ y : ℝ in 𝓝[>] 1, y^64 < 2 :=
    ((continuousAt_id.pow 64).continuousWithinAt).eventually (gt_mem_nhds (by simp))
  have hi : ∀ᶠ y : ℝ in 𝓝[>] 1, 1 < y := self_mem_nhdsWithin
  obtain ⟨L,hL,pL⟩ := (hi.and sm).exists
  change 1 < L at hL
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (Sparse263.subexp X (OriginPath263.pos o hb) (OriginPath263.ratioLimit o hb lim) L hL)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (CriticalPrime263.tiny o hb lim)
  filter_upwards [eventually_ge_atTop (m+a+16)] with n hn
  intro s hs good j lo up
  let i := j-s*(7*n)
  have st : 0 < s := by omega
  have il : n ≤ i := by unfold i; rcases hs with rfl|rfl <;> omega
  have mid : i+s*(7*n)=j := by unfold i; rcases hs with rfl|rfl <;> omega
  have small : ∀ t ≤ 16*n, |g (i+s*t)| < 2^n := by
    intro t l
    have low : n ≤ i+s*t := by omega
    have high : i+s*t ≤ 64*n := by rcases hs with rfl|rfl <;> omega
    have v := hm (i+s*t-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at v
    have e := v.trans_le (pow_le_pow_right₀ hL.le (show i+s*t-1 ≤ 64*n by omega))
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
  have upper (t : ℕ) (ht : t ≤ 14*n) : i+s*t ≤ 52*n+35 := by
    rcases hs with rfl|rfl <;> omega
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

theorem common (sw : Covered b) : Tail X 6 := by
  obtain ⟨M,hm⟩ := eventually_atTop.1 (localZero o hb lim)
  obtain ⟨K,hk⟩ := eventually_atTop.1 (sw (2*q))
  let N := 2*M+K
  refine ⟨2*N,22*N,fun j hj => overlap _ N ?_ j N le_rfl hj⟩
  intro n hn j lo up
  obtain ⟨m,l,r,u⟩ := hk n (by unfold N at hn; omega)
  have z := hm m (by unfold N at hn; omega)
  rw [show 2*n = 2*m+(2*n-2*m) by omega]
  apply raiseOrder
  intro t tl tu
  rcases u with u|u
  · exact six _ 2 (Or.inl rfl) _ _ (fun x a d => z 2 (Or.inl rfl) u x (by omega) (by omega))
  · exact six _ 3 (Or.inr rfl) _ _ (fun x a d => z 3 (Or.inr rfl) u x (by omega) (by omega))

theorem recurringAt (sw : Covered b) {s : ℕ} (hs : s=2 ∨ s=3)
    (often : ∃ᶠ n in atTop, Good b (2*q) n s) : Tail X s := by
  obtain ⟨r,m,h⟩ := common o hb lim sw
  obtain ⟨n,u,z,l⟩ := (often.and_eventually
    ((localZero o hb lim).and (eventually_ge_atTop (m+r)))).exists
  refine ⟨2*n,24*n,propagate _ _ r ?_ ?_⟩
  · rw [exchange]
    exact afterZero _ _ _ _ (fun j hj => h j (by omega))
  · intro j lo hi
    exact z s hs u _ (by omega) (by rcases hs with rfl|rfl <;> omega)

theorem eitherTail (sw : Covered b) : Tail X 2 ∨ Tail X 3 := by
  by_cases u : ∃ᶠ n in atTop, Good b (2*q) n 2
  · exact Or.inl (recurringAt o hb lim sw (Or.inl rfl) u)
  right
  apply recurringAt o hb lim sw (Or.inr rfl)
  by_contra v
  obtain ⟨N,h⟩ := eventually_atTop.1 ((not_frequently.mp u).and (not_frequently.mp v))
  obtain ⟨n,⟨m,_,l,w⟩,lo⟩ := ((sw (2*q)).and (eventually_ge_atTop (2*N))).exists
  exact not_or.mpr (h m (by omega)) w

theorem polynomial (sw : Covered b) (two : Returns b 2) (three : Returns b 3) :
    Tail X 1 := by
  obtain ⟨a,m,h⟩ := recurringAt o hb lim sw (Or.inl rfl) (two _)
  obtain ⟨d,k,v⟩ := recurringAt o hb lim sw (Or.inr rfl) (three _)
  exact ⟨a+d,m+k,combine _ _ _ _ (fun j hj => h j (by omega)) (fun j hj => v j (by omega))⟩

#print axioms cover
#print axioms strideVanish
#print axioms evenOrder
#print axioms localZero
#print axioms common
#print axioms recurringAt
#print axioms eitherTail
#print axioms polynomial
end StrideSwitch263
