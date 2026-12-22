import SkipCost

/-! A common cancellation choice across all factors of the modulus.
The pin predicate chooses where to use the decoded denominator. -/
namespace ModularCost263
open Filter Finset Joint263 HistoryPrimes263 HistoryRuns263 HistoryDecode263
  SkipCost263 Topology ReducedSeries263

def path (b u v : ℕ → ℕ) (pin : ℕ → Prop) (M m n : ℕ) (f z : ℕ → ℕ) :=
  (∀ i ∈ Icc m n, (u i).Coprime (Nat.gcd (z i) M) ∧ (pin i → z i ≡ v i [MOD M])) ∧
  ∀ i ∈ Ico m n, 0 < f i ∧ b i*u i ≡ z i + f i*u (i+1) [MOD M] ∧
    b i*z i ≡ f i*z (i+1) [MOD M]

def feasible (b u v : ℕ → ℕ) (pin : ℕ → Prop) (M m n C : ℕ) :=
  ∃ f z, path b u v pin M m n f z ∧ (∏ i ∈ Ico m n, f i) = C

/-- Zero marks infeasibility. Every nonempty set of paths has positive cost. -/
noncomputable def price (b u v : ℕ → ℕ) (pin : ℕ → Prop) (M m n : ℕ) : ℕ := by
  classical
  exact if h : ∃ C, feasible b u v pin M m n C then Nat.find h else 0

variable {b u v g U : ℕ → ℕ} {pin : ℕ → Prop} {M m n : ℕ}

theorem minimum {C : ℕ} (a : feasible b u v pin M m n C) :
    feasible b u v pin M m n (price b u v pin M m n) ∧
    0 < price b u v pin M m n ∧ price b u v pin M m n ≤ C := by
  classical
  have e : ∃ D, feasible b u v pin M m n D := ⟨C,a⟩
  rw [price,dif_pos e]
  refine ⟨Nat.find_spec e,?_,Nat.find_min' e a⟩
  obtain ⟨f,z,p,w⟩ := Nat.find_spec e
  rw [← w]
  exact prod_pos fun i hi => (p.2 i hi).1

theorem actual (h : Orbit b u v g U) {a d : ℕ → ℕ}
    (eq : ∀ i ∈ Icc m n, a i = u i ∧ d i = v i) :
    feasible b a d pin M m n (∏ i ∈ Ico m n, g i) := by
  refine ⟨g,v,⟨?_,?_⟩,rfl⟩
  · intro i hi
    rw [(eq i hi).1,(eq i hi).2]
    exact ⟨(h.data i).1.coprime_dvd_right (Nat.gcd_dvd_left _ _),fun _ => Nat.ModEq.refl _⟩
  intro i hi
  obtain ⟨l,r⟩ := mem_Ico.mp hi
  rw [(eq i (mem_Icc.mpr ⟨l,r.le⟩)).1,(eq (i+1) (mem_Icc.mpr (by omega))).1,
    (h.move i).2.1,(h.move i).2.2]
  exact ⟨(h.move i).1,Nat.ModEq.refl _,Nat.ModEq.refl _⟩

theorem aggregate (h : Orbit b u v g U) (S : Finset ℕ) (l r C : ℕ → ℕ) (N W : ℕ)
    (ends : ∀ j ∈ S, r j ≤ N) (cap : ∀ i < N, depth S l r i ≤ W)
    (bd : ∀ j ∈ S, C j ≤ ∏ i ∈ Ico (l j) (r j), g i) :
    (∏ j ∈ S, C j) ≤ G g N ^ W := by
  have gp : 0 < G g N := prod_pos fun i _ => (h.move i).1
  exact (prod_le_prod' bd).trans
    (Nat.le_of_dvd (pow_pos gp W) (distribute S l r g N W ends cap))

noncomputable def quoteCost (b : ℕ → ℕ) (pin : ℕ → Prop) (M m n : ℕ) :=
  price b (num b) (den b) pin M m n

theorem irrational (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (k : ℕ) (often : ∀ A : ℕ, ∃ᶠ N in atTop, ∃ (S : Finset ℕ) (l r D : ℕ → ℕ)
      (pins : ℕ → ℕ → Prop) (W : ℕ), 0 < W ∧
      (∀ j ∈ S, A ≤ l j ∧ l j ≤ r j ∧ r j ≤ N ∧ 0 < D j) ∧
      (∀ i < N, depth S l r i ≤ W) ∧
      2^(N*W) ≤ (∏ j ∈ S, quoteCost b (pins j) (D j) (l j) (r j))^k) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨a,d,f,A',o⟩ := Joint263.necessary b hb lim rat
  obtain ⟨L,ok⟩ := eventually_atTop.1 (decoded hb lim o)
  apply often L
  filter_upwards [small o 1 k] with N sm
  rintro ⟨S,l,r,D,pins,W,wp,ends,cap,big⟩
  rw [one_mul] at sm
  have bd := aggregate o S l r (fun j => quoteCost b (pins j) (D j) (l j) (r j))
    N W (fun j hj => (ends j hj).2.2.1) cap (by
      intro j hj
      unfold quoteCost
      refine (minimum (actual o (m := l j) (n := r j) (a := num b) (d := den b)
        (M := D j) (pin := pins j) ?_)).2.2
      intro i hi
      have e := ok i ((ends j hj).1.trans (mem_Icc.mp hi).1)
      exact ⟨e.1,e.2.1⟩)
  apply big.not_gt
  apply lt_of_le_of_lt (Nat.pow_le_pow_left bd k)
  rw [← pow_mul,mul_comm W k,pow_mul,pow_mul]
  exact Nat.pow_lt_pow_left sm (by omega)

#print axioms minimum
#print axioms actual
#print axioms aggregate
#print axioms irrational
end ModularCost263
