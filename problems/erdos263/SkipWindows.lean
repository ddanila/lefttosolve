import SkipCost

/-! No periodicity or growth assumption on the heights. A failed modular path
costs at least one cancellation in the precise interval tested. -/
namespace SkipWindows263
open Filter Finset Joint263 HistoryDecode263 HistoryPrimes263 HistoryRuns263
  Aggregate263 SkipCost263 ReducedSeries263 Topology

def blocked (u : ℕ → ℕ) (m n : ℕ) :=
  ∃ p : ℕ, p.Prime ∧ ¬ ∃ z c : ℕ → ZMod p, ∀ i ∈ Ico m n,
    c i * (u i : ZMod p) = z i + (u (i+1) : ZMod p) ∧ c i*z i = z (i+1) ∧
    ((u i : ZMod p) = 0 → z i ≠ 0)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem price {m n : ℕ} (bad : blocked u m n) :
    2 ≤ ∏ i ∈ Ico m n, g i := by
  obtain ⟨p,pr,no⟩ := bad
  by_contra! low
  apply no
  refine ⟨fun i => v i,fun i => b i,?_⟩
  intro i hi
  have gp : 0 < ∏ i ∈ Ico m n, g i := prod_pos fun i _ => (h.move i).1
  have le := Nat.le_of_dvd gp (dvd_prod_of_mem g hi)
  obtain ⟨pos,x,y⟩ := h.move i
  rw [show g i = 1 by omega,one_mul] at x y
  refine ⟨by rw [← Nat.cast_mul,← Nat.cast_add,x],by rw [← Nat.cast_mul,y],?_⟩
  intro du dv
  have e := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp du)
    ((ZMod.natCast_eq_zero_iff _ _).mp dv)
  rw [(h.data i).1.gcd_eq_one] at e
  exact pr.not_dvd_one e

/-- Each window may independently claim a path failure or an encounter.
Take their maximum within a single window to avoid double charging. -/
theorem combined (k : ℕ) : ∀ᶠ N in atTop, ∀ (S : Finset ℕ) (l r c : ℕ → ℕ) (W : ℕ),
    0 < W → (∀ j ∈ S, l j ≤ r j ∧ r j ≤ N) → (∀ i < N, depth S l r i ≤ W) →
    (∀ j ∈ S, c j ≤ (hit v u (l j) (r j))^2 ∨ (c j ≤ 2 ∧ blocked u (l j) (r j))) →
    (∏ j ∈ S, c j)^k < 2^(N*W) := by
  filter_upwards [small h 1 k] with N sm S l r c W wp ends cap claims
  rw [one_mul] at sm
  have single (j : ℕ) (hj : j ∈ S) : c j ≤ ∏ i ∈ Ico (l j) (r j), g i := by
    rcases claims j hj with a|⟨a,bad⟩
    · have mn := (ends j hj).1
      exact a.trans (Nat.le_of_dvd (prod_pos fun i _ => (h.move i).1)
        ((pow_dvd_pow_of_dvd (encounter h mn) 2).trans (Aggregate263.square h mn)))
    exact a.trans (SkipWindows263.price h bad)
  have gp : 0 < G g N := prod_pos fun i _ => (h.move i).1
  have bd := (prod_le_prod' single).trans (Nat.le_of_dvd (pow_pos gp W)
    (distribute S l r g N W (fun j hj => (ends j hj).2) cap))
  apply lt_of_le_of_lt (Nat.pow_le_pow_left bd k)
  rw [← pow_mul,mul_comm W k,pow_mul,pow_mul]
  exact Nat.pow_lt_pow_left sm (by omega)

theorem sparse (k : ℕ) : ∀ᶠ N in atTop, ∀ (S : Finset ℕ) (l r : ℕ → ℕ) (W : ℕ),
    0 < W → (∀ j ∈ S, l j ≤ r j ∧ r j ≤ N) → (∀ i < N, depth S l r i ≤ W) →
    (∀ j ∈ S, blocked u (l j) (r j)) → S.card*k < N*W := by
  filter_upwards [combined h k] with N bd S l r W wp ends cap fails
  have e := bd S l r (fun _ => 2) W wp ends cap
    (fun j hj => Or.inr ⟨le_rfl,fails j hj⟩)
  rw [prod_const,← pow_mul] at e
  exact lt_of_not_ge (fun no => e.not_ge (Nat.pow_le_pow_right (by decide) no))

omit h in
theorem transfer {a f : ℕ → ℕ} {m n : ℕ} (eq : ∀ i ≥ m, a i = f i)
    (bad : blocked a m n) : blocked f m n := by
  obtain ⟨p,pr,no⟩ := bad
  refine ⟨p,pr,?_⟩
  rintro ⟨z,c,w⟩
  apply no
  refine ⟨z,c,?_⟩
  intro i hi
  have l := (mem_Ico.mp hi).1
  rw [eq i l,eq (i+1) (by omega)]
  exact w i hi

omit h in
theorem irrational (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (k : ℕ) (often : ∀ M : ℕ, ∃ᶠ N in atTop, ∃ (S : Finset ℕ) (l r : ℕ → ℕ) (W : ℕ),
      0 < W ∧ (∀ j ∈ S, M ≤ l j ∧ l j ≤ r j ∧ r j ≤ N) ∧
      (∀ i < N, depth S l r i ≤ W) ∧
      (∀ j ∈ S, blocked (num b) (l j) (r j)) ∧ N*W ≤ S.card*k) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨a,d,f,A',o⟩ := Joint263.necessary b hb lim rat
  obtain ⟨M,ok⟩ := eventually_atTop.1 (decoded hb lim o)
  apply often M
  filter_upwards [SkipWindows263.sparse o k] with N bd
  rintro ⟨S,l,r,W,wp,ends,cap,bad,big⟩
  apply big.not_gt
  refine bd S l r W wp (fun j hj => (ends j hj).2) cap ?_
  intro j hj
  exact transfer (fun i le => (ok i ((ends j hj).1.trans le)).1) (bad j hj)

#print axioms price
#print axioms combined
#print axioms sparse
#print axioms transfer
#print axioms irrational
end SkipWindows263
