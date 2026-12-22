import HistoryDecode

/-! Charges shared by windows with explicit step multiplicity. -/
namespace SkipCost263
open Filter Finset Joint263 Aggregate263 HistoryWindow263 HistoryPrimes263
  HistoryRuns263 HistoryDecode263 Topology ReducedSeries263

def depth (S : Finset ℕ) (l r : ℕ → ℕ) (i : ℕ) :=
  (S.filter fun j => i ∈ Ico (l j) (r j)).card

theorem distribute (S : Finset ℕ) (l r g : ℕ → ℕ) (N W : ℕ)
    (ends : ∀ j ∈ S, r j ≤ N) (cap : ∀ i < N, depth S l r i ≤ W) :
    (∏ j ∈ S, ∏ i ∈ Ico (l j) (r j), g i) ∣ G g N ^ W := by
  have eq (j : ℕ) (hj : j ∈ S) :
      Ico (l j) (r j) = (range N).filter (fun i => i ∈ Ico (l j) (r j)) := by
    ext i
    simp only [mem_filter,mem_range]
    exact ⟨fun h => ⟨(mem_Ico.mp h).2.trans_le (ends j hj),h⟩,And.right⟩
  have rewriteProd (j : ℕ) (hj : j ∈ S) :
      (∏ i ∈ Ico (l j) (r j), g i) =
      ∏ i ∈ range N, if i ∈ Ico (l j) (r j) then g i else 1 := by
    rw [← prod_filter,← eq j hj]
  rw [prod_congr rfl rewriteProd,Finset.prod_comm,G,← prod_pow]
  apply prod_dvd_prod_of_dvd
  intro i hi
  rw [← prod_filter,prod_const]
  exact pow_dvd_pow _ (cap i (mem_range.mp hi))

/-- If the sharper crossing bound fails using entering primes, at least
one of those primes must divide the observed encounter product. -/
theorem skipped {u v : ℕ → ℕ} {m n K L : ℕ} (mn : m ≤ n) (kp : 0 < K)
    (p : ℕ → ℕ)
    (data : ∀ i < K, (p i).Prime ∧ L ≤ p i ∧ p i ∣ v m)
    (sep : ∀ i < K, ∀ j < K, i ≠ j → p i ≠ p j)
    (big : let R := ∏ i ∈ range K, p i
           u m + R*(1+skips u m n K R) ≤ u n)
    (vp : 0 < v m) : L ≤ hit v u m n := by
  -- Test against a constant product of primes on the window.
  by_contra! low
  let P := ∏ i ∈ range K, p i
  have safe (j : ℕ) (mj : m ≤ j) (jn : j ≤ n) : (u j).Coprime P := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    obtain ⟨pr,le,dv⟩ := data i (mem_range.mp hi)
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro du
    have d : p i ∣ hit v u m n := Nat.dvd_gcd dv
      (du.trans (dvd_prod_of_mem u (mem_Icc.mpr ⟨mj,jn⟩)))
    exact low.not_ge (le.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ vp) d))
  let w := fun j => if m ≤ j ∧ j ≤ n then P else 1
  have cw (j : ℕ) : (u j).Coprime (w j) := by
    unfold w
    split
    · next a => exact safe j a.1 a.2
    · exact Nat.coprime_one_right _
  apply big.not_gt
  refine tight mn kp p cw ?_ sep
  intro i hi
  refine ⟨(data i hi).1,dvd_gcd_iff.mpr ?_⟩
  intro j hj
  rw [show w j = P from if_pos (mem_Icc.mp hj)]
  exact dvd_prod_of_mem p (mem_range.mpr hi)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem shared (S : Finset ℕ) (l r : ℕ → ℕ) (N W : ℕ)
    (ends : ∀ j ∈ S, l j ≤ r j ∧ r j ≤ N)
    (cap : ∀ i < N, depth S l r i ≤ W) :
    (∏ j ∈ S, hit v u (l j) (r j))^2 ∣ G g N ^ W := by
  rw [← prod_pow]
  apply dvd_trans _ (distribute S l r g N W (fun j hj => (ends j hj).2) cap)
  apply prod_dvd_prod_of_dvd
  intro j hj
  have le := (ends j hj).1
  exact (pow_dvd_pow_of_dvd (encounter h le) 2).trans (Aggregate263.square h le)

/-- Uniform in the family and the overlap bound, even if they depend on N. -/
theorem sparse (k : ℕ) : ∀ᶠ N in atTop, ∀ (S : Finset ℕ) (l r : ℕ → ℕ) (W : ℕ),
    0 < W → (∀ j ∈ S, l j ≤ r j ∧ r j ≤ N) → (∀ i < N, depth S l r i ≤ W) →
    (∏ j ∈ S, hit v u (l j) (r j))^(2*k) < 2^(N*W) := by
  filter_upwards [small h 1 k] with N sm S l r W wp ends cap
  rw [one_mul] at sm
  have gp : 0 < G g N := prod_pos fun i _ => (h.move i).1
  have bd := Nat.le_of_dvd (pow_pos gp W) (shared h S l r N W ends cap)
  rw [pow_mul,pow_mul]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left bd k)
  rw [← pow_mul,mul_comm W k,pow_mul]
  exact Nat.pow_lt_pow_left sm (by omega)

omit h in
theorem irrational (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (k : ℕ) (often : ∀ M : ℕ, ∃ᶠ N in atTop, ∃ (S : Finset ℕ) (l r : ℕ → ℕ) (W : ℕ),
      0 < W ∧ (∀ j ∈ S, M ≤ l j ∧ l j ≤ r j ∧ r j ≤ N) ∧
      (∀ i < N, depth S l r i ≤ W) ∧
      2^(N*W) ≤ (∏ j ∈ S, hit (den b) (num b) (l j) (r j))^(2*k)) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨a,d,f,A',o⟩ := Joint263.necessary b hb lim rat
  obtain ⟨M,ok⟩ := eventually_atTop.1 (decoded hb lim o)
  apply often M
  filter_upwards [sparse o k] with N bd
  rintro ⟨S,l,r,W,wp,ends,cap,big⟩
  apply big.not_gt
  have eq : (∏ j ∈ S, hit (den b) (num b) (l j) (r j)) =
      ∏ j ∈ S, hit d a (l j) (r j) := by
    apply prod_congr rfl
    intro j hj
    have lo := (ends j hj).1
    unfold hit
    rw [(ok _ lo).2.1]
    exact congrArg (Nat.gcd _) (prod_congr rfl fun i hi =>
      (ok i (lo.trans (mem_Icc.mp hi).1)).1)
  rw [eq]
  exact bd S l r W wp (fun j hj => (ends j hj).2) cap

#print axioms HistoryWindow263.tight
#print axioms HistoryWindow263.skips_le
#print axioms distribute
#print axioms skipped
#print axioms shared
#print axioms sparse
#print axioms irrational
end SkipCost263
