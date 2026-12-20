import Support

/-! CRT deadlines apply across intervening cancellations. At a reduced
minimum they force wide separation among active primes if jumps are small. -/
namespace Spacing263
open Filter Topology Finset Budget263 Joint263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem deadline {K m D : ℕ} (cap : ∀ i ≥ m, u (i+1) ≤ u i+K)
    (rates : ∀ i ≥ m, rate b i < 2) (floorU : ∀ i ≥ m, D ≤ u i)
    (p : ℕ → ℕ) (pr : ∀ i < K, (p i).Prime) (init : ∀ i < K, p i ∣ v m)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j)) :
    ∃ i < K, ∃ j ≥ m, p i ∣ v j ∧ ¬ p i ∣ v (j+1) ∧ p i^2 ∣ g j ∧
      p i^2 * D < 2*(u m + ∏ s ∈ range K, p s) := by
  classical
  let S := u m + ∏ s ∈ range K, p s
  have reached : ∃ n, m ≤ n ∧ S ≤ u n := by
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h.escape.eventually (eventually_ge_atTop S))
    exact ⟨max m n,le_max_left _ _,hn _ (le_max_right _ _)⟩
  obtain ⟨mn,gain⟩ := Nat.find_spec reached
  obtain ⟨j,l,r,alt⟩ := Reduced263.window b u v g p m _ K mn
    (fun i => (h.data i).1) (fun i => (h.move i).2.1) (fun i => (h.move i).2.2)
    pr init pair gain
  obtain ⟨i,hi,d,z,_,e⟩ := alt.resolve_left (not_lt.mpr (cap j l))
  have below : u j < S := lt_of_not_ge fun ge => Nat.find_min reached r ⟨l,ge⟩
  have a : (g j:ℝ)*u (j+1) < 2*(S:ℝ) := by
    rw [h.ru]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (rates j l).le (by positivity))
      (mul_lt_mul_of_pos_left (by exact_mod_cast below) (by norm_num))
  exact ⟨i,hi,j,l,d,z,e,lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_of_dvd (h.move j).1 e) (floorU _ (by omega)))
    (by exact_mod_cast a : g j*u (j+1) < 2*S)⟩

theorem separation (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+2) :
    ∀ᶠ m in atTop, Low u m → ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      p ∣ v m → q ∣ v m → p*u m < 4*q := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cap.and
    (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro low p q hp hq lt pd qd
  let f (i : ℕ) := if i=0 then p else q
  have pair : ∀ i < 2, ∀ j < 2, i ≠ j → (f i).Coprime (f j) := by
    have cp := (Nat.coprime_primes hp hq).mpr lt.ne
    intro i hi j hj ne
    interval_cases i <;> interval_cases j
    · exact (ne rfl).elim
    · exact cp
    · exact cp.symm
    · exact (ne rfl).elim
  obtain ⟨i,hi,_,_,_,_,_,w⟩ := deadline h (K := 2)
    (fun i l => (hN i (hm.trans l)).1) (fun i l => (hN i (hm.trans l)).2)
    low f (fun i _ => by unfold f; split <;> assumption)
    (fun i _ => by unfold f; split <;> assumption) pair
  have l : p ≤ f i := by unfold f; split <;> omega
  have a : p^2*u m < 2*(u m+p*q) := by
    have t := (Nat.mul_le_mul_right (u m) (Nat.pow_le_pow_left l 2)).trans_lt w
    simpa [prod_range_succ,f] using t
  have b : 4*u m ≤ p^2*u m :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.two_le 2)
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  rw [← mul_assoc,← sq]
  nlinarith

#print axioms deadline
#print axioms separation
end Spacing263
