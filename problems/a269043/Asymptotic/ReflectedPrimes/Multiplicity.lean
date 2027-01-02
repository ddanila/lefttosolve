module

public import ReflectedPrimes.Uniform
public import ReflectedPrimes.Counting

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

/-! Many distinct sums, with many representations each, already at short offsets. -/

/-- Count only offsets k with k*m ≤ n. -/
def short (n m : ℕ) := (Ico 1 n).filter (fun k => k*m ≤ n)

def popular (n m : ℕ) : Finset ℕ :=
  ((short n m).image (reflected n)).filter fun v =>
     m ≤ ((short n m).filter (fun k => reflected n k = v)).card

theorem Window.short_many {n L R m : ℕ} (h : Window n L R) (hr : 514*m ≤ R) :
    m ≤ (popular n m).card := by
  have sub : shifts L ⊆ short n m := by
    intro k hk
    have := (mem_Ico.mp hk).2
    exact mem_filter.mpr ⟨h.allowed hk, calc
      k*m ≤ (2*L)*m := Nat.mul_le_mul_right _ (by omega)
      _ = L * (2*m) := by ring
      _ ≤ L*R := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := h.low⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 514 by decide)
  apply (hr.trans (h.abundant (r := m) (by omega))).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro v hv
  obtain ⟨vm,vc⟩ := mem_filter.mp hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp vm
  exact mem_filter.mpr ⟨mem_image_of_mem _ (sub hk),
    vc.trans (card_le_card (filter_subset_filter _ sub))⟩

theorem scale_nat {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => ⌊scale b n⌋₊) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  have h : Tendsto (fun n : ℕ => scale b n) atTop atTop :=
    (scale_increases hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (k:ℝ)] with n hn
  exact Nat.le_floor hn

/-- At least m different values, each with at least m representations
by offsets k ≤ n/m, for m = floor(exp(c sqrt(log n))). -/
theorem multiplicity : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    let m := ⌊scale c n⌋₊
    m ≤ (popular n m).card := by
  obtain ⟨b,hb,h⟩ := eventually_window
  let c := b/2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [h, (scale_nat hc).eventually_ge_atTop 514] with n hn hm
  let m := ⌊scale c n⌋₊
  change 514 ≤ m at hm
  have hr : (↑(514*m):ℝ) ≤ scale b n := by
    calc
      _ ≤ (↑(m*m):ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hm)
      _ = (m:ℝ)^2 := by rw [pow_two, Nat.cast_mul]
      _ ≤ scale c n ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (scale_pos c n).le) 2
      _ = _ := by rw [scale_sq, show 2*c = b by dsimp [c]; ring]
  exact (hn (514*m) (by omega) hr).short_many le_rfl

theorem short_to_all {n m r : ℕ} (h : r ≤ m) : popular n m ⊆ repeatedValues n r := by
  intro v hv
  obtain ⟨vm,vc⟩ := mem_filter.mp hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp vm
  have sub : short n m ⊆ Ico 1 n := filter_subset _ _
  exact mem_filter.mpr ⟨mem_image_of_mem _ (sub hk),
    (h.trans vc).trans (card_le_card (filter_subset_filter _ sub))⟩

theorem divergence (r : ℕ) :
    Tendsto (fun n : ℕ => (repeatedValues n r).card) atTop atTop := by
  obtain ⟨c,hc,h⟩ := multiplicity
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [h, (scale_nat hc).eventually_ge_atTop (max r k)] with n hn hm
  exact ((le_max_right r k).trans hm).trans
    (hn.trans (card_le_card (short_to_all ((le_max_left r k).trans hm))))

/-- The eventual version of the exact OEIS collision statement. -/
theorem collision : ∀ᶠ n : ℕ in atTop,
    ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < n ∧
      prime (n + k) + prime (n - k) = prime (n + l) + prime (n - l) := by
  filter_upwards [(divergence 2).eventually_gt_atTop 0] with n hn
  obtain ⟨v,hv⟩ := card_pos.mp hn
  obtain ⟨k,hk,l,hl,ne⟩ := one_lt_card.mp (mem_filter.mp hv).2
  obtain ⟨ak,bk⟩ := mem_filter.mp hk
  obtain ⟨al,bl⟩ := mem_filter.mp hl
  rcases ne.lt_or_gt with a|a
  · exact ⟨k,l,(mem_Ico.mp ak).1,a,(mem_Ico.mp al).2,bk.trans bl.symm⟩
  · exact ⟨l,k,(mem_Ico.mp al).1,a,(mem_Ico.mp ak).2,bl.trans bk.symm⟩

#print axioms Reflected.multiplicity
#print axioms Reflected.divergence
#print axioms Reflected.collision

end Reflected
