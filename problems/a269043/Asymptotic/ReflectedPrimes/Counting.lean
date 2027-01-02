module

public import ReflectedPrimes.Spread

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

/-! Each scale gives many distinct values with many representations. -/

variable {n L R : ℕ}

def shifts (L : ℕ) := Ico L (2 * L)

@[simp] theorem card_shifts (L : ℕ) : (shifts L).card = L := by
  rw [shifts, Nat.card_Ico]
  omega

def counts (n L v : ℕ) := ((shifts L).filter fun k => reflected n k = v).card

def values (n L : ℕ) := (shifts L).image (reflected n)

theorem count_sum (n L : ℕ) : ∑ v ∈ values n L, counts n L v = L := by
  calc
    _ = (shifts L).card := (card_eq_sum_card_fiberwise
      (f := reflected n) (s := shifts L) (t := values n L)
      (fun _ hk => mem_image_of_mem _ hk)).symm
    _ = L := card_shifts L

private theorem thin {s : Finset ℕ} {R B : ℕ} (hr : 0 < R)
    (bound : ∀ i ∈ s, ∀ j ∈ s, i * R ≤ j * R + B) :
    s.card * R ≤ B + R := by
  by_cases hn : s.Nonempty
  · let m := s.min' hn
    have hm : m ∈ s := min'_mem s hn
    have sub : s ⊆ Icc m (m+B/R) := by
      intro i hi
      have mi : m ≤ i := min'_le s _ hi
      have e : (i-m) * R ≤ B := by rw [Nat.sub_mul]; have := bound i hi m hm; omega
      have : i-m ≤ B/R := (Nat.le_div_iff_mul_le hr).mpr e
      exact mem_Icc.mpr ⟨mi, by omega⟩
    have card := card_le_card sub
    rw [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left] at card
    calc
      _ ≤ (B/R+1)*R := Nat.mul_le_mul_right _ card
      _ ≤ _ := by rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self B R) _
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, zero_mul]
    exact Nat.zero_le _

namespace Window

theorem few_values (h : Window n L R) : (values n L).card * R ≤ 74 * L := by
  have bound : ∀ i ∈ values n L, ∀ j ∈ values n L, i * R ≤ j * R + 73 * L := by
    intro i hi j hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact_mod_cast h.spread hk hl
  have := thin h.pos.2.1 bound
  have := h.width
  omega

theorem few_offsets (h : Window n L R) (v : ℕ) : counts n L v * R ≤ 257 * L := by
  let s := (shifts L).filter fun k => reflected n k = v
  have bound : ∀ i ∈ s, ∀ j ∈ s, i * R ≤ j * R + 256 * L := by
    intro i hi j hj
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,d⟩ := mem_filter.mp hj
    exact h.separation c a (d.trans b.symm)
  change s.card * R ≤ 257 * L
  have := thin h.pos.2.1 bound
  have := h.width
  omega

theorem allowed (h : Window n L R) : shifts L ⊆ Ico 1 n := by
  intro i hi
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  have := h.span
  have := h.pos.1
  exact mem_Ico.mpr ⟨by omega, by omega⟩

/-- At least R/514 values occur at least r times in this band when 148*r ≤ R. -/
theorem abundant (h : Window n L R) {r : ℕ} (hr : 148*r ≤ R) :
    R ≤ 514 * ((values n L).filter (fun v => r ≤ counts n L v)).card := by
  let V := values n L
  let T := V.filter (fun v => r ≤ counts n L v)
  have weighted : (∑ v ∈ V, counts n L v * R) ≤
      ∑ v ∈ V, (r * R + if r ≤ counts n L v then 257 * L else 0) := by
    apply sum_le_sum
    intro v _
    by_cases b : r ≤ counts n L v
    · rw [ite_eq_left b]
      exact (h.few_offsets v).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right b, add_zero]
      exact Nat.mul_le_mul_right R (by omega)
  rw [← sum_mul, count_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul] at weighted
  change L * R ≤ V.card * (r * R) + T.card * (257 * L) at weighted
  have hv : V.card * R ≤ 74 * L := h.few_values
  have hv' : 2 * (V.card * (r*R)) ≤ L * R := by
    nlinarith only [Nat.mul_le_mul_right r hv, Nat.mul_le_mul_left L hr]
  apply Nat.le_of_mul_le_mul_left _ h.pos.1
  change L * R ≤ L * (514 * T.card)
  nlinarith only [weighted, hv']

theorem global (h : Window n L R) {r : ℕ} (hr : 148*r ≤ R) :
    R ≤ 514 * (repeatedValues n r).card := by
  apply (h.abundant hr).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro v hv
  obtain ⟨vm,vc⟩ := mem_filter.mp hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp vm
  exact mem_filter.mpr ⟨mem_image_of_mem _ (h.allowed hk),
    vc.trans (card_le_card (filter_subset_filter _ h.allowed))⟩

end Window

#print axioms Reflected.Window.global

end Reflected
