module

public import ReflectedPrimes.Counting

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

/-! Each scale contributes a linear number of pairs of distinct offsets. -/

variable {n L R : ℕ}

/-- Ordered pairs, including the diagonal. -/
def ordered (n : ℕ) (s : Finset ℕ) :=
  (s ×ˢ s).filter fun a => reflected n a.1 = reflected n a.2

/-- Count a collision only once, without the diagonal. -/
def pairs (n : ℕ) (s : Finset ℕ) :=
  (ordered n s).filter fun a => a.1 < a.2

theorem mem_pairs {s : Finset ℕ} {a : ℕ × ℕ} :
    a ∈ pairs n s ↔ (a.1 ∈ s ∧ a.2 ∈ s) ∧
        reflected n a.1 = reflected n a.2 ∧ a.1 < a.2 := by
  simp only [pairs, ordered, mem_filter, mem_product, and_assoc]

theorem diagonal (n : ℕ) (s : Finset ℕ) :
    (ordered n s).card ≤ 2 * (pairs n s).card + s.card := by
  let P := pairs n s
  have sub : ordered n s ⊆ (P ∪ P.image Prod.swap) ∪ s.image (fun i => (i,i)) := by
    rintro ⟨i,j⟩ h
    obtain ⟨hij,e⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_product.mp hij
    rcases lt_trichotomy i j with l|rfl|l
    · exact mem_union_left _ (mem_union_left _ (mem_pairs.mpr ⟨⟨a,b⟩,e,l⟩))
    · exact mem_union_right _ (mem_image_of_mem _ a)
    · have h' : (j,i) ∈ P := mem_pairs.mpr ⟨⟨b,a⟩,e.symm,l⟩
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.swap h'))
  rw [two_mul]
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) card_image_le)

theorem second_moment (n L : ℕ) :
    (ordered n (shifts L)).card = ∑ v ∈ values n L, counts n L v ^ 2 := by
  let f := fun a : ℕ × ℕ => reflected n a.1
  have maps : Set.MapsTo f (↑(ordered n (shifts L))) (↑(values n L)) := by
    intro a ha
    exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp ha).1).1
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro v _
  let s := (shifts L).filter (fun k => reflected n k = v)
  have e : ((ordered n (shifts L)).filter (fun a => f a = v)) = s ×ˢ s := by
    ext ⟨i,j⟩
    simp only [ordered, f, s, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨a,d⟩,b,c.symm.trans d⟩,
      fun ⟨⟨a,d⟩,b,c⟩ => ⟨⟨⟨a,b⟩,d.trans c.symm⟩,d⟩⟩
  rw [e, card_product, pow_two]
  rfl

theorem Window.many_pairs (h : Window n L R) :
    n ≤ 308 * (pairs n (shifts L)).card := by
  have c := sum_mul_sq_le_sq_mul_sq (values n L) (fun _ => (1:ℕ)) (counts n L)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, count_sum,
    ← second_moment] at c
  have bound : L*R ≤ 74*(ordered n (shifts L)).card := by
    apply Nat.le_of_mul_le_mul_left _ h.pos.1
    calc
      _ = L^2*R := by ring
      _ ≤ ((values n L).card*(ordered n (shifts L)).card)*R := Nat.mul_le_mul_right _ c
      _ = ((values n L).card*R)*(ordered n (shifts L)).card := by ring
      _ ≤ (74*L)*(ordered n (shifts L)).card := Nat.mul_le_mul_right _ h.few_values
      _ = _ := by ring
  have diag := diagonal n (shifts L)
  rw [card_shifts] at diag
  have big := Nat.mul_le_mul_left L h.size
  have high := h.high
  rw [mul_assoc] at high
  omega

#print axioms Reflected.Window.many_pairs

end Reflected
