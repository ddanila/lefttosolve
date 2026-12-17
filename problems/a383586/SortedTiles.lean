import OMAReductions.R_oeis_a383586_R1

/- The side 128 follows @sashaMSU's VesselGrid in the merged endpoint proof.
   We store only tiles intersecting the sorted simplex. -/
namespace OMA.S_oeis_a383586.SortedTiles
def valid (S x y z : ℕ) : Prop :=
  x ≤ y ∧ y ≤ z ∧ x + y + 2*z ≤ S / 128

/-- For each z and y ≤ z the valid x indices form one initial segment. -/
def width (S y z : ℕ) := min (y+1) (S / 128 + 1 - y - 2*z)

theorem row (S x y z : ℕ) :
    valid S x y z ↔ z < S / 256 + 1 ∧ y < z+1 ∧ x < width S y z := by
  unfold valid width
  omega

def count (S : ℕ) : ℕ :=
  ((List.range (S / 256 + 1)).map fun z =>
    ((List.range (z+1)).map fun y => width S y z).sum).sum

set_option maxHeartbeats 1000000 in
theorem sizes : count 2876 = 136 ∧ count 6880 = 1350 ∧ count 17496 = 19464 := by
  decide +kernel

def inside (a : State) (x y z : ℕ) : Prop :=
  a 0 / 128 = x ∧ a 1 / 128 = y ∧ a 2 / 128 = z

theorem exactDomain (S x y z : ℕ) :
    valid S x y z ↔ ∃ a : State, total a = S ∧ Monotone a ∧ inside a x y z := by
  constructor
  · rintro ⟨h, k, b⟩
    refine ⟨![128*x, 128*y, 128*z, S - 128*(x+y+z)], ?_, ?_, ?_⟩
    · rw [OMA.R_oeis_a383586_R1.total_eq]
      simp
      omega
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · simp [inside]
  · rintro ⟨a, ht, hm, ha⟩
    have h := hm (show (0 : Fin 4) ≤ 1 by decide)
    have k := hm (show (1 : Fin 4) ≤ 2 by decide)
    have l := hm (show (2 : Fin 4) ≤ 3 by decide)
    rw [OMA.R_oeis_a383586_R1.total_eq] at ht
    unfold inside at ha
    unfold valid
    omega

/-- Bit address within one tile, with the first vessel varying fastest. -/
def offset (a : State) := a 0 % 128 + 128 * (a 1 % 128) + 16384 * (a 2 % 128)

theorem fits (a : State) : offset a < 2097152 := by
  unfold offset
  omega

theorem unique {a b : State} {x y z : ℕ} (ha : inside a x y z) (hb : inside b x y z)
    (ht : total a = total b) (ho : offset a = offset b) : a = b := by
  unfold inside at ha hb
  unfold offset at ho
  rw [OMA.R_oeis_a383586_R1.total_eq, OMA.R_oeis_a383586_R1.total_eq] at ht
  have h0 : a 0 % 128 = b 0 % 128 := by omega
  have h1 : a 1 % 128 = b 1 % 128 := by omega
  have h2 : a 2 % 128 = b 2 % 128 := by omega
  funext i
  fin_cases i <;> simp <;> omega

/-- After a pour the lookup may always use the sorted successor. -/
theorem step (d : ℕ) (a : State) :
    canEmptyWithin (d+1) a ↔ hasZero a ∨
      ∃ b, pour a b ∧ canEmptyWithin d (b ∘ Tuple.sort b) := by
  rw [canEmptyWithin]
  apply or_congr_right
  apply exists_congr
  intro b
  refine and_congr Iff.rfl  ⟨OMA.R_oeis_a383586_R1.perm_ce d b (Tuple.sort b), ?_⟩
  intro h
  have := OMA.R_oeis_a383586_R1.perm_ce d _ (Tuple.sort b)⁻¹ h
  simpa [Function.comp_assoc] using this

theorem upper (S d : ℕ)
    (check : ∀ x y z, valid S x y z → ∀ a : State, total a = S →
      Monotone a → inside a x y z → canEmptyWithin d a) : diameterAtMost S d := by
  intro a ha
  have hm := Tuple.monotone_sort a
  have ht : total (a ∘ Tuple.sort a) = S := by
    rw [← ha]
    exact Equiv.sum_comp (Tuple.sort a) a
  let b := a ∘ Tuple.sort a
  have hi : inside b (b 0 / 128) (b 1 / 128) (b 2 / 128) := ⟨rfl, rfl, rfl⟩
  have hv := (exactDomain _ _ _ _).mpr ⟨_, ht, hm, hi⟩
  have key := check _ _ _ hv _ ht hm hi
  have := OMA.R_oeis_a383586_R1.perm_ce d _ (Tuple.sort a)⁻¹ key
  simpa [Function.comp_assoc] using this

end OMA.S_oeis_a383586.SortedTiles
#print axioms OMA.S_oeis_a383586.SortedTiles.upper
#print axioms OMA.S_oeis_a383586.SortedTiles.unique
#print axioms OMA.S_oeis_a383586.SortedTiles.step
#print axioms OMA.S_oeis_a383586.SortedTiles.sizes
#print axioms OMA.S_oeis_a383586.SortedTiles.row
