import SortedTiles

namespace OMA.S_oeis_a383586.SortedTiles

theorem liveRow {a b : State} (h : pour a b) :
    (b ∘ Tuple.sort b) 0 ≤ 2 * a 0 ∧ ∃ i, Even ((b ∘ Tuple.sort b) i) := by
  have sm := Tuple.monotone_sort b
  have small : (b ∘ Tuple.sort b) 0 ≤ b 0 := by
    have q := sm (Fin.zero_le ((Tuple.sort b).symm 0))
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using q
  obtain ⟨i, j, ne, _, hb⟩ := h
  constructor
  · have dec : b 0 ≤ 2 * a 0 := by
      rw [hb]
      simp only [Function.update_apply]
      split_ifs <;> subst_vars <;> omega
    omega
  · refine ⟨(Tuple.sort b).symm i, ?_⟩
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hb, Function.update_of_ne ne, Function.update_self]
    exact even_two_mul _

/-- At sweep position x all remaining reads have first tile index at most
2*x+1. The doubled vessel also prevents an all-odd successor. -/
theorem live {a b : State} {x : ℕ} (limit : a 0 / 128 ≤ x) (h : pour a b) :
    (b ∘ Tuple.sort b) 0 / 128 ≤ 2*x+1 ∧ ∃ i, Even ((b ∘ Tuple.sort b) i) := by
  obtain ⟨le, he⟩ := liveRow h
  exact ⟨by omega, he⟩

/-- Within each fixed (a,b) row, store all c unless a and b are odd.
In the latter case c runs from b+1 in steps of two. -/
def rowIndex (a b c : ℕ) :=
  if a % 2 = 1 ∧ b % 2 = 1 then (c-b)/2 else c-b

def rowLength (S a b : ℕ) :=
  let n := (S-a-b)/2-b+1
  if a % 2 = 1 ∧ b % 2 = 1 then n/2 else n

def decode (a b i : ℕ) :=
  if a % 2 = 1 ∧ b % 2 = 1 then b+2*i+1 else b+i

theorem pack {S a b c : ℕ} (lo : b ≤ c) (hi : a+b+2*c ≤ S)
    (keep : a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0) :
    rowIndex a b c < rowLength S a b ∧ decode a b (rowIndex a b c) = c := by
  simp only [rowIndex, rowLength, decode]
  split_ifs <;> omega

theorem unpack {S a b i : ℕ} (rowOK : a+3*b ≤ S) (hi : i < rowLength S a b) :
    b ≤ decode a b i ∧ a+b+2*decode a b i ≤ S ∧
    (a % 2 = 0 ∨ b % 2 = 0 ∨ decode a b i % 2 = 0) ∧
    rowIndex a b (decode a b i) = i := by
  simp only [rowIndex, rowLength, decode] at *
  split_ifs at * <;> omega

/-- Thus one of eight parity classes in the first three coordinates can
be dropped for even totals. The final output must still check all classes. -/
theorem parity {a : State} (ht : Even (total a)) (he : ∃ i, Even (a i)) :
    a 0 % 2 = 0 ∨ a 1 % 2 = 0 ∨ a 2 % 2 = 0 := by
  rw [OMA.R_oeis_a383586_R1.total_eq, Nat.even_iff] at ht
  obtain ⟨i, hi⟩ := he
  rw [Nat.even_iff] at hi
  fin_cases i <;> simp at hi <;> omega

/-- A partial table suffices for all unfinished tiles. No promise about
evicted entries or the missing parity class is required. -/
theorem readSweep {x d : ℕ} (a : State) (limit : a 0 / 128 ≤ x)
    (ht : Even (total a)) (table : State → Bool)
    (correct : ∀ c, total c = total a → Monotone c → c 0 / 128 ≤ 2*x+1 →
      (c 0 % 2 = 0 ∨ c 1 % 2 = 0 ∨ c 2 % 2 = 0) →
      (table c = true ↔ canEmptyWithin d c)) :
    canEmptyWithin (d+1) a ↔ hasZero a ∨
      ∃ b, pour a b ∧ table (b ∘ Tuple.sort b) = true := by
  rw [step]
  apply or_congr_right
  apply exists_congr
  intro b
  apply and_congr_right
  intro hp
  obtain ⟨hl, he⟩ := live limit hp
  have sum : total (b ∘ Tuple.sort b) = total a := by
    calc
      _ = total b := Equiv.sum_comp (Tuple.sort b) b
      _ = _ := by
        obtain ⟨i, j, ne, le, rfl⟩ := hp
        rw [OMA.R_oeis_a383586_R1.total_eq, OMA.R_oeis_a383586_R1.total_eq]
        fin_cases i <;> fin_cases j <;> simp_all [Function.update_apply] <;> omega
  exact (correct _ sum (Tuple.monotone_sort b) hl (parity (sum.symm ▸ ht) he)).symm

/-- Number of y positions with given first and third tile indices. -/
def span (S x z : ℕ) := min (z+1) (S / 128 + 1 - x - 2*z) - x

theorem enumerate (S x y z : ℕ) :
    valid S x y z ↔ x < S / 512 + 1 ∧ z < S / 256 + 1 ∧
      x ≤ y ∧ y - x < span S x z := by
  unfold valid span
  omega

def slices (S : ℕ) :=
  (List.range (S / 512 + 1)).map fun x =>
    ((List.range (S / 256 + 1)).map (span S x)).sum

def resident (c : List ℕ) (x : ℕ) :=
  (c.take (2*x+2)).sum + (c.drop x).sum

def peak (S : ℕ) :=
  let c := slices S
  ((List.range c.length).map (resident c)).foldl max 0

set_option maxHeartbeats 4000000 in
theorem peaks : peak 2876 = 225 ∧ peak 6880 = 1944 ∧ peak 17496 = 26321 := by
  decide +kernel

end OMA.S_oeis_a383586.SortedTiles

#print axioms OMA.S_oeis_a383586.SortedTiles.live
#print axioms OMA.S_oeis_a383586.SortedTiles.parity
#print axioms OMA.S_oeis_a383586.SortedTiles.enumerate
#print axioms OMA.S_oeis_a383586.SortedTiles.peaks
#print axioms OMA.S_oeis_a383586.SortedTiles.readSweep
#print axioms OMA.S_oeis_a383586.SortedTiles.liveRow
#print axioms OMA.S_oeis_a383586.SortedTiles.pack
#print axioms OMA.S_oeis_a383586.SortedTiles.unpack
