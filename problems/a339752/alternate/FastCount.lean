import Rival

namespace A339752Rival

open OMA.S_oeis_a339752

private theorem blockCount_mono (w : ℕ) :
    Monotone (fun u : ℕ => u / (10 * w) * w + min w (u % (10 * w))) := by
  intro x y hxy
  dsimp only
  have hd := Nat.div_le_div_right (c := 10 * w) hxy
  rcases lt_or_eq_of_le hd with hlt | heq
  · calc
      _ ≤ (x / (10 * w) + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ y / (10 * w) * w := Nat.mul_le_mul_right w hlt
      _ ≤ _ := Nat.le_add_right _ _
  · have hx := Nat.mod_add_div x (10 * w)
    have hy := Nat.mod_add_div y (10 * w)
    rw [heq] at hx
    have hrem : x % (10 * w) ≤ y % (10 * w) := by omega
    rw [heq]
    exact Nat.add_le_add_left (min_le_min_left _ hrem) _

theorem placeCount_mono (d w : ℕ) : Monotone (placeCount d w) := by
  intro x y hxy
  exact blockCount_mono w (Nat.sub_le_sub_right (Nat.succ_le_succ hxy) _)

theorem digitTotal_mono (d : ℕ) : Monotone (digitTotal d) := by
  intro x y hxy
  unfold digitTotal
  calc
    _ ≤ ∑ j ∈ Finset.range (Nat.log 10 x + 1), placeCount d (10 ^ j) y :=
      Finset.sum_le_sum fun _ _ => placeCount_mono _ _ hxy
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (Nat.log_mono_right hxy)))

private theorem placeCount_lower (d w n : ℕ) (hd : d < 10) (hw : 0 < w) :
    n ≤ 10 * placeCount d w n + 20 * w := by
  let a := if d = 0 then 10 else d
  let u := n + 1 - a * w
  have ha : a ≤ 10 := by unfold a; split <;> omega
  have haw : a * w ≤ 10 * w := Nat.mul_le_mul_right _ ha
  have hstart : n ≤ u + 10 * w := by dsimp [u]; omega
  have hdiv := Nat.mod_add_div u (10 * w)
  have hmod := Nat.mod_lt u (by omega : 0 < 10 * w)
  rw [show 10 * w * (u / (10 * w)) = 10 * (u / (10 * w) * w) by ring] at hdiv
  change n ≤ 10 * (u / (10 * w) * w + min w (u % (10 * w))) + 20 * w
  omega

theorem digitTotal_tail (d n : ℕ) (hd : d < 10) (hn : 20000000000000 ≤ n) :
    n + 1 ≤ digitTotal d n := by
  have hlog : 13 ≤ Nat.log 10 n + 1 := by
    have hh := Nat.log_mono_right (show 20000000000000 ≤ n from hn) (b := 10)
    change 13 ≤ Nat.log 10 n at hh
    omega
  have hsum := Finset.sum_le_sum (s := Finset.range 13)
    (fun j _ => placeCount_lower d (10 ^ j) n hd (by positivity))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hpartial : (∑ j ∈ Finset.range 13, placeCount d (10 ^ j) n) ≤ digitTotal d n :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hlog)
  have hweights : (∑ j ∈ Finset.range 13, (10 : ℕ) ^ j) = 1111111111111 := by decide
  rw [hweights] at hsum
  omega

/-- The same positional sum with an accumulator that reduces directly in the kernel. -/
def sumPlaces (d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumPlaces d n k + placeCount d (10 ^ k) n

private theorem sumPlaces_eq (d n k : ℕ) :
    sumPlaces d n k = ∑ j ∈ Finset.range k, placeCount d (10 ^ j) n := by
  induction k with
  | zero => simp [sumPlaces]
  | succ k ih => rw [sumPlaces, ih, Finset.sum_range_succ]

def fastTotal (d n : ℕ) : ℕ := sumPlaces d n (Nat.log 10 n + 1)

theorem fastTotal_eq (d n : ℕ) : fastTotal d n = digitTotal d n :=
  sumPlaces_eq d n _

end A339752Rival
