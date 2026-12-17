import OMAReductions.R_oeis_a151750_R1

namespace DigitGaps

def Small (b n : ℕ) := ∀ d ∈ Nat.digits b n, 2*d < b

theorem suffix {b n : ℕ} (hb : 2 ≤ b) (h : Small b n) (e : ℕ) :
    2 * (n % b^e) < b^e := by
  induction e generalizing n with
  | zero => simp [Nat.mod_one]
  | succ e ih =>
    by_cases hn : n = 0
    · subst n
      simp only [Nat.zero_mod, mul_zero]
      positivity
    unfold Small at h
    rw [Nat.digits_eq_cons_digits_div hb hn, List.forall_mem_cons] at h
    have low := h.1
    have high := Nat.mul_le_mul_left b (ih h.2)
    rw [pow_succ', Nat.mod_mul]
    nlinarith

theorem skip {x n q : ℕ} (le : x ≤ n) (bad : q ≤ 2*(x%q)) (ok : 2*(n%q) < q) :
    x + (q - x%q) ≤ n := by
  by_contra! h
  have eq : n%q = x%q + (n-x) := by
    rw [← Nat.mod_eq_of_lt (show x%q + (n-x) < q by omega),
        Nat.mod_add_mod, Nat.add_sub_of_le le]
  omega

def base (c : ℕ) := match c%4 with
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | _ => 11

def jump (x c : ℕ) : ℕ :=
  let q := base c ^ (c/4)
  if q ≤ 2*(x%q) then x + (q - x%q) else x

def block : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k+1, bits, x => block k (bits / 262144) (jump x (bits % 262144))

def replay (x : ℕ) (rows : List ℕ) := rows.foldl (fun y bits => block 64 bits y) x

theorem sound {n x : ℕ} (h3 : Small 3 n) (h5 : Small 5 n) (h7 : Small 7 n)
    (h11 : Small 11 n) (le : x ≤ n) (rows : List ℕ) : replay x rows ≤ n := by
  have step (y c : ℕ) (hy : y ≤ n) : jump y c ≤ n := by
    have ok : 2*(n % base c ^ (c/4)) < base c ^ (c/4) := by
      unfold base
      split
      · exact suffix (by decide) h3 _
      · exact suffix (by decide) h5 _
      · exact suffix (by decide) h7 _
      · exact suffix (by decide) h11 _
    unfold jump
    dsimp only
    split
    · exact skip hy (by assumption) ok
    · exact hy
  have batch (k bits y : ℕ) (hy : y ≤ n) : block k bits y ≤ n := by
    induction k generalizing bits y with
    | zero => exact hy
    | succ k ih => exact ih _ _ (step _ _ hy)
  unfold replay
  induction rows generalizing x with
  | nil => exact le
  | cons bits rest ih => exact ih (batch 64 bits x le)

end DigitGaps
