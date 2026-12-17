import Compatible

namespace Delacorte.Compatible

/-- Row zero occupies the low bit. A set bit marks a seat conflict. -/
def conflicts (used : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => (conflicts used rs <<< 1) ||| (if r.1 &&& used = 0 then 0 else 1)

theorem union (a b : ℕ) (rows : List Row) :
    conflicts (a ||| b) rows = conflicts a rows ||| conflicts b rows := by
  induction rows with
  | nil => simp [conflicts]
  | cons r rs ih =>
    simp only [conflicts, ih, Nat.shiftLeft_or_distrib, Nat.and_or_distrib_left,
      Nat.or_eq_zero_iff]
    rw [Nat.or_assoc, Nat.or_assoc]
    by_cases ha : r.1 &&& a = 0 <;> by_cases hb : r.1 &&& b = 0 <;>
      simp [ha, hb, Nat.or_comm, Nat.or_left_comm]

/-- Precompute one table at each shift. Only the low byte of each
successive quotient is used as a table index. -/
def table (rows : List Row) (shift byte : ℕ) := conflicts (byte <<< shift) rows

/-- Doubling a table for j low bits appends a copy ORed with the
conflict mask of the next seat, as in compatible_cost. -/
theorem extend_table (rows : List Row) (shift byte j : ℕ) (lo : byte < 2^j) :
    table rows shift (byte + 2^j) =
      table rows shift byte ||| conflicts (2^(shift+j)) rows := by
  rw [table, table, ← Nat.or_two_pow_eq_add_of_lt lo, Nat.shiftLeft_or_distrib,
      union, Nat.shiftLeft_eq (2^j), mul_comm, ← pow_add]

def lookup (tab : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, shift, u => lookup tab k (shift+8) (u/256) ||| tab shift (u%256)

theorem lookup_eq (rows : List Row) (k shift u : ℕ) (fit : u < 256^k) :
    lookup (table rows) k shift u = conflicts (u <<< shift) rows := by
  induction k generalizing shift u with
  | zero =>
    have : u = 0 := by simpa using fit
    subst u
    simp only [lookup, Nat.zero_shiftLeft]
    clear fit
    induction rows with
    | nil => rfl
    | cons r rs ih => simp [conflicts, ← ih]
  | succ k ih =>
    have h : u/256 < 256^k := by rw [pow_succ] at fit; omega
    have split : ((u/256) <<< 8) ||| (u%256) = u := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : u%256 < 2^8),
        Nat.shiftLeft_eq, Nat.mul_comm]
      exact Nat.div_add_mod u 256
    rw [lookup, ih _ _ h, table, ← union, add_comm shift, Nat.shiftLeft_add,
      ← Nat.shiftLeft_or_distrib, split]

/-- Skip the blocked low bits and return the first remaining price. -/
def first (fallback : ℕ) : List Row → ℕ → ℕ
  | [], _ => fallback
  | r :: rs, bits =>
    if bits%2 = 0 then r.2 else first fallback rs (bits/2)

def Ordered (f : ℕ) (rs : List Row) :=
  rs.Pairwise (fun a b => a.2 ≤ b.2) ∧ ∀ r ∈ rs, r.2 ≤ f

theorem floor_bound (u f lo : ℕ) (rs : List Row) (hf : lo ≤ f)
    (hr : ∀ r ∈ rs, lo ≤ r.2) : lo ≤ bound u f rs := by
  induction rs with
  | nil => exact hf
  | cons r rs ih =>
    obtain ⟨m,c⟩ := r
    rw [List.forall_mem_cons] at hr
    rw [bound]
    split
    · exact le_min hr.1 (ih hr.2)
    · exact ih hr.2

theorem first_eq (u f : ℕ) (rows : List Row) (sorted : Ordered f rows) :
    first f rows (conflicts u rows) = bound u f rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨m,c⟩ := r
    rw [Ordered, List.pairwise_cons, List.forall_mem_cons] at sorted
    have h := ih ⟨sorted.1.2, sorted.2.2⟩
    rw [first, conflicts, bound, Nat.and_comm u]
    simp only [Nat.shiftLeft_eq, pow_one]
    split
    · simp [min_eq_left (floor_bound u f c rs sorted.2.1 sorted.1.1)]
    · rw [show conflicts u rs * 2 ||| 1 = conflicts u rs * 2 + 1 by
        simpa [Nat.shiftLeft_eq] using (Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2^1) (conflicts u rs)).symm]
      split
      · omega
      · rw [show (conflicts u rs * 2 + 1) / 2 = conflicts u rs by omega, h]

def price (bytes used : ℕ) (idx : Index) :=
  first idx.fallback idx.rows (lookup (table idx.rows) bytes 0 used)

theorem price_eq (bytes u : ℕ) (idx : Index) (fit : u < 256^bytes)
    (sorted : Ordered idx.fallback idx.rows) :
    price bytes u idx = bound u idx.fallback idx.rows := by
  rw [price, lookup_eq _ _ _ _ fit, Nat.shiftLeft_zero, first_eq _ _ _ sorted]

/-- At each join the byte-indexed pruning test preserves a feasible completion. -/
theorem bitmap_survives {ι : Type} [Fintype ι] (idx : ι → Index) (choice : ι → Row)
    (bytes used cheap loss penalty budget : ℕ)
    (fit : used < 256^bytes)
    (sorted : ∀ i, Ordered (idx i).fallback (idx i).rows)
    (cover : ∀ i, Covers (idx i) (choice i))
    (free : ∀ i, used &&& (choice i).1 = 0)
    (hle : cheap ≤ loss)
    (feasible : loss + (∑ i, (choice i).2) + penalty ≤ budget) :
    cheap + (∑ i, price bytes used (idx i)) ≤ budget := by
  have eq (i : ι) := price_eq bytes used (idx i) fit (sorted i)
  simp_rw [eq]
  exact survives idx choice used cheap loss penalty budget cover free hle feasible

-- Crossing the first byte excludes rows zero and one.
example : price 2 257 ⟨[(256, 2), (1, 5), (2, 8)], 10⟩ = 8 := by decide +kernel
example : price 2 259 ⟨[(256, 2), (1, 5), (2, 8)], 10⟩ = 10 := by decide +kernel

#print axioms extend_table
#print axioms bitmap_survives
end Delacorte.Compatible
