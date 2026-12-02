import Mathlib

namespace DecimalPumping

variable {Context : Type}

def run (step : Context → ℕ → Option Context) (source : Context) :
    List ℕ → Option Context
  | [] => some source
  | digit :: tail => (step source digit).bind (fun next => run step next tail)

theorem run_append (step : Context → ℕ → Option Context) (source : Context)
    (left right : List ℕ) :
    run step source (left ++ right) =
      (run step source left).bind (fun next => run step next right) := by
  induction left generalizing source with
  | nil => rfl
  | cons digit rest ih =>
    cases h : step source digit <;> simp [run, h, ih]

def pump (loop tail : List ℕ) : ℕ → List ℕ
  | 0 => tail
  | k + 1 => loop ++ pump loop tail k

theorem run_pump (step : Context → ℕ → Option Context) (source destination : Context)
    (loop tail : List ℕ) (returns : run step source loop = some source)
    (reaches : run step source tail = some destination) (k : ℕ) :
    run step source (pump loop tail k) = some destination := by
  induction k with
  | zero => exact reaches
  | succ k ih => simp [pump, run_append, returns, ih]

theorem length_pump (loop tail : List ℕ) (k : ℕ) :
    (pump loop tail k).length = k * loop.length + tail.length := by
  induction k with
  | zero => simp [pump]
  | succ k ih => simp [pump, ih, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]

def encode (word : List ℕ) : ℕ := Nat.ofDigits 10 word.reverse

theorem decimal_encode (first : ℕ) (rest : List ℕ) (nonzero : first ≠ 0)
    (bounded : ∀ digit ∈ first :: rest, digit < 10) :
    (Nat.digits 10 (encode (first :: rest))).reverse = first :: rest := by
  unfold encode
  rw [Nat.digits_ofDigits 10 (by decide)]
  · simp
  · intro digit member
    exact bounded digit (by simpa [or_comm] using member)
  · intro _
    simpa using nonzero

theorem pump_digits (first : ℕ) (loopTail tail : List ℕ) (nonzero : first ≠ 0)
    (loopBound : ∀ digit ∈ first :: loopTail, digit < 10)
    (tailBound : ∀ digit ∈ tail, digit < 10) (k : ℕ) :
    (Nat.digits 10 (encode (pump (first :: loopTail) tail (k + 1)))).reverse =
      pump (first :: loopTail) tail (k + 1) := by
  have bounded (j : ℕ) : ∀ digit ∈ pump (first :: loopTail) tail j, digit < 10 := by
    induction j with
    | zero => exact tailBound
    | succ j ih =>
      intro digit member
      rcases List.mem_append.mp (show digit ∈ (first :: loopTail) ++
          pump (first :: loopTail) tail j from member) with inLoop | inTail
      · exact loopBound _ inLoop
      · exact ih _ inTail
  exact decimal_encode first _ nonzero (bounded (k + 1))

theorem pump_values_injective (first : ℕ) (loopTail tail : List ℕ) (nonzero : first ≠ 0)
    (loopBound : ∀ digit ∈ first :: loopTail, digit < 10)
    (tailBound : ∀ digit ∈ tail, digit < 10) :
    Function.Injective (fun k : ℕ => encode (pump (first :: loopTail) tail (k + 1))) := by
  intro i j equal
  have words := congrArg (fun x => (Nat.digits 10 x).reverse) equal
  rw [pump_digits first loopTail tail nonzero loopBound tailBound,
    pump_digits first loopTail tail nonzero loopBound tailBound] at words
  have lengths := congrArg List.length words
  rw [length_pump, length_pump] at lengths
  exact Nat.succ.inj (Nat.mul_right_cancel (by simp) (Nat.add_right_cancel lengths))

/-- Pumping a nonzero-leading loop gives infinitely many decimal values of
at least the specified length, all with the same destination. -/
theorem infinitelyMany_long_terms (step : Context → ℕ → Option Context)
    (source destination : Context) (first : ℕ) (loopTail tail : List ℕ)
    (nonzero : first ≠ 0) (loopBound : ∀ digit ∈ first :: loopTail, digit < 10)
    (tailBound : ∀ digit ∈ tail, digit < 10)
    (returns : run step source (first :: loopTail) = some source)
    (reaches : run step source tail = some destination) (minLength : ℕ) :
    { value | minLength ≤ (Nat.digits 10 value).length ∧
      run step source (Nat.digits 10 value).reverse = some destination }.Infinite := by
  let value (k : ℕ) := encode (pump (first :: loopTail) tail (k + minLength + 1))
  have distinct : Function.Injective value := by
    intro i j equal
    exact Nat.add_right_cancel (pump_values_injective first loopTail tail nonzero
      loopBound tailBound equal)
  apply (Set.infinite_range_of_injective distinct).mono
  rintro _ ⟨index, rfl⟩
  have digits := pump_digits first loopTail tail nonzero loopBound tailBound (index + minLength)
  change minLength ≤ (Nat.digits 10 (value index)).length ∧
    run step source (Nat.digits 10 (value index)).reverse = some destination
  constructor
  · have lengths := congrArg List.length digits
    simp only [List.length_reverse, length_pump] at lengths
    rw [show (Nat.digits 10 (value index)).length = _ from lengths]
    exact (show minLength ≤ index + minLength + 1 by omega).trans
      ((Nat.le_mul_of_pos_right _ (by simp)).trans (Nat.le_add_right _ _))
  · rw [show (Nat.digits 10 (value index)).reverse = _ from digits]
    exact run_pump step source destination (first :: loopTail) tail returns reaches _

end DecimalPumping
