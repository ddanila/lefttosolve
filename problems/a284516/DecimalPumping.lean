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


/-- Contexts store newest digits first, with at most `window` entries. -/
def suffixStep (window : ℕ) (valid : List ℕ → ℕ → Bool)
    (context : List ℕ) (digit : ℕ) : Option (List ℕ) :=
  if valid context digit then some ((digit :: context).take window) else none

private theorem truncate_append (window : ℕ) (front prior : List ℕ) :
    (front ++ prior.take window).take window = (front ++ prior).take window := by
  simp only [List.take_append, List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]

theorem suffix_destination (window : ℕ) (valid : List ℕ → ℕ → Bool)
    (word before after : List ℕ) (fits : before.length ≤ window)
    (accepted : run (suffixStep window valid) before word = some after) :
    after = (word.reverse ++ before).take window := by
  induction word generalizing before after with
  | nil =>
    simp [run] at accepted
    simp [← accepted, List.take_of_length_le fits]
  | cons digit rest ih =>
    cases permitted : valid before digit with
    | false => simp [run, suffixStep, permitted] at accepted
    | true =>
      simp only [run, suffixStep, permitted, if_true, Option.bind_some] at accepted
      rw [ih _ _ (by simp) accepted, truncate_append]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- A word at least as long as the window fixes the destination
independently of the preceding context, provided it is accepted. -/
theorem long_suffix_destination (window : ℕ) (valid : List ℕ → ℕ → Bool)
    (word before after : List ℕ) (fits : before.length ≤ window)
    (long : window ≤ word.length)
    (accepted : run (suffixStep window valid) before word = some after) :
    after = word.reverse.take window := by
  rw [suffix_destination window valid word before after fits accepted]
  exact List.take_append_of_le_length (by simpa using long)

theorem infinitelyMany_fixed_destinations (window : ℕ) (valid : List ℕ → ℕ → Bool)
    (source destination : List ℕ) (sourceFits : source.length ≤ window)
    (first : ℕ) (loopTail tail : List ℕ)
    (nonzero : first ≠ 0) (loopBound : ∀ digit ∈ first :: loopTail, digit < 10)
    (tailBound : ∀ digit ∈ tail, digit < 10)
    (returns : run (suffixStep window valid) source (first :: loopTail) = some source)
    (reaches : run (suffixStep window valid) source tail = some destination) :
    { value | run (suffixStep window valid) source (Nat.digits 10 value).reverse =
        some destination ∧
      ∀ before after, before.length ≤ window →
        run (suffixStep window valid) before (Nat.digits 10 value).reverse = some after →
        after = destination }.Infinite := by
  apply (infinitelyMany_long_terms (suffixStep window valid) source destination first
    loopTail tail nonzero loopBound tailBound returns reaches window).mono
  intro value member
  obtain ⟨long, accepted⟩ := member
  refine ⟨accepted, ?_⟩
  intro before after fits moved
  have reversed : window ≤ (Nat.digits 10 value).reverse.length := by simpa using long
  exact (long_suffix_destination window valid _ before after fits reversed moved).trans
    (long_suffix_destination window valid _ source destination sourceFits reversed accepted).symm

end DecimalPumping
