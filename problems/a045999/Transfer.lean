import RunLengths
import Epochs

/-! Transfer the coefficient-stream operators to four literal word steps. -/

namespace BinaryRunLengths

open Epochs

def coefficient (sites : List Bool) (i : Nat) : Bool := sites[i]?.getD false

structure Represents (s : EdgeState) (f : Signal) : Prop where
  bit : s.bit = true
  size : 3 ≤ s.rest.length
  paired : ∀ i : Nat, coefficient s.sitesWithGhost (2*i) = f i ∧
    coefficient s.sitesWithGhost (2*i+1) = f i
  negative : ∀ i < 0, f i = false

theorem difference_length (sites : List Bool) :
    (difference sites).length = sites.length := by
  induction sites with
  | nil => rfl
  | cons b bs ih => simp [difference, ih]

theorem fourDifferences_length (sites : List Bool) :
    (fourDifferences sites).length = sites.length := by
  simp [fourDifferences, difference_length]

theorem grow_negative (f : Signal) (hn : ∀ i < 0, f i = false) (h0 : f 0 = true)
    (i : Int) (hi : i < 0) : grow f i = false := by
  by_cases he : i = -1
  · subst i
    change ((f (-2) ^^ f 0) ^^ true) = false
    rw [hn (-2) (by decide), h0]
    rfl
  · have hh : ¬ (i = -1 ∨ i = 0) := by omega
    simp [grow, advancing, twoShifts, add, shift, forcing, hh,
      hn (i-1) (by omega), hn (i+1) (by omega)]

theorem pause_negative (f : Signal) (hn : ∀ i < 0, f i = false)
    (h0 : f 0 = false) (h1 : f 1 = false) (i : Int) (hi : i < 0) :
    pausing f i = false := by
  change (f (i-0) ^^ f (i-(-2))) = false
  rw [Int.sub_zero, hn i hi]
  have casesI : i + 2 < 0 ∨ i + 2 = 0 ∨ i + 2 = 1 := by omega
  have eq : i - (-2) = i+2 := by omega
  rw [eq]
  rcases casesI with h | h | h
  · rw [hn _ h]; rfl
  · rw [h, h0]; rfl
  · rw [h, h1]; rfl

private theorem oldCoefficients {s : EdgeState} {f : Signal} (rep : Represents s f)
    (i : Nat) (offset : Nat) (ho : offset = 0 ∨ offset = 1) :
    coefficient (fourDifferences s.sitesWithGhost) (2*i+offset) =
      (f i ^^ f (i+2)) := by
  unfold coefficient
  rw [fourDifferences_getD, show 2*i+offset+4 = 2*(i+2)+offset by omega]
  rcases ho with rfl | rfl
  · change (coefficient s.sitesWithGhost (2*i) ^^
      coefficient s.sitesWithGhost (2*(i+2))) = _
    rw [(rep.paired i).1, (rep.paired (i+2)).1]
    congr 2 <;> omega
  · change (coefficient s.sitesWithGhost (2*i+1) ^^
      coefficient s.sitesWithGhost (2*(i+2)+1)) = _
    rw [(rep.paired i).2, (rep.paired (i+2)).2]
    congr 2 <;> omega

theorem transfer_pause {s : EdgeState} {f : Signal} (rep : Represents s f)
    (h0 : f 0 = false) (h1 : f 1 = false) :
    Represents (fourSteps s) (pausing f) ∧ (fourSteps s).rest.length = s.rest.length := by
  obtain ⟨bit, first, rest⟩ := s
  have bitIsTrue := rep.bit
  change bit = true at bitIsTrue
  subst bit
  obtain _ | ⟨b, rest⟩ := rest
  · have size := rep.size; simp at size
  obtain _ | ⟨c, rest⟩ := rest
  · have size := rep.size; simp at size
  obtain _ | ⟨d, rest⟩ := rest
  · have size := rep.size; simp at size
  have ⟨ha, hb⟩ := rep.paired 0
  have ⟨hc, hd⟩ := rep.paired 1
  simp [coefficient, EdgeState.sitesWithGhost, h0, h1] at ha hb hc hd
  subst first; subst b; subst c; subst d
  have block := pause_block rest
  dsimp only at block
  have width : (fourSteps { bit := true, first := false, rest := false :: false :: false :: rest }).rest.length =
      rest.length + 3 := by
    have lengthEq := congrArg List.length block
    simp only [fourDifferences_length, EdgeState.sitesWithGhost, List.length_cons,
      List.length_append, List.length_nil] at lengthEq
    omega
  refine ⟨⟨rfl, by omega, ?_, pause_negative f rep.negative h0 h1⟩, width⟩
  · intro i
    rw [block]
    exact ⟨oldCoefficients rep i 0 (Or.inl rfl), oldCoefficients rep i 1 (Or.inr rfl)⟩

private theorem grow_at_zero (f : Signal) (hn : ∀ i < 0, f i = false) :
    grow f 0 = !f 1 := by
  change ((f (-1) ^^ f 1) ^^ true) = !f 1
  rw [hn (-1) (by decide)]
  cases f 1 <;> rfl

private theorem grow_at_succ (f : Signal) (i : Nat) :
    grow f (↑(i+1) : Int) = (f i ^^ f (i+2)) := by
  have a : (↑(i+1) : Int)-1 = i := by omega
  have b : (↑(i+1) : Int)-(-1) = (↑i : Int)+2 := by omega
  have c : ¬ ((↑(i+1) : Int) = -1 ∨ (↑(i+1) : Int) = 0) := by omega
  simp only [grow, advancing, twoShifts, add, shift, forcing, a, b, c,
    decide_false, Bool.xor_false]

theorem transfer_grow {s : EdgeState} {f : Signal} (rep : Represents s f)
    (h0 : f 0 = true) :
    Represents (fourSteps s) (grow f) ∧ (fourSteps s).rest.length = s.rest.length + 2 := by
  obtain ⟨bit, first, rest⟩ := s
  have bitIsTrue := rep.bit
  change bit = true at bitIsTrue
  subst bit
  obtain _ | ⟨b, rest⟩ := rest
  · have size := rep.size; simp at size
  obtain _ | ⟨c, rest⟩ := rest
  · have size := rep.size; simp at size
  obtain _ | ⟨d, rest⟩ := rest
  · have size := rep.size; simp at size
  have ⟨ha, hb⟩ := rep.paired 0
  have ⟨hc, hd⟩ := rep.paired 1
  simp [coefficient, EdgeState.sitesWithGhost, h0] at ha hb hc hd
  subst first; subst b
  have block := grow_block c d rest
  dsimp only at block
  have width : (fourSteps { bit := true, first := true, rest := true :: c :: d :: rest }).rest.length =
      rest.length + 3 + 2 := by
    have lengthEq := congrArg List.length block
    simp only [fourDifferences_length, EdgeState.sitesWithGhost, List.length_cons,
      List.length_append, List.length_nil] at lengthEq
    omega
  refine ⟨⟨rfl, by omega, ?_, grow_negative f rep.negative h0⟩, width⟩
  · intro i
    rw [block]
    cases i with
    | zero =>
      change (!c) = grow f 0 ∧ (!d) = grow f 0
      rw [grow_at_zero f rep.negative]
      exact ⟨congrArg Bool.not hc, congrArg Bool.not hd⟩
    | succ i =>
      rw [grow_at_succ]
      rw [show 2*(i+1) = 2*i+2 by omega]
      exact ⟨oldCoefficients rep i 0 (Or.inl rfl), oldCoefficients rep i 1 (Or.inr rfl)⟩

theorem growth_prefix {s : EdgeState} {h : Nat} (rep : Represents s (initial h))
    (v : Nat) (hv : v ≤ 3*h) :
    Represents (steps fourSteps v s) (steps grow v (initial h)) ∧
      (steps fourSteps v s).rest.length = s.rest.length + 2*v := by
  induction v with
  | zero => exact ⟨rep, by simp [steps]⟩
  | succ v ih =>
    have previous := ih (by omega)
    have next := transfer_grow previous.1 (growing_top h v (by omega))
    exact ⟨next.1, by simp only [steps]; rw [next.2, previous.2]; omega⟩

theorem pause_prefix {s : EdgeState} {h : Nat} (rep : Represents s (afterGrowth h))
    (v : Nat) (hv : v ≤ h) :
    Represents (steps fourSteps v s) (steps pausing v (afterGrowth h)) ∧
      (steps fourSteps v s).rest.length = s.rest.length := by
  induction v with
  | zero => exact ⟨rep, rfl⟩
  | succ v ih =>
    have previous := ih (by omega)
    have next := transfer_pause previous.1
      (pausing_top h v (by omega) 0 (by decide))
      (pausing_top h v (by omega) 1 (by decide))
    exact ⟨next.1, by simp only [steps]; rw [next.2, previous.2]⟩

theorem transfer_epoch {s : EdgeState} (j : Nat) (rep : Represents s (initial (2^j))) :
    Represents (steps fourSteps (4 * 2^j) s) (initial (2^(j+1))) ∧
      (steps fourSteps (4 * 2^j) s).rest.length = s.rest.length + 6 * 2^j := by
  have growth := growth_prefix rep (3 * 2^j) (by omega)
  have pauseStart := growth.1
  rw [epoch_after_growth] at pauseStart
  have pause := pause_prefix pauseStart (2^j) (by omega)
  rw [show 4 * 2^j = 3 * 2^j + 2^j by omega, steps_add]
  constructor
  · rw [← epoch_doubles, epoch_after_growth]
    exact pause.1
  · rw [pause.2, growth.2]
    omega

theorem fourSteps_edgeState (n : Nat) : fourSteps (edgeState n) = edgeState (n+4) := by
  rfl

theorem steps_four_edgeState (n v : Nat) :
    steps fourSteps v (edgeState n) = edgeState (n+4*v) := by
  induction v with
  | zero => simp [steps]
  | succ v ih =>
    simp only [steps, ih, fourSteps_edgeState]
    congr 1 <;> omega

theorem first_epoch : Represents (edgeState 11) (initial 1) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i
    by_cases h0 : i = 0
    · subst i; decide
    by_cases h1 : i = 1
    · subst i; decide
    by_cases h2 : i = 2
    · subst i; decide
    have hi : 3 ≤ i := by omega
    have hc : (edgeState 11).sitesWithGhost.length = 6 := by decide
    have hf : initial 1 i = false := by
      have m : ((i:Int)-3)%3 = (i:Int)%3 := by omega
      simp [initial, add, shift, fixed, m, show 3 ≤ (i:Int) by omega]
    simp only [coefficient, List.getElem?_eq_none (by omega : (edgeState 11).sitesWithGhost.length ≤ 2*i),
      List.getElem?_eq_none (by omega : (edgeState 11).sitesWithGhost.length ≤ 2*i+1),
      Option.getD_none, hf, and_self]
  · intro i hi
    simp [initial, add, shift, fixed, show ¬ 0 ≤ i by omega, show ¬ 3 ≤ i by omega]

theorem epoch_at_word (j : Nat) :
    Represents (edgeState (16 * 2^j - 5)) (initial (2^j)) ∧
      (edgeState (16 * 2^j - 5)).rest.length = 6 * 2^j - 2 := by
  induction j with
  | zero => exact ⟨first_epoch, by decide⟩
  | succ j ih =>
    have hp : 0 < 2^j := Nat.two_pow_pos j
    have next := transfer_epoch j ih.1
    rw [steps_four_edgeState, ih.2] at next
    rw [show 16 * 2^j - 5 + 4 * (4 * 2^j) = 16 * 2^(j+1) - 5 by
      rw [Nat.pow_succ]; omega] at next
    exact ⟨next.1, by rw [next.2, Nat.pow_succ]; omega⟩

theorem epoch_start_length (j : Nat) :
    (word (16 * 2^j - 4)).length = 12 * 2^j - 2 := by
  have hp : 0 < 2^j := Nat.two_pow_pos j
  rw [show 16 * 2^j - 4 = (16 * 2^j - 5) + 1 by omega,
    word_length_from_sites, (epoch_at_word j).2]
  omega

private theorem nextEdge_length (s : EdgeState) :
    (nextEdge s).rest.length = s.rest.length + if advances s.bit s.first then 1 else 0 := by
  unfold nextEdge
  split <;> simp [xorTail_length]

private theorem phase_width (s : EdgeState) (active : Bool)
    (a : advances s.bit s.first = active)
    (b : advances (nextEdge s).bit (nextEdge s).first = active)
    (c : advances (nextEdge (nextEdge s)).bit (nextEdge (nextEdge s)).first = false)
    (r : Nat) (hr : r < 4) :
    (steps nextEdge r s).rest.length =
      s.rest.length + if active then min r 2 else 0 := by
  have casesR : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases casesR with rfl | rfl | rfl | rfl <;> cases active <;>
    simp [steps, nextEdge_length, a, b, c]

private theorem phase_grow {s : EdgeState} {f : Signal} (rep : Represents s f)
    (h0 : f 0 = true) (r : Nat) (hr : r < 4) :
    (steps nextEdge r s).rest.length = s.rest.length + min r 2 := by
  obtain ⟨bit, first, rest⟩ := s
  have hb := rep.bit
  change bit = true at hb
  subst bit
  obtain _ | ⟨b, rest⟩ := rest
  · have size := rep.size; simp at size
  have ⟨hf, hs⟩ := rep.paired 0
  simp [coefficient, EdgeState.sitesWithGhost, h0] at hf hs
  subst first; subst b
  have schedule := grow_schedule rest
  dsimp only at schedule
  simp only [List.cons.injEq] at schedule
  simpa using phase_width _ true schedule.1 schedule.2.1 schedule.2.2.1 r hr

private theorem phase_pause {s : EdgeState} {f : Signal} (rep : Represents s f)
    (h0 : f 0 = false) (h1 : f 1 = false) (r : Nat) (hr : r < 4) :
    (steps nextEdge r s).rest.length = s.rest.length := by
  obtain ⟨bit, first, rest⟩ := s
  have hb := rep.bit
  change bit = true at hb
  subst bit
  obtain _ | ⟨b, rest⟩ := rest
  · have size := rep.size; simp at size
  obtain _ | ⟨c, rest⟩ := rest
  · have size := rep.size; simp at size
  obtain _ | ⟨d, rest⟩ := rest
  · have size := rep.size; simp at size
  have ⟨ha, hb⟩ := rep.paired 0
  have ⟨hc, hd⟩ := rep.paired 1
  simp [coefficient, EdgeState.sitesWithGhost, h0, h1] at ha hb hc hd
  subst first; subst b; subst c; subst d
  have schedule := pause_schedule rest
  dsimp only at schedule
  simp only [List.cons.injEq] at schedule
  simpa using phase_width _ false schedule.1 schedule.2.1 schedule.2.2.1 r hr

private theorem steps_next_edgeState (n r : Nat) :
    steps nextEdge r (edgeState n) = edgeState (n+r) := by
  induction r with
  | zero => simp [steps]
  | succ r ih =>
    change nextEdge (steps nextEdge r (edgeState n)) = nextEdge (edgeState (n+r))
    rw [ih]

theorem epoch_word_length (j v r : Nat) (hv : v < 4*2^j) (hr : r < 4) :
    (word (16*2^j - 4 + 4*v + r)).length =
      12*2^j - 2 + (if v < 3*2^j then 4*v + 2*min r 2 else 12*2^j) := by
  have hp : 0 < 2^j := Nat.two_pow_pos j
  let n := 16*2^j-5
  have base := epoch_at_word j
  change Represents (edgeState n) (initial (2^j)) ∧
    (edgeState n).rest.length = 6*2^j-2 at base
  rw [show 16*2^j-4+4*v+r = n+4*v+r+1 by dsimp [n]; omega, word_length_from_sites]
  rw [← steps_next_edgeState (n+4*v) r, ← steps_four_edgeState n v]
  by_cases early : v < 3*2^j
  · have active := growth_prefix base.1 v (by omega)
    rw [phase_grow active.1 (growing_top _ v early) r hr, active.2, base.2, if_pos early]
    omega
  · let w := v-3*2^j
    have hw : w < 2^j := by dsimp [w]; omega
    have active := growth_prefix base.1 (3*2^j) (by omega)
    have activeRep := active.1
    rw [epoch_after_growth] at activeRep
    have still := pause_prefix activeRep w (by omega)
    rw [show v = 3*2^j + w by dsimp [w]; omega, steps_add]
    rw [phase_pause still.1 (pausing_top _ w hw 0 (by decide))
      (pausing_top _ w hw 1 (by decide)) r hr, still.2, active.2, base.2]
    simp only [show ¬ 3*2^j+w < 3*2^j by omega, if_false]
    omega

theorem epoch_cover (n : Nat) (hn : 12 ≤ n) :
    ∃ j : Nat, 16*2^j - 4 ≤ n ∧ n < 16*2^(j+1) - 4 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hb : n = 11
    · subst n
      exact ⟨0, by decide, by decide⟩
    · obtain ⟨j, lo, hi⟩ := ih (by omega)
      by_cases below : n+1 < 16*2^(j+1)-4
      · exact ⟨j, by omega, below⟩
      · refine ⟨j+1, by omega, ?_⟩
        have hp : 0 < 2^(j+1) := Nat.two_pow_pos (j+1)
        rw [Nat.pow_succ]
        omega

theorem length_in_epoch (n : Nat) (hn : 12 ≤ n) :
    ∃ j v r : Nat, v < 4*2^j ∧ r < 4 ∧ n = 16*2^j - 4 + 4*v + r ∧
      (word n).length =
        12*2^j - 2 + (if v < 3*2^j then 4*v + 2*min r 2 else 12*2^j) := by
  obtain ⟨j, lo, hi⟩ := epoch_cover n hn
  rw [Nat.pow_succ] at hi
  have hp : 0 < 2^j := Nat.two_pow_pos j
  let offset := n - (16*2^j - 4)
  let v := offset / 4
  let r := offset % 4
  have hv : v < 4*2^j := by dsimp [v, offset]; omega
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  have eq : n = 16*2^j - 4 + 4*v + r := by dsimp [v, r, offset]; omega
  exact ⟨j, v, r, hv, hr, eq, by rw [eq]; exact epoch_word_length j v r hv hr⟩

theorem initial_lengths : (List.range 12).map (fun n => (word n).length) =
    [1, 2, 2, 4, 6, 6, 6, 8, 10, 10, 10, 10] := by decide

theorem word_length_formula (n : Nat) : (word n).length = closedLength n := by
  by_cases small : n < 12
  · have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
        n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · obtain ⟨j, v, r, hv, hr, index, len⟩ := length_in_epoch n (by omega)
    have hpos : 0 < 2^j := Nat.two_pow_pos j
    have nonzero : (n+4)/16 ≠ 0 := by omega
    have logEq : Nat.log2 ((n+4)/16) = j := by
      apply (Nat.log2_eq_iff nonzero).mpr
      rw [Nat.pow_succ]
      omega
    unfold closedLength
    simp only [if_neg small, logEq]
    have off : n - (16*2^j-4) = 4*v+r := by omega
    have block : (4*v+r)/4 = v := by omega
    have phase : (4*v+r)%4 = r := by omega
    rw [off, block, phase, len]

theorem length_at_power_of_two (j : Nat) :
    (word (2^(j+4))).length = 3*2^(j+2)+2 := by
  have hp : 0 < 2^j := Nat.two_pow_pos j
  have h := epoch_word_length j 1 0 (by omega) (by decide)
  rw [if_pos (by omega : 1 < 3*2^j)] at h
  rw [Nat.pow_add, Nat.pow_add]
  rw [show (2 : Nat)^4 = 16 by decide, show (2 : Nat)^2 = 4 by decide]
  rw [show 2^j * 16 = 16 * 2^j - 4 + 4 * 1 + 0 by omega, h]
  omega

#print axioms transfer_pause
#print axioms transfer_grow
#print axioms transfer_epoch
#print axioms epoch_start_length
#print axioms epoch_word_length
#print axioms length_in_epoch
#print axioms word_length_formula
#print axioms length_at_power_of_two

end BinaryRunLengths
