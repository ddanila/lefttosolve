import Saturate

/-!
# The lexicographically first infinite continuation

Every compatible sparse prescription, including the empty one, has
a computable least continuation. The algorithm keeps all forced values.
The least continuation of the empty prescription is A381003.
-/

namespace A381003
open OMA.S_oeis_a381003
open Std (HashMap)

theorem run_mem (j : ℕ) {m k : Map} {n : ℕ} (z : j ∈ m) (e : run n m = some k) :
    j ∈ k := by
  induction n generalizing m with
  | zero => simp [run] at e
  | succ n ih =>
    rw [run] at e
    split at e
    · cases e; exact z
    rename_i i h
    cases ex : force m i with
    | none => simp [ex] at e
    | some v =>
      obtain ⟨x,d,p,rfl⟩ := force_adds ex
      exact ih (m := m.insert x d) (by simp [z]) (by simpa [ex] using e)

structure Seed where
  m : Map
  zero : 0 ∈ m
  possible : Ext m

namespace Seed

variable (s : Seed) (i : ℕ) {b : ℕ → ℕ}

def test (d : ℕ) := (propagate (s.m.insert i d)).isSome

theorem test_iff (h : i ∉ s.m) (d : ℕ) :
    s.test i d = true ↔ ∃ b, Valid b ∧ Fits s.m b ∧ b i = d := by
  unfold test
  rw [propagate_iff (by simp [s.zero])]
  simp only [Ext, advance h]

lemma succeeds (h : i ∉ s.m) : ∃ d, s.test i d = true := by
  obtain ⟨b,v,t⟩ := s.possible
  exact ⟨b i,(s.test_iff i h _).mpr ⟨b,v,t,rfl⟩⟩

/-- Only unassigned positions need a search. -/
def digit := if h : i ∈ s.m then get s.m i else Nat.find (s.succeeds i h)

theorem minimum (v : Valid b) (t : Fits s.m b) : s.digit i ≤ b i := by
  unfold digit
  split
  · rename_i h
    exact (t i h).symm.le
  rename_i h
  exact Nat.find_min' (s.succeeds i h)
    ((s.test_iff i h _).mpr ⟨b,v,t,rfl⟩)

def move : Seed :=
  if h : i ∈ s.m then s
  else
    let m := s.m.insert i (Nat.find (s.succeeds i h))
    let out := propagate m
    have z : 0 ∈ m := by simp [m,s.zero]
    have ok : out.isSome := Nat.find_spec (s.succeeds i h)
    have e : propagate m = some (out.get ok) := (Option.some_get ok).symm
    ⟨out.get ok,run_mem 0 z e,(run_sound z e).1⟩

theorem move_iff (v : Valid b) :
    Fits (s.move i).m b ↔ Fits s.m b ∧ b i = s.digit i := by
  unfold move digit
  by_cases h : i ∈ s.m
  · rw [dif_pos h,dif_pos h]
    exact ⟨fun t => ⟨t,t i h⟩,And.left⟩
  rw [dif_neg h,dif_neg h]
  let m := s.m.insert i (Nat.find (s.succeeds i h))
  have ok : (propagate m).isSome := Nat.find_spec (s.succeeds i h)
  have e : propagate m = some ((propagate m).get ok) := (Option.some_get ok).symm
  exact (run_forced (m := m) (by simp [m,s.zero]) e v).trans (advance h)

def through : ℕ → Seed
  | 0 => s
  | n+1 => (through n).move n

def seq (s : Seed) (n : ℕ) := (s.through n).digit n

theorem through_iff (v : Valid b) (n : ℕ) :
    Fits (s.through n).m b ↔ Fits s.m b ∧ ∀ j < n, b j = s.seq j := by
  induction n with
  | zero => simp [through]
  | succ n ih =>
    rw [through,move_iff _ _ v,ih]
    constructor
    · rintro ⟨⟨t,p⟩,d⟩
      refine ⟨t,fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
      · exact p j l
      exact d
    · rintro ⟨t,p⟩
      exact ⟨⟨t,fun j hj => p j (by omega)⟩,p n (by omega)⟩

theorem approx (n : ℕ) :
    ∃ b, Valid b ∧ Fits s.m b ∧ ∀ j ≤ n, b j = s.seq j := by
  obtain ⟨b,v,t⟩ := (s.through (n+1)).possible
  obtain ⟨fit,p⟩ := (s.through_iff v _).mp t
  exact ⟨b,v,fit,fun j h => p j (by omega)⟩

theorem valid : Valid s.seq := by
  have z : s.seq 0 = 0 := by
    obtain ⟨b,v,_,p⟩ := s.approx 0
    exact (p 0 le_rfl).symm.trans v.1
  refine ⟨z,fun n h => ?_⟩
  obtain ⟨b,v,_,p⟩ := s.approx (n+s.seq n)
  obtain ⟨pos,eq⟩ := v.2 n h
  rw [OMA.R_oeis_a381003_R1.shift_eq v.1,p n (by omega),p _ (by omega),p _ le_rfl] at eq
  rw [OMA.R_oeis_a381003_R1.shift_eq z]
  exact ⟨by rwa [← p n (by omega)],eq⟩

theorem fits : Fits s.m s.seq := by
  intro n hn
  obtain ⟨b,_,t,p⟩ := s.approx n
  exact (p n le_rfl).symm.trans (t n hn)

theorem least (v : Valid b) (t : Fits s.m b) (n : ℕ)
    (p : ∀ j < n, s.seq j = b j) : s.seq n ≤ b n :=
  (s.through n).minimum n v ((s.through_iff v n).mpr ⟨t,fun j h => (p j h).symm⟩)

theorem characterize :
    b = s.seq ↔ Valid b ∧ Fits s.m b ∧ ∀ c, Valid c → Fits s.m c →
      ∀ n, (∀ j < n, b j = c j) → b n ≤ c n := by
  refine ⟨fun e => e.symm ▸ And.intro s.valid ⟨s.fits,fun _ => s.least⟩,?_⟩
  rintro ⟨v,t,l⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm (l _ s.valid s.fits n ih)
      (s.least v t n (fun j h => (ih j h).symm))

end Seed

lemma start_fits {a : ℕ → ℕ} (v : Valid a) : Fits start a := by
  apply (advance Std.HashMap.not_mem_empty).mpr
  exact ⟨by simp [Fits],v.1⟩

def emptySeed : Seed :=
  ⟨start, by simp [start], _, OMA.R_oeis_a381003_R1.half_valid,
    start_fits OMA.R_oeis_a381003_R1.half_valid⟩

def term : ℕ → ℕ := emptySeed.seq

theorem least_iff {b : ℕ → ℕ} : LexLeast b ↔ b = term := by
  rw [term, emptySeed.characterize]
  constructor
  · rintro ⟨v,g⟩
    exact ⟨v,start_fits v,fun c h _ => g c h⟩
  · rintro ⟨v,_,g⟩
    exact ⟨v,fun c h => g c h (start_fits h)⟩

theorem exists_unique : ∃! b, LexLeast b :=
  ⟨term,least_iff.mpr rfl,fun _ hb => least_iff.mp hb⟩

/-- Read all earlier choices from one closed map. -/
def snapshot (s : Seed) (n : ℕ) := (s.through n).m

theorem snapshot_spec (s : Seed) {n j : ℕ} (hj : j < n) :
    get (snapshot s n) j = s.seq j := by
  have v := s.valid
  have t := (s.through_iff v n).mpr ⟨s.fits,fun _ _ => rfl⟩
  have mem : j ∈ (s.through n).m := by
    induction n with
    | zero => omega
    | succ n ih =>
      have step (t : Seed) : (j = n ∨ j ∈ t.m) → j ∈ (t.move n).m := by
        intro h
        unfold Seed.move
        split
        · rcases h with rfl|e <;> assumption
        have k : j ∈ t.m.insert n (Nat.find (t.succeeds n (by assumption))) := by
          simp only [Std.HashMap.mem_insert,beq_iff_eq]
          exact h.imp_left Eq.symm
        rename_i gap
        have ok : (propagate (t.m.insert n (Nat.find (t.succeeds n gap)))).isSome :=
          Nat.find_spec (t.succeeds n gap)
        exact run_mem _ k (Option.some_get ok).symm
      rw [Seed.through]
      apply step
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
      · exact .inr (ih l ((s.through_iff v n).mpr ⟨s.fits,fun _ _ => rfl⟩))
      exact .inl rfl
  exact (t _ mem).symm

/-- The extension lemma has an effective consequence at every gap,
regardless of the number or size of prescribed values. -/
theorem bound_digit (s : Seed) (i : ℕ) (h : i ∉ s.m) :
    s.digit i < trials s.m i := by
  obtain ⟨f,g,t⟩ := witness s.zero s.possible
  let L := max (limit s.m) i
  have lg : limit s.m ≤ L := le_max_left _ _
  have il : i ≤ L := le_max_right _ _
  obtain ⟨a,z,hc,keep,fill⟩ := OMA.R_oeis_a381003_R1_H1_R1.grow L f g.1
    (fun x p => ⟨(g.2 x p).1.trans lg,(g.2 x p).2⟩)
  obtain ⟨b,v,fix⟩ := OMA.R_oeis_a381003_R1_H1_R1.extendDiagram _ _ z hc
  have fit : Fits s.m b := by
    intro x hx
    rcases t.2 _ hx with rfl|p
    · exact (v.1.trans g.1.symm).trans (t.1 _ hx)
    have e := keep _ p
    have q : 0 < a x := by rw [e]; exact p
    exact ((fix _ q).trans e).trans (t.1 _ hx)
  apply lt_of_le_of_lt (s.minimum i v fit)
  have pi : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact h s.zero)
  change b i < 7 * L + 2 + i/2
  rcases Nat.eq_zero_or_pos (f i) with zero|p
  · have e := fill i pi il zero
    rw [fix _ (by omega : 0 < a i),e]
    omega
  · have e := keep _ p
    have := (g.2 i p).1
    rw [fix _ (by omega : 0 < a i),e]
    omega

lemma scan_eq {m : Map} {i d n v : ℕ} {k : Map} (hi : d ≤ v) (lo : v < d+n)
    (ok : trial m i v = some k) (rejected : ∀ j < v, trial m i j = none) :
    scan m i d n = k := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [scan]
    rcases Nat.lt_or_eq_of_le hi with lt|rfl
    · rw [rejected d lt]
      exact ih (by omega) (by omega)
    rw [ok]

theorem update_eq (s : Seed) (i : ℕ) : update s.m i = (s.move i).m := by
  unfold update Seed.move
  by_cases h : i ∈ s.m
  · rw [if_pos h,dif_pos h]
  rw [if_neg h,dif_neg h]
  let d := Nat.find (s.succeeds i h)
  have ok : (trial s.m i d).isSome := Nat.find_spec (s.succeeds i h)
  have bd := bound_digit s i h
  rw [Seed.digit,dif_neg h] at bd
  refine scan_eq (Nat.zero_le d) (by simpa [d] using bd) (Option.some_get ok).symm ?_
  intro j hj
  cases e : trial s.m i j with
  | none => rfl
  | some k =>
    have p : s.test i j = true := by
      change (trial s.m i j).isSome = true
      rw [e]; rfl
    exact (Nat.find_min (s.succeeds i h) hj p).elim

theorem visit_eq (s : Seed) (n : ℕ) : visit s.m n = snapshot s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [visit,ih]
    exact update_eq (s.through n) n

theorem first_eq (n : ℕ) : first n = (List.range n).map term := by
  change (List.range n).map (get (visit emptySeed.m n)) = _
  rw [visit_eq]
  exact List.map_congr_left (fun _ hj => snapshot_spec _ (List.mem_range.mp hj))

end A381003

#print axioms A381003.propagate_iff
#print axioms A381003.Seed.characterize
#print axioms A381003.least_iff
#print axioms A381003.exists_unique
#print axioms A381003.bound_digit
#print axioms A381003.visit_eq
#print axioms A381003.first_eq
