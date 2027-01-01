import Compute

/-!
# A finite certificate for a prefix of the least valid sequence

A closed diagram gives the upper bounds by one genuine infinite extension.
A rank at each positive entry identifies the trial that first forced it.
An entry follows either from two older entries, or from the minimality
check at the first new position. In the latter case each smaller positive
candidate comes with a short list of centers ending in a contradiction.
-/

namespace A381003.Prefix
open OMA.S_oeis_a381003

abbrev Line := ℕ → ℕ

/-- Zero stands for an unknown positive site. Site zero is always known. -/
def Respects (b f : Line) : Prop := ∀ j, f j ≠ 0 → b j = f j

def put (f : Line) (j d : ℕ) : Line := fun i => if i = j then d else f i

def known (f : Line) (j : ℕ) : Bool := j == 0 || f j != 0

def consistent (f : Line) (i : ℕ) : Bool :=
  let v := f i
  f (i+v) == (if v < i ∧ f (i-v) = 0 then 0 else v + f (i-v))

/-- The trial checker follows at most thirteen edges. It succeeds only at
an actual conflict. Truncation of either the log or the fuel is harmless. -/
def conflict : ℕ → Line → ℕ → Bool
  | 0, _, _ => false
  | k+1, f, log =>
    let c := log % 65536
    let d := f c
    let x := c-d
    let y := c+d
    let rest := log >>> 16
    if c = 0 ∨ d = 0 then false
    else if known f x then
      if f y = 0 then conflict k (put f y (d+f x)) rest
      else f y != d+f x
    else if f y = 0 then false
    else if f y ≤ d then true
    else conflict k (put f x (f y-d)) rest

lemma known_eq {b f : Line} (valid : Valid b) (fit : Respects b f)
    {i : ℕ} (h : known f i = true) : b i = f i := by
  by_cases z : f i = 0
  · have : i = 0 := by simpa [known,z] using h
    rw [z,this,valid.1]
  exact fit i z

lemma respects_put {b f : Line} (fit : Respects b f) {i v : ℕ} (eq : b i = v) :
    Respects b (put f i v) := by
  intro j hj
  unfold put at *
  split at hj <;> rename_i h
  · simpa [h] using eq
  · simpa [h] using fit _ hj

lemma law {b f : Line} (v : Valid b) (fit : Respects b f)
    {c : ℕ} (p : c ≠ 0) (d : f c ≠ 0) :
    f c + b (c - f c) = b (c + f c) := by
  have e := (v.2 c (by omega)).2
  rw [OMA.R_oeis_a381003_R1.shift_eq v.1,fit c d] at e
  exact e

theorem no_conflict {b : Line} (v : Valid b) (n : ℕ) (f : Line)
    (fit : Respects b f) (log : ℕ) : conflict n f log = false := by
  induction n generalizing f log with
  | zero => rfl
  | succ k ih =>
    rw [conflict]
    split
    · rfl
    rename_i h
    have e := law v fit (c := log % 65536) (by tauto) (by tauto)
    split
    · rename_i h₁
      rw [known_eq v fit h₁] at e
      split
      · exact ih _ (respects_put fit e.symm) _
      · rename_i h₂
        rw [fit (log % 65536 + f (log % 65536)) h₂] at e
        simp [e]
    rename_i h₁
    split
    · rfl
    rename_i h₂
    rw [fit _ h₂] at e
    have p : 0 < log % 65536 - f (log % 65536) := by
      by_contra! h
      simp [known,Nat.eq_zero_of_le_zero h] at h₁
    have pos := (v.2 _ p).1
    split
    · omega
    exact ih _ (respects_put fit (by omega)) _

/-- The d-th 208-bit block records a rejection of d+1. -/
def smaller (f : Line) (i log : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => conflict 13 (put f i (k+1)) (log >>> (208*k)) && smaller f i log k

theorem no_smaller {b f : Line} (v : Valid b) (fit : Respects b f)
    {i log k : ℕ} (pos : 0 < i) (h : smaller f i log k = true) : k < b i := by
  induction k with
  | zero => exact (v.2 _ pos).1
  | succ k ih =>
    rw [smaller,Bool.and_eq_true] at h
    have lo := ih h.2
    by_contra! hle
    have e : b i = k+1 := by omega
    have bad := h.1
    rw [no_conflict v _ _ (respects_put fit e)] at bad
    contradiction

/-- One table stores values, ranks and centers. Another stores conflicts. -/
structure Cert where
  entry : Line
  trace : Line
  stop : ℕ
  bound : ℕ
  radius : ℕ

namespace Cert

def val (a : Cert) (i : ℕ) := if i < a.bound then a.entry i % 65536 else 0
def rank (a : Cert) (i : ℕ) := (a.entry i >>> 16) % 1048576
def src (a : Cert) (i : ℕ) := a.entry i >>> 36
def old (a : Cert) (r : ℕ) : Line := fun j => if a.rank j < r then a.val j else 0

def implied (f : Line) (i v c : ℕ) : Bool :=
  let d := f c
  decide (0 < c ∧ 0 < d) &&
    ((decide (i = c+d) && known f (c-d) && v == d + f (c-d)) ||
     (decide (i = c-d) && d+v == f (c+d)))

lemma implied_eq {b f : Line} (v : Valid b) (fit : Respects b f)
    {i t c : ℕ} (h : implied f i t c = true) : b i = t := by
  simp only [implied,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hc,hd⟩,q⟩ := h
  have e := law v fit hc.ne' hd.ne'
  rcases q with ⟨⟨rfl,s⟩,rfl⟩|⟨rfl,s⟩
  · rw [known_eq v fit s] at e
    exact e.symm
  rw [fit (c+f c) (by omega)] at e
  omega

/-- Seeds at rank 64i must justify minimality. Positive entries of lower
rank are already forced before the decision at i. -/
def check (a : Cert) (i : ℕ) : Bool :=
  let v := a.val i
  if i = 0 then v == 0 else
  if v = 0 then decide (a.stop < i) else
  decide (i + v ≤ a.radius ∧ (a.stop < i ∨ 2*v ≤ i+1)) &&
  consistent a.val i &&
  if a.rank i = 64*i then
    smaller (a.old (64*i)) i (a.trace i) (v-1)
  else
    decide (a.rank i < 64*i) && implied (a.old (a.rank i)) i v (a.src i)

def Good (a : Cert) := a.stop < a.bound ∧ ∀ i < a.bound, a.check i = true

variable {a : Cert}

theorem past (h : a.Good) (i : ℕ) : a.check i = true := by
  by_cases p : i < a.bound
  · exact h.2 i p
  simp [check,val,p,show a.stop < i by have := h.1; omega]

theorem record (h : a.Good) {i : ℕ} (d : a.val i ≠ 0) :
    (i + a.val i ≤ a.radius ∧ (a.stop < i ∨ 2*a.val i ≤ i+1)) ∧
    consistent a.val i = true ∧
    (if a.rank i = 64*i then
      smaller (a.old (64*i)) i (a.trace i) (a.val i-1) = true
    else
      a.rank i < 64*i ∧ implied (a.old (a.rank i)) i (a.val i) (a.src i) = true) := by
  have g := past h i
  simp only [check, if_neg d] at g
  split at g
  · simp [d] at g
  split at g <;> simp_all only [Bool.and_eq_true,decide_eq_true_eq,if_true,if_false] <;> tauto

theorem zero (h : a.Good) : a.val 0 = 0 := by simpa [check] using past h 0

theorem pos (h : a.Good) {i : ℕ} (p : 0 < i) (hi : i ≤ a.stop) :
    0 < a.val i := by
  by_contra! ht
  have g := past h i
  simp [check,p.ne',Nat.eq_zero_of_le_zero ht] at g
  omega

theorem extends_to (h : a.Good) :
    ∃ b, Valid b ∧ ∀ i ≤ a.stop, b i = a.val i := by
  obtain ⟨b,v,fit⟩ := OMA.R_oeis_a381003_R1_H1_R1.extendDiagram a.radius a.val
    (zero h) (by
      intro i p
      have g := record h p.ne'
      exact ⟨g.1.1,by simpa only [consistent,beq_iff_eq] using g.2.1⟩)
  refine ⟨b,v,fun i hi => ?_⟩
  rcases i.eq_zero_or_pos with rfl|p
  · exact v.1.trans (zero h).symm
  exact fit _ (pos h p hi)

theorem agree (h : a.Good) {b : Line} (v : Valid b) {m : ℕ}
    (prior : ∀ i < m, b i = a.val i) :
    ∀ r ≤ 64*m, Respects b (a.old r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr i e
    unfold old at e ⊢
    split at e
    · rename_i lt
      rw [if_pos lt]
      have g := (record h e).2.2
      split at g
      · exact prior i (by omega)
      · exact implied_eq v (ih _ lt (by omega)) g.2
    contradiction

theorem least (h : a.Good) {b : Line} (v : LexLeast b) :
    ∀ i ≤ a.stop, b i = a.val i := by
  obtain ⟨c,vc,hc⟩ := extends_to h
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have p : ∀ j < i, b j = a.val j := fun j hj => ih j hj (by omega)
    have upper := v.2 c vc i fun j hj => (p j hj).trans (hc j (by omega)).symm
    rw [hc _ hi] at upper
    rcases i.eq_zero_or_pos with rfl|d
    · exact v.1.1.trans (zero h).symm
    have posi := pos h d hi
    have proof := (record h posi.ne').2.2
    split at proof
    · have lo := no_smaller v.1 (agree h v.1 p _ le_rfl) d proof
      omega
    exact implied_eq v.1 (agree h v.1 p _ proof.1.le) proof.2

theorem envelope (h : a.Good) {b : Line} (v : LexLeast b)
    {i : ℕ} (p : i ≤ a.stop) : 2 * b i ≤ i+1 := by
  rw [least h v i p]
  by_cases z : a.val i = 0
  · omega
  exact (record h z).1.2.resolve_left (by omega)

end Cert
end A381003.Prefix

#print axioms A381003.Prefix.Cert.least
#print axioms A381003.Prefix.Cert.envelope

namespace A381003.Prefix

/-- Each leaf encodes a page of entries, or one group of trial logs. -/
inductive Pages where
  | word (n : ℕ)
  | fork (even odd : Pages)

def Pages.get : Pages → ℕ → ℕ
  | .word n, i => if i = 0 then n else 0
  | .fork l r, i => if i%2 = 0 then l.get (i/2) else r.get (i/2)

def unpack (words : Pages) (i : ℕ) :=
  (words.get (i/128) >>> (53*(i%128))) % 9007199254740992

def test (p : (ℕ → Bool)) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (start+n) && test p start n

def Holds (p : (ℕ → Bool)) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → p i = true

theorem testing (p : (ℕ → Bool)) (lo hi : ℕ) (ok : test p lo (hi-lo) = true) :
    Holds p lo hi := by
  suffices ∀ n : ℕ, test p lo n = true → Holds p lo (lo+n) from
    fun i a b => this _ ok i a (by omega)
  intro n
  induction n with
  | zero => intro _ i a b; omega
  | succ n ih =>
    rw [test,Bool.and_eq_true]
    rintro ⟨eq,h⟩ i a b
    by_cases c : i < lo+n
    · exact ih h _ a c
    rwa [show i = lo+n by omega]

theorem join {p : (ℕ → Bool)} {lo split hi : ℕ} (a : Holds p lo split)
    (b : Holds p split hi) : Holds p lo hi := by
  intro i l u
  rcases Nat.lt_or_ge i split with h|h
  · exact a i l h
  exact b i h u

end A381003.Prefix
