import Corridor

/-! A finite-field certificate for a forbidden sequence of clean rises.
The final rise is separate. All preceding heights are fixed by the
requirement that the final rise starts at zero modulo p. -/
namespace WordTest263
open Joint263 Corridor263

variable {p : ℕ} [Fact p.Prime]

def rejects (e : ℕ) : List ℕ → ZMod p → Bool
  | [], x => decide (x + e ≠ 0)
  | d :: ds, x =>
    let t := -(ds.sum : ZMod p)
    let a := t - d
    if a = 0 then false else rejects e ds (x * (x+t) / a)

def check (p : ℕ) [Fact p.Prime] (ds : List ℕ) (e : ℕ) : Bool :=
  (List.range p).all fun k => rejects e ds (k : ZMod p)

variable {b u v g U : ℕ → ℕ}

def Run (u g : ℕ → ℕ) (c e : ℕ) : List ℕ → ℕ → Prop
  | [], i => g i = 1 ∧ u (i+1) = u i+c*e
  | d :: ds, i => (g i = 1 ∧ u (i+1) = u i+c*d) ∧ Run u g c e ds (i+1)

variable (h : Orbit b u v g U)
include h

lemma trace {c e : ℕ} (unit : (c : ZMod p) ≠ 0) (ds : List ℕ) (i : ℕ)
    (run : Run u g c e ds i) (last : (u (i+ds.length) : ZMod p) = 0) :
    (u i : ZMod p) = c * (-(ds.sum : ZMod p)) ∧
    rejects e ds ((v i : ZMod p) / (c : ZMod p)) = false := by
  induction ds generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at last
    have eq := (Merger263.cleanStep h (d := c*e) (i := i) run).1
    have r := congrArg (fun n : ℕ => (n : ZMod p)) eq
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,last,zero_mul] at r
    refine ⟨by simp [last],?_⟩
    have t : (v i : ZMod p) / c + e = 0 := by
      field_simp
      linear_combination r
    simp [rejects,t]
  | cons d ds ih =>
    obtain ⟨⟨clean,step⟩,rest⟩ := run
    rw [List.length_cons,show i+(ds.length+1) = i+1+ds.length by omega] at last
    obtain ⟨height,fail⟩ := ih _ rest last
    have s := congrArg (fun n : ℕ => (n : ZMod p)) step
    push_cast at s
    rw [height] at s
    have a : (u i : ZMod p) = c * (-(ds.sum : ZMod p)-d) := by linear_combination -s
    refine ⟨by rw [a,List.sum_cons,Nat.cast_add]; ring,?_⟩
    rw [rejects]
    split
    · rfl
    rename_i nonzero
    obtain ⟨_,x,y⟩ := h.move i
    rw [clean,one_mul] at x y
    have r := congrArg (fun n : ℕ => (n : ZMod p)) x
    have q := congrArg (fun n : ℕ => (n : ZMod p)) y
    push_cast at r q
    rw [a,height] at r
    have eq : ((v i : ZMod p) / (c : ZMod p)) * ((v i : ZMod p) / (c : ZMod p) + -(ds.sum : ZMod p)) /
        (-(ds.sum : ZMod p)-d) = (v (i+1) : ZMod p) / (c : ZMod p) := by
      rw [← q]
      field_simp
      linear_combination -(v i : ZMod p)*r
    rw [eq]
    exact fail

theorem exclude {c e : ℕ} {ds : List ℕ} (unit : ¬ p ∣ c)
    (w : check p ds e = true) (i : ℕ) (run : Run u g c e ds i) :
    ¬ p ∣ u (i+ds.length) := by
  intro div
  have bad := (trace h (mt (ZMod.natCast_eq_zero_iff c p).mp unit) ds i run
    ((ZMod.natCast_eq_zero_iff _ _).mpr div)).2
  let z := (v i : ZMod p) / (c : ZMod p)
  have test := List.all_eq_true.mp w z.val (List.mem_range.mpr z.val_lt)
  change rejects e ds (z.val : ZMod p) = true at test
  rw [ZMod.natCast_zmod_val] at test
  exact Bool.false_ne_true (bad.symm.trans test)

theorem supply {c e : ℕ} {ds : List ℕ}
    (pos : 0 < c) (many : ∀ B : ℕ, ∃ p > B, ∃ hp : Fact p.Prime, @check p hp ds e = true) :
    Supply (fun y => ∀ i, u (i+ds.length) = y → ¬ Run u g c e ds i) := by
  apply viaPrime
  intro B
  obtain ⟨p,hp,pr,w⟩ := many (B+c)
  refine ⟨p,by omega,pr.out,?_⟩
  intro y div i eq run
  exact exclude h (fun d => hp.not_ge ((Nat.le_of_dvd pos d).trans
    (by omega))) w i run (eq.symm ▸ div)

omit h in
theorem sample : @check 7 ⟨by decide⟩ [1,1] 4 = true := by decide +kernel

#print axioms exclude
#print axioms supply
#print axioms sample
end WordTest263
