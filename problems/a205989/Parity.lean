import Mathlib

namespace ShortCover.Parity

/-- A mask denotes the XOR of its selected labels. Bit zero denotes true. -/
def eval (C : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => m.testBit 0
  | n+1, m => eval C n m ^^ (m.testBit (n+1) && C (n+1))

theorem linear (C : ℕ → Bool) (n a b : ℕ) :
    eval C n (a ^^^ b) = (eval C n a ^^ eval C n b) := by
  induction n with
  | zero => exact Nat.testBit_xor a b 0
  | succ n ih =>
    simp only [eval, ih, Nat.testBit_xor]
    generalize eval C n a = x, eval C n b = y, a.testBit (n+1) = u,
      b.testBit (n+1) = v, C (n+1) = w
    cases x <;> cases y <;> cases u <;> cases v <;> cases w <;> decide

@[simp] theorem eval_zero (C : ℕ → Bool) (n : ℕ) : eval C n 0 = false := by
  induction n <;> simp_all [eval]

@[simp] theorem eval_one (C : ℕ → Bool) (n : ℕ) : eval C n 1 = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : Nat.testBit 1 (n+1) = false := by
      simpa using (Nat.testBit_two_pow (n:=0) (m:=n+1))
    simp [eval, ih, h]

theorem single (C : ℕ → Bool) (n p : ℕ) (hp : 0 < p) (h : p ≤ n) :
    eval C n (2^p) = C p := by
  have below (j : ℕ) (hj : j < p) : eval C j (2^p) = false := by
    induction j with
    | zero => simp [eval, hp.ne']
    | succ j ih => simp [eval, ih (by omega), hj.ne']
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : p = n+1
    · rw [eval, below n (by omega), Nat.testBit_two_pow]; simp [eq]
    · simp [eval, ih (by omega), eq]

abbrev Context := List (ℕ × ℕ)

def reduce (ctx : Context) (m : ℕ) : ℕ :=
  ctx.foldl (fun x p => if x.testBit p.1 then x ^^^ p.2 else x) m

inductive Cert where
  | close (row : ℕ)
  | force (row bit expr : ℕ) (next : Cert)
  | split (bit expr : ℕ) (yes no : Cert)

def check (rows : List (List ℕ)) (ctx : Context) : Cert → Bool
  | .close i => (rows[i]?.getD [1]).all (fun x => reduce ctx x == 0)
  | .force i bit e next =>
    (rows[i]?.getD [1]).all (fun x => let a := reduce ctx x; a == 0 || a == e) &&
    check rows (ctx ++ [(bit, e ^^^ 1)]) next
  | .split bit e yes no =>
    check rows (ctx ++ [(bit, e ^^^ 1)]) yes && check rows (ctx ++ [(bit,e)]) no

theorem sound (C : ℕ → Bool) (n : ℕ) (rows : List (List ℕ))
    (sat : ∀ i : ℕ, ∃ x ∈ rows[i]?.getD [1], eval C n x = true)
    (ctx : Context) (ok : ∀ x, eval C n (reduce ctx x) = eval C n x)
    (cert : Cert) (pass : check rows ctx cert = true) : False := by
  have extend (c : Context) (h : ∀ x, eval C n (reduce c x) = eval C n x)
      (bit e : ℕ) (he : eval C n e = false) (x : ℕ) :
      eval C n (reduce (c ++ [(bit,e)]) x) = eval C n x := by
    simp only [reduce, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · rw [linear, he, Bool.xor_false]; exact h x
    · exact h x
  induction cert generalizing ctx with
  | close i =>
    obtain ⟨x,hx,t⟩ := sat i
    rw [check] at pass
    have e := eq_of_beq (List.all_eq_true.mp pass x hx)
    rw [← ok x,e,eval_zero] at t
    contradiction
  | force i bit e next ih =>
    rw [check,Bool.and_eq_true] at pass
    obtain ⟨x,hx,t⟩ := sat i
    have a := List.all_eq_true.mp pass.1 x hx
    simp only [Bool.or_eq_true, beq_iff_eq] at a
    rw [← ok x] at t
    rcases a with h|h
    · simp [h] at t
    · rw [h] at t
      exact ih _ (extend ctx ok bit _ (by rw [linear,t,eval_one]; rfl)) pass.2
  | split bit e yes no iy ino =>
    rw [check,Bool.and_eq_true] at pass
    cases h : eval C n e with
    | false => exact ino _ (extend ctx ok bit e h) pass.2
    | true => exact iy _ (extend ctx ok bit _ (by rw [linear,h,eval_one]; rfl)) pass.1

end ShortCover.Parity
