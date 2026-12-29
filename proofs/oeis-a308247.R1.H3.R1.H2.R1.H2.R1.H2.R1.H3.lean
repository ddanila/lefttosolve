import OMAReductions.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @ddanila
-- Headers from @Cameron-Lyons's merged direct proof, preserved verbatim.
-- Source: https://lefttosolve.com/r/164464
-- Credit: @Cameron-Lyons
-- Source: my earlier proof of the 29-smooth case, https://lefttosolve.com/r/147824
-- Source: my reduction of these cases, https://lefttosolve.com/r/147831
-- Adapted from @Cameron-Lyons's H4, including the kernel sieve and masks.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24aa44e0fa384af9f5fb6f19f4bdb4fcb434fd1f/proofs/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H4.lean (via LTS Wiki)
-- The ternary lift and the test for the exponent of 2 use @Cameron-Lyons's H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24aa44e0fa384af9f5fb6f19f4bdb4fcb434fd1f/proofs/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Earlier versions: https://lefttosolve.com/r/148852 and https://lefttosolve.com/r/153735
-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Credit: @Dugongue for the Lean statement
-- Credit: @evelyn-pearce3 for the computational solution and reduction
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-- Credit: @TataSatyaPratheek for the formal power tests in case 7
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308247.R1.H1.lean
-- Source: @Cameron-Lyons's earlier proof of the 29-smooth case, https://lefttosolve.com/r/147824
-- Source: @Cameron-Lyons's reduction of these cases, https://lefttosolve.com/r/147831

/-!
# A308247, the first operand even

Use the positive gap 186323681 directly. To reflect the residue tests
from the opposite orientation, exchange the two character targets for
each prime, and transpose both levels of every lift table. A bit for
tags (u,v) and digits (i,j) becomes the bit for (v,u) and (j,i).
When a modulus divides the gap the direct test is unchanged.

The old conclusion alone does not imply this one. The kernel checks the
new tables against the positive gap and performs a fresh search over
the supports, always with 2 on the left. The result holds for all
37-smooth operands, including 1, without using the two size bounds.
Each rule has a separate proof. A variable-depth ternary tree
distributes all 177147 supports over 579 kernel decisions.
-/

namespace LiftGrid12p

/-- A true bit means that an exponent assignment is still possible.
Only the inclusion of actual solutions is needed for the argument. -/
def Has (v j : Nat) : Prop := v.testBit j = true

def flag (u j : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight u j) 2) 1
def full (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def span (m : Nat) (ps : List Nat) := Nat.pow m ps.length

theorem flag_iff {u j : Nat} : flag u j = true ↔ Has u j := by
  unfold flag Has
  rw [Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change (u >>> j) % 2 = 1 ↔ _
  rw [Nat.shiftRight_eq_div_pow]

variable {a b c i j w m e : Nat}

theorem full_has (h : j < w) : Has (full w) j := by
  change ((1 <<< w : Nat) - 1).testBit j = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem Has.ne (h : Has a i) : a ≠ 0 := by
  intro eq
  subst a
  have h0 := Nat.testBit_lt_two_pow (i := i) (Nat.pow_pos (show 0 < 2 by decide))
  exact Bool.noConfusion ((show Nat.testBit 0 i = true from h).symm.trans h0)

theorem Has.both (h : Has a j) (g : Has b j) : Has (Nat.land a b) j := by
  change (a &&& b).testBit j = true
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨h,g⟩

theorem Has.left (h : Has a j) (r : Nat) : Has (Nat.lor a r) j := by
  change (a ||| r).testBit j = true
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact .inl h

theorem Has.right (h : Has a j) (r : Nat) : Has (Nat.lor r a) j := by
  change (r ||| a).testBit j = true
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact .inr h

theorem Has.move (h : Has a j) (v : Nat) : Has (Nat.shiftLeft a v) (j+v) := by
  change (a <<< v).testBit (j+v) = true
  rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega),h⟩

theorem Has.back (h : Has a (w+j)) : Has (Nat.shiftRight a w) j := by
  change (a >>> w).testBit j = true
  rw [Nat.testBit_shiftRight]
  exact h

theorem Has.low (h : Has a j) (hj : j < w) : Has (Nat.mod a (Nat.shiftLeft 1 w)) j := by
  change (a % ((1 : Nat) <<< w)).testBit j = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Bool.and_eq_true]
  exact ⟨decide_eq_true hj,h⟩

def du (w a b : Nat) := Nat.lor a (Nat.shiftLeft b w)
def tri (w a b c : Nat) := du w a (du w b c)

theorem du0 (h : Has a j) : Has (du w a b) (j+w*0) := by
  rw [Nat.mul_zero, Nat.add_zero]
  exact h.left _

theorem du1 (h : Has b j) : Has (du w a b) (j+w*1) := by
  rw [Nat.mul_one]
  exact (h.move w).right _

theorem tri0 (h : Has a j) : Has (tri w a b c) (j+w*0) := du0 h
theorem tri1 (h : Has b j) : Has (tri w a b c) (j+w*1) := du1 (h.left _)
theorem tri2 (h : Has c j) : Has (tri w a b c) (j+w*2) := by
  rw [Nat.mul_two, ← Nat.add_assoc]
  exact (((h.move w).right _).move w).right _

structure Bands where
  x : Nat
  y : Nat
  z : Nat

def Bands.get (b : Bands) (i : Nat) := bif Nat.beq i 0 then b.x else
  bif Nat.beq i 1 then b.y else b.z

def extend (m w h : Nat) (b : Bands) : Bands :=
  bif Nat.beq m 2 then
    bif Nat.beq h 1 then ⟨du w b.x b.y, du w b.y b.x, 0⟩
    else ⟨du w b.x b.x, du w b.y b.y, 0⟩
  else
    bif Nat.beq h 1 then
      ⟨tri w b.x b.z b.y, tri w b.y b.x b.z, tri w b.z b.y b.x⟩
    else bif Nat.beq h 2 then
      ⟨tri w b.x b.y b.z, tri w b.y b.z b.x, tri w b.z b.x b.y⟩
    else
      ⟨tri w b.x b.x b.x, tri w b.y b.y b.y, tri w b.z b.z b.z⟩

def Base (m : Nat) : Prop := m = 2 ∨ m = 3

theorem Base.pos (hm : Base m) : 0 < m := by unfold Base at hm; omega

theorem extend_mem {q : Nat} {v : Bands} (hm : Base m)
    (he : e < m) (hi : i < m) (hq : q < m) (h : Has (v.get i) j) :
    Has ((extend m w q v).get ((i+e*q)%m)) (j+w*e) := by
  rcases hm with rfl | rfl
  · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;>
      first | exact du0 h | exact du1 h
  · rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;>
      first | exact tri0 h | exact tri1 h | exact tri2 h

end LiftGrid12p

namespace LiftGrid12p

def addr (m : Nat) (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => f p % m + m * addr m f ps

def shade (m : Nat) (f tone : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => (f p % m * tone p + shade m f tone ps) % m

def paint (m : Nat) (tone : Nat → Nat) : List Nat → Nat → Bands → Bands
  | [], _, b => b
  | p::ps, w, b => paint m tone ps (Nat.mul w m) (extend m w (tone p) b)

variable {m w j i : Nat} {b : Bands} {tone : Nat → Nat} {us vs : List Nat}

theorem span_cons (m p : Nat) (ps : List Nat) : span m (p::ps) = m * span m ps := by
  change m ^ (ps.length+1) = m * m ^ ps.length
  rw [Nat.pow_succ, Nat.mul_comm]

theorem addr_lt (hm : Base m) (f : Nat → Nat) (us : List Nat) :
    addr m f us < span m us := by
  induction us with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    rw [addr, span_cons]
    have hd := Nat.mod_lt (f p) hm.pos
    have hs := Nat.mul_le_mul_left m (show addr m f ps + 1 ≤ span m ps from ih)
    rw [Nat.mul_succ] at hs
    omega

theorem shade_lt (hm : Base m) (f t : Nat → Nat) (us : List Nat) : shade m f t us < m := by
  cases us with
  | nil => exact hm.pos
  | cons => rw [shade]; exact Nat.mod_lt _ hm.pos

theorem paint_mem (hm : Base m) (f : Nat → Nat) (ht : ∀ p ∈ us, tone p < m)
    (hi : i < m) (h : Has (b.get i) j) :
    Has ((paint m tone us w b).get ((i + shade m f tone us) % m)) (j + w * addr m f us) := by
  induction us generalizing w b i j with
  | nil =>
    simpa only [paint, shade, addr, Nat.add_zero, Nat.mul_zero, Nat.mod_eq_of_lt hi] using h
  | cons p ps ih =>
    have hh := extend_mem (w := w) hm (Nat.mod_lt (f p) hm.pos) hi (ht p (.head _)) h
    have hc := ih (w := w*m) (fun q hq => ht q (.tail _ hq)) (Nat.mod_lt _ hm.pos) hh
    rw [Nat.mod_add_mod, Nat.add_assoc i] at hc
    rw [paint, shade, addr, Nat.add_mod_mod, Nat.mul_add, ← Nat.mul_assoc w m, ← Nat.add_assoc j]
    exact hc

/-- The product index uses the places of the first support first. -/
def pos (m : Nat) (us vs : List Nat) (f g : Nat → Nat) :=
  addr m f us + span m us * addr m g vs

def width (m : Nat) (us vs : List Nat) := Nat.mul (span m us) (span m vs)

theorem pos_lt (hm : Base m) (f g : Nat → Nat) :
    pos m us vs f g < width m us vs := by
  unfold pos
  change _ < span m us * span m vs
  have hx := addr_lt hm f us
  have hy := Nat.mul_le_mul_left (span m us)
    (show addr m g vs + 1 ≤ span m vs from addr_lt hm g vs)
  rw [Nat.mul_succ] at hy
  omega

def leftSide (m : Nat) (us vs : List Nat) (t : Nat → Nat) :=
  paint m (fun _ => 0) vs (span m us) (paint m t us 1 ⟨1,0,0⟩)

def rightSide (m : Nat) (us vs : List Nat) (t : Nat → Nat) :=
  paint m t vs (span m us) ⟨full (span m us),0,0⟩

theorem sides_mem (hm : Base m) (f g : Nat → Nat) {t u : Nat → Nat}
    (ht : ∀ p ∈ us, t p < m) (hu : ∀ p ∈ vs, u p < m) :
    Has ((leftSide m us vs t).get (shade m f t us)) (pos m us vs f g) ∧
    Has ((rightSide m us vs u).get (shade m g u vs)) (pos m us vs f g) := by
  have hx := paint_mem (w := 1) (b := ⟨1,0,0⟩) (j := 0) hm f ht hm.pos (by rfl)
  rw [Nat.zero_add, Nat.mod_eq_of_lt (shade_lt hm f t us), Nat.zero_add, Nat.one_mul] at hx
  have he : shade m g (fun _ => 0) vs = 0 := by
    induction vs with
    | nil => rfl
    | cons p ps ih =>
      rw [shade, Nat.mul_zero, Nat.zero_add, ih (fun q hq => hu q (.tail _ hq)), Nat.zero_mod]
  have hl := paint_mem (w := span m us) (us := vs) (tone := fun _ => 0)
    hm g (fun _ _ => hm.pos) (shade_lt hm f t us) hx
  rw [he, Nat.add_zero, Nat.mod_eq_of_lt (shade_lt hm f t us)] at hl
  have hr := paint_mem (w := span m us) (b := ⟨full (span m us),0,0⟩) (j := addr m f us)
    hm g hu hm.pos (full_has (addr_lt hm f us))
  rw [Nat.zero_add, Nat.mod_eq_of_lt (shade_lt hm g u vs)] at hr
  exact ⟨hl,hr⟩

end LiftGrid12p

namespace LiftGrid12p

def twice (w x : Nat) := du w x x

def bank (w u v t k a : Nat) :=
  Nat.shiftLeft (twice (Nat.mul w t) (twice (Nat.mul w v) (twice (Nat.mul w u) a))) (Nat.mul w k)

def tape (w : Nat) (a b : Bands) :=
  Nat.lor (Nat.lor (bank w 2 4 8 1 (Nat.land a.x b.x)) (bank w 1 4 8 2 (Nat.land a.y b.x)))
    (Nat.lor (bank w 1 2 8 4 (Nat.land a.x b.y)) (bank w 1 2 4 8 (Nat.land a.y b.y)))

def pick2 (w code : Nat) (a b : Bands) :=
  Nat.shiftRight (tape w a b) (Nat.mul w code)

variable {w m c i j z x y a b u v t k : Nat}

theorem Has.twice_at (h : Has x z) (w : Nat) (hy : y < 2) :
    Has (twice w x) (z+w*y) := by
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
  · exact du0 h
  · exact du1 h

theorem bank_at {d e f : Nat} (h : Has x z) (hd : d < 2) (he : e < 2) (hf : f < 2)
    (hc : c = u*d + v*e + t*f + k) :
    Has (bank w u v t k x) (w*c+z) := by
  have H := (((h.twice_at (w*u) hd).twice_at (w*v) he).twice_at (w*t) hf).move (w*k)
  rw [hc, Nat.add_comm _ z]
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] at H ⊢
  exact H

theorem pick2_mem {A B : Bands} (hi : i < 2) (hj : j < 2)
    (hx : Has (A.get i) z) (hy : Has (B.get j) z)
    (hc : c < 16) (hb : Has c (i + 2*j)) :
    Has (pick2 w c A B) z := by
  have d : c % 2 < 2 := by omega
  have e : c / 2 % 2 < 2 := by omega
  have f : c / 4 % 2 < 2 := by omega
  have g : c / 8 % 2 < 2 := by omega
  apply Has.back
  change Has (tape w A B) (w*c+z)
  have h := hx.both hy
  unfold Has at hb
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · change c / 1 % 2 = 1 at hb
    apply Has.left
    apply Has.left
    exact bank_at h e f g (by omega)
  · change c / 4 % 2 = 1 at hb
    apply Has.right
    apply Has.left
    exact bank_at h d e g (by omega)
  · change c / 2 % 2 = 1 at hb
    apply Has.left
    apply Has.right
    exact bank_at h d f g (by omega)
  · change c / 8 % 2 = 1 at hb
    apply Has.right
    apply Has.right
    exact bank_at h d e f (by omega)

def marked (u i a : Nat) := bif flag u i then a else 0

def select3 (u : Nat) (a : Bands) :=
  Nat.lor (marked u 0 a.x) (Nat.lor (marked u 1 a.y) (marked u 2 a.z))

def pick3 (c : Nat) (a b : Bands) :=
  Nat.lor (Nat.land (select3 c a) b.x)
    (Nat.lor (Nat.land (select3 (Nat.shiftRight c 3) a) b.y)
      (Nat.land (select3 (Nat.shiftRight c 6) a) b.z))

theorem marked_mem (hc : Has c i) (h : Has a z) : Has (marked c i a) z := by
  rw [marked,flag_iff.mpr hc]
  exact h

theorem select3_mem {A : Bands} (hi : i < 3) (hx : Has (A.get i) z) (hc : Has c i) :
    Has (select3 c A) z := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact (marked_mem hc hx).left _
  · exact ((marked_mem hc hx).left _).right _
  · exact ((marked_mem hc hx).right _).right _

theorem pick3_mem {A B : Bands} (hi : i < 3) (hj : j < 3)
    (hx : Has (A.get i) z) (hy : Has (B.get j) z)
    (hb : Has c (i + 3*j)) : Has (pick3 c A B) z := by
  rw [Nat.add_comm] at hb
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [Nat.mul_zero,Nat.zero_add] at hb
    exact ((select3_mem hi hx hb).both hy).left _
  · exact (((select3_mem hi hx (Has.back (w := 3) hb)).both hy).left _).right _
  · exact (((select3_mem hi hx (Has.back (w := 6) hb)).both hy).right _).right _

def pick (m w c : Nat) (A B : Bands) :=
  bif Nat.beq m 2 then pick2 w c A B else pick3 c A B

theorem pick_mem {A B : Bands} (hm : Base m) (hi : i < m) (hj : j < m)
    (hx : Has (A.get i) z) (hy : Has (B.get j) z)
    (hc : c < 2^(m*m)) (hb : Has c (i + m*j)) : Has (pick m w c A B) z := by
  rcases hm with rfl | rfl
  · exact pick2_mem hi hj hx hy hc hb
  · exact pick3_mem hi hj hx hy hb

end LiftGrid12p

namespace LiftGrid12p

/-- All exponents in pv are nonnegative. Earlier digits are kept in a. -/
def pv (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p :: ps => p ^ f p * pv f ps

variable {c a b u v m k h g i j q t x y : Nat} {ps : List Nat} {f : Nat → Nat}

theorem split_pv (m : Nat) (f : Nat → Nat) (us : List Nat) :
    pv f us = pv (fun p => f p % m) us * (pv (fun p => f p / m) us) ^ m := by
  induction us with
  | nil => simp [pv]
  | cons p us ih =>
    rw [pv, pv, pv, ih, mul_pow]
    have hpow : p ^ (f p % m) * (p ^ (f p / m)) ^ m = p ^ f p := by
      rw [← pow_mul, Nat.mul_comm (f p / m) m, ← pow_add, Nat.mod_add_div]
    rw [← hpow]
    ac_rfl

def nextVal (a k m : Nat) (us : List Nat) (f : Nat → Nat) :=
  a * (pv (fun p => f p % m) us)^k

theorem higher (he : x = a * (pv f ps)^k) (m : Nat) :
    x = nextVal a k m ps f * (pv (fun p => f p / m) ps)^(k*m) := by
  unfold nextVal
  rw [he,split_pv m f ps,mul_pow, ← pow_mul, Nat.mul_comm m k,mul_assoc]

theorem replacePow (hr : c*u ≡ c*v [MOD q]) (n : Nat) :
    c*u^n ≡ c*v^n [MOD q] := by
  induction n with
  | zero => simp only [pow_zero]; exact Nat.ModEq.refl _
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    refine (ih.mul_right _).trans ?_
    rw [mul_assoc, mul_comm (v^n) u, ← mul_assoc, mul_assoc c (v^n) v, mul_comm (v^n) v, ← mul_assoc]
    exact hr.mul_right _

theorem turn_reduce (hr : g^m ≡ 1 [MOD q]) (n : Nat) :
    g^n ≡ g^(n%m) [MOD q] := by
  have r := (hr.pow (n/m)).mul_left (g^(n%m))
  rw [one_pow,mul_one, ← pow_mul, ← pow_add,Nat.mod_add_div] at r
  exact r

theorem rotated (hr : g^m ≡ 1 [MOD q]) (f tone : Nat → Nat)
    (ha : ∀ p ∈ ps, c*p^k ≡ c*g^(tone p) [MOD q]) :
    c * (pv f ps)^k ≡ c * g^(shade m f tone ps) [MOD q] := by
  induction ps with
  | nil => simp only [shade,pv,one_pow,pow_zero]; exact Nat.ModEq.refl _
  | cons p ps ih =>
    rw [pv,mul_pow,← pow_mul,Nat.mul_comm (f p) k,pow_mul,← mul_assoc]
    have hp := replacePow (ha p (.head _)) (f p)
    have hp' := ((turn_reduce hr (f p)).pow (tone p)).mul_left c
    rw [← pow_mul, Nat.mul_comm (f p) (tone p), pow_mul, ← pow_mul g (f p % m) (tone p)] at hp'
    refine ((hp.trans hp').mul_right _).trans ?_
    rw [mul_assoc, mul_comm (g^_), ← mul_assoc]
    refine ((ih (fun z hz => ha z (.tail _ hz))).mul_right _).trans ?_
    rw [mul_assoc, mul_comm (g^_), ← pow_add, shade]
    exact (turn_reduce hr _).mul_left _

theorem active_dvd (ht : t ∈ ps) (hf : f t ≠ 0) : t ∣ pv f ps := by
  induction ps with
  | nil => cases ht
  | cons p ps ih =>
    rw [pv]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ hf) _
    · exact dvd_mul_of_dvd_right (ih ht) _

/-- When t divides the old product, an additional factor t can force
zero modulo a new power of t. The other primes preserve this residue. -/
theorem special_case (he : x = a * (pv f ps)^k)
    (hd : t ∣ a) (hz : t^(k+1) ≡ 0 [MOD q])
    (hs : ∀ p ∈ ps, p ≠ t → t*p^k ≡ t [MOD q])
    {tone : Nat → Nat} (ht : ∀ p ∈ ps, p ≠ t → tone p = 0) (m : Nat) :
    (shade m f tone ps = 0 ∧ x ≡ a [MOD q]) ∨ x ≡ 0 [MOD q] := by
  by_cases act : t ∈ ps ∧ f t ≠ 0
  · right
    rw [he]
    apply Nat.modEq_zero_iff_dvd.mpr
    have hdiv := Nat.modEq_zero_iff_dvd.mp hz
    rw [pow_succ, mul_comm] at hdiv
    exact hdiv.trans (Nat.mul_dvd_mul hd (pow_dvd_pow_of_dvd (active_dvd act.1 act.2) k))
  left
  rw [he]
  clear he
  induction ps with
  | nil => rw [shade,pv,one_pow,mul_one]; exact ⟨rfl, Nat.ModEq.refl _⟩
  | cons p ps ih =>
    obtain ⟨e,r⟩ := ih (fun z hz => hs z (.tail _ hz))
      (fun z hz => ht z (.tail _ hz)) (fun h => act ⟨.tail _ h.1,h.2⟩)
    rw [pv,mul_pow, ← pow_mul, Nat.mul_comm (f p) k,pow_mul,← mul_assoc,shade,e,Nat.add_zero]
    by_cases h : p = t
    · subst p
      have hf : f t = 0 := by
        by_contra ne
        exact act ⟨.head _,ne⟩
      rw [hf,Nat.zero_mod,Nat.zero_mul,Nat.zero_mod,pow_zero,mul_one]
      exact ⟨rfl,r⟩
    rw [ht p (.head _) h,Nat.mul_zero,Nat.zero_mod]
    refine ⟨rfl, ?_⟩
    have hb : a*(p^k) ≡ a*1 [MOD q] := by
      obtain ⟨b,rfl⟩ := hd
      rw [mul_one, mul_comm t b,mul_assoc]
      exact (hs p (.head _) h).mul_left _
    have hh := replacePow hb (f p)
    rw [one_pow,mul_one] at hh
    exact (hh.mul_right _).trans r

end LiftGrid12p

namespace LiftGrid12p

structure Data where
  ps : List Nat
  gap : Nat
  base : Nat

/-- Powers are read modulo q. The residue g is the multiplier for one
step of the rotation. For an exceptional prime t the extra exponent of
t can force zero. The fields u,v encode the choices of the multipliers.
The final three fields encode the allowed pairs. -/
structure Rule where
  q : Nat
  h : Nat
  t : Nat
  g : Nat
  u : Nat
  v : Nat
  s : Nat
  tags : Nat
  bits : Nat

def Rule.mark (r : Rule) (p : Nat) :=
  bif flag r.u p then 1 else bif flag r.v p then 2 else 0

def Rule.bad (r : Rule) (a : Nat) :=
  !(Nat.beq r.t 0) && Nat.beq (Nat.mod a r.t) 0

def Rule.tone (r : Rule) (a : Nat) : Nat → Nat :=
  bif r.bad a then (fun p => bif Nat.beq p r.t then 1 else 0) else r.mark

def Rule.Rotates (d : Data) (k m : Nat) (r : Rule) : Prop :=
  0 < r.q ∧ 0 < r.h ∧ r.q ∣ d.base ∧ r.g^m ≡ 1 [MOD r.q] ∧
  (∀ p ∈ d.ps, r.mark p < m ∧
    ((r.t = 0 ∨ p ≠ r.t) → p*p^(k*r.h) ≡ p*r.g^(r.mark p) [MOD r.q])) ∧
  (r.t = 0 ∨ (r.h = 1 ∧ r.t ∣ r.q ∧ r.t^(k+1) ≡ 0 [MOD r.q] ∧
    ∀ p ∈ d.ps, p ≠ r.t → r.t*p^k ≡ r.t [MOD r.q]))

def Rule.View (r : Rule) (a i x : Nat) : Prop :=
  if r.bad a then (i = 0 ∧ x ≡ a [MOD r.q]) ∨ x ≡ 0 [MOD r.q]
  else x^r.h ≡ a^r.h * r.g^i [MOD r.q]

def Based (d : Data) (us : List Nat) (a : Nat) :=
  ∀ p ∈ us, p ∈ d.ps ∧ p ∣ a

variable {r : Rule} {k m a x p : Nat} {d : Data} {us : List Nat} {f : Nat → Nat}

theorem Rule.bad_eq : r.bad a = true ↔ r.t ≠ 0 ∧ r.t ∣ a := by
  unfold bad
  rw [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq]
  change (Nat.beq r.t 0 = false ∧ a % r.t = 0) ↔ _
  simp only [Bool.eq_false_iff, ne_eq, Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]

theorem Rule.Rotates.bound (hr : Rule.Rotates d k m r) (hm : Base m) (a : Nat) (hp : p ∈ d.ps) :
    r.tone a p < m := by
  unfold tone
  cases r.bad a
  · exact (hr.2.2.2.2.1 p hp).1
  · change (bif Nat.beq p r.t then 1 else 0) < m
    cases Nat.beq p r.t <;> rcases hm with rfl | rfl <;> decide

theorem Rule.Rotates.view (hr : Rule.Rotates d k m r) (ha : Based d us a)
    (he : x = a * (pv f us)^k) :
    r.View a (shade m f (r.tone a) us) x := by
  obtain ⟨_, hh, _, hg, hp, hs⟩ := hr
  unfold View
  split
  · rename_i hb
    obtain ⟨ht,hd⟩ := Rule.bad_eq.mp hb
    obtain ⟨_,_,hz,hf⟩ := hs.resolve_left ht
    apply special_case he hd hz (fun p h => hf p (ha p h).1)
    intro p _ hne
    unfold Rule.tone
    simp [hb,show Nat.beq p r.t = false from Bool.eq_false_iff.mpr (fun e => hne (Nat.beq_eq.mp e))]
  · rename_i hb
    rw [he,mul_pow,← pow_mul]
    apply rotated hg
    intro p h
    obtain ⟨hin,hda⟩ := ha p h
    have ok : r.t = 0 ∨ p ≠ r.t := by
      by_cases ht : r.t = 0
      · exact .inl ht
      exact .inr fun e => hb (Rule.bad_eq.mpr ⟨ht,e ▸ hda⟩)
    have z := (hp p hin).2 ok
    obtain ⟨b,hb'⟩ := dvd_pow hda hh.ne'
    have ee := Bool.eq_false_iff.mpr hb
    rw [hb',Nat.mul_comm p b,Nat.mul_assoc,Nat.mul_assoc]
    simp only [Rule.tone,ee,cond_false]
    exact z.mul_left _

def smallPower (z h q : Nat) : Nat :=
  bif Nat.ble h 6000 then Nat.pow z h else
    Nat.mul (Nat.pow (Nat.mod (Nat.pow z 197) q) (Nat.div h 197)) (Nat.pow z (Nat.mod h 197))

theorem smallPower_ok (z h q : Nat) : smallPower z h q ≡ z^h [MOD q] := by
  unfold smallPower
  cases Nat.ble h 6000 with
  | true => exact Nat.ModEq.refl _
  | false =>
    change ((z ^ 197) % q) ^ (h / 197) * z ^ (h % 197) ≡ z ^ h [MOD q]
    have hx : (z ^ 197) % q ≡ z ^ 197 [MOD q] := Nat.mod_mod _ _
    refine ((hx.pow (h / 197)).mul_right (z ^ (h % 197))).trans ?_
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]

def Rule.value (r : Rule) (a : Nat) :=
  Nat.mod (smallPower (Nat.mod a r.q) r.h r.q) r.q

theorem Rule.value_eq (r : Rule) (a : Nat) : r.value a = a ^ r.h % r.q := by
  change smallPower (a % r.q) r.h r.q % r.q = _
  rw [show smallPower (a % r.q) r.h r.q % r.q = (a % r.q)^r.h % r.q from smallPower_ok _ _ _,
    ← Nat.pow_mod]

end LiftGrid12p

namespace LiftGrid12p

variable {r : Rule} {d : Data} {m a b x y k i j z t : Nat}

/-- A table may put different residues in the same slot. It need only
accept every attainable pair. When no table is given, compare directly. -/
def Rule.tag (r : Rule) (v : Nat) :=
  bif Nat.beq r.tags 0 then Nat.mod v r.s
  else Nat.mod (Nat.shiftRight r.tags (Nat.mul 8 v)) 256

def Rule.table (r : Rule) (m u v : Nat) :=
  let index := Nat.add (Nat.mul (r.tag u) r.s) (r.tag v)
  Nat.shiftRight r.bits (Nat.mul (Nat.mul m m) index)

def Rule.unwind (r : Rule) (m v i : Nat) :=
  Nat.mod (Nat.mul (r.value v) (Nat.pow r.g (Nat.sub m i))) r.q

def Rule.cmp (r : Rule) (a b e : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.mul a (Nat.pow r.g e)) r.q) b

def Rule.direct (r : Rule) (m u v : Nat) :=
  bif Nat.beq m 2 then
    Nat.lor (bif r.cmp u v 0 then 9 else 0) (bif r.cmp u v 1 then 6 else 0)
  else
    Nat.lor (bif r.cmp u v 0 then 273 else 0)
      (Nat.lor (bif r.cmp u v 1 then 98 else 0) (bif r.cmp u v 2 then 140 else 0))

def Rule.raw (r : Rule) (m a b : Nat) :=
  bif Nat.beq r.s 0 then r.direct m (r.value a) (r.value b)
  else r.table m (r.value a) (r.value b)

def Rule.code (r : Rule) (m a b : Nat) :=
  Nat.mod (r.raw m a b) (Nat.shiftLeft 1 (Nat.mul m m))

theorem Rule.code_lt : r.code m a b < 2^(m*m) := by
  change r.raw m a b % ((1:Nat) <<< (m*m)) < _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem Rule.normal (ht : r.t = 0) (hv : r.View a i x) :
    x^r.h ≡ a^r.h * r.g^i [MOD r.q] := by
  have hn : ¬ r.bad a = true := fun h => (Rule.bad_eq.mp h).1 ht
  simpa only [View,if_neg hn] using hv

theorem Rule.undo (hg : r.g^m ≡ 1 [MOD r.q]) (hi : i < m)
    (hv : x^r.h ≡ a^r.h*r.g^i [MOD r.q]) (hx : x ≡ z [MOD r.q]) :
    r.value a = r.unwind m z i := by
  have t := ((hx.symm.pow r.h).trans hv).mul_right (r.g^(m-i))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi.le] at t
  have t' := t.trans (hg.mul_left (a^r.h))
  rw [mul_one] at t'
  change r.value a = r.value z * r.g^(m-i) % r.q
  rw [value_eq, value_eq, Nat.mod_mul_mod]
  exact t'.symm

theorem Rule.cmp_true (hg : r.g^m ≡ 1 [MOD r.q]) (hj : j < m)
    (he : a^r.h * r.g^i ≡ b^r.h * r.g^j [MOD r.q]) :
    r.cmp (r.value a) (r.value b) ((i+(m-j))%m) = true := by
  have ht := he.mul_right (r.g^(m-j))
  rw [mul_assoc, mul_assoc (b^r.h), ← pow_add, ← pow_add, Nat.add_sub_of_le hj.le] at ht
  have h := (((turn_reduce hg (i+(m-j))).symm.mul_left _).trans ht).trans (hg.mul_left _)
  rw [mul_one] at h
  unfold cmp
  rw [Nat.beq_eq,value_eq,value_eq]
  change (a^r.h%r.q) * r.g^((i+(m-j))%m) % r.q = _
  rw [Nat.mod_mul_mod]
  exact h

theorem Rule.direct_mem (hm : Base m) (hi : i < m) (hj : j < m)
    (h : r.cmp a b ((i+(m-j))%m) = true) :
    Has (r.direct m a b) (i+m*j) := by
  rcases hm with rfl | rfl
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change r.cmp a b 0 = true at h
      unfold direct
      rw [h]
      exact Has.left (by rfl) _
    · change r.cmp a b 1 = true at h
      unfold direct
      rw [h]
      exact Has.right (by rfl) _
    · change r.cmp a b 1 = true at h
      unfold direct
      rw [h]
      exact Has.right (by rfl) _
    · change r.cmp a b 0 = true at h
      unfold direct
      rw [h]
      exact Has.left (by rfl) _
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      first
      | (change r.cmp a b 0 = true at h; unfold direct; rw [h]; exact Has.left (by rfl) _)
      | (change r.cmp a b 1 = true at h; unfold direct; rw [h]; exact Has.right (Has.left (by rfl) _) _)
      | (change r.cmp a b 2 = true at h; unfold direct; rw [h]; exact Has.right (Has.right (by rfl) _) _)

def Ordinary (d : Data) (m : Nat) (r : Rule) :=
  ∀ z ∈ List.range r.q, ∀ i ∈ List.range m, ∀ j ∈ List.range m,
    flag (r.table m (r.unwind m (z+d.gap) i) (r.unwind m z j)) (i+m*j) = true

theorem ordinary_sound (hr : Rule.Rotates d k m r) (ht : r.t = 0)
    (hv : if r.s = 0 then r.q ∣ d.gap else Ordinary d m r)
    (hm : Base m) (hi : i < m) (hj : j < m)
    (ha : r.View a i x) (hb : r.View b j y) (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (r.raw m a b) (i+m*j) := by
  obtain ⟨hq,_,hd,hg,_⟩ := hr
  have hx := Rule.normal ht ha
  have hy := Rule.normal ht hb
  have hs := hc.of_dvd hd
  unfold Rule.raw
  by_cases eq : r.s = 0
  · rw [if_pos eq] at hv
    rw [show Nat.beq r.s 0 = true from Nat.beq_eq.mpr eq]
    apply Rule.direct_mem hm hi hj
    have hw := (Nat.modEq_zero_iff_dvd.mpr hv).add_left y
    rw [add_zero] at hw
    exact Rule.cmp_true hg hj (hx.symm.trans (((hs.trans hw).pow r.h).trans hy))
  · rw [if_neg eq] at hv
    have hy' : y ≡ y % r.q [MOD r.q] := (Nat.mod_mod _ _).symm
    rw [show Nat.beq r.s 0 = false from Bool.eq_false_iff.mpr (fun h => eq (Nat.beq_eq.mp h)),
      Rule.undo hg hi hx (hs.trans (hy'.add_right d.gap)), Rule.undo hg hj hy hy']
    exact flag_iff.mp (hv _ (List.mem_range.mpr (Nat.mod_lt y hq))
      _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj))

end LiftGrid12p

namespace LiftGrid12p

variable {r : Rule} {d : Data} {a b k m i j x y : Nat}

def Rule.project (r : Rule) (u i : Nat) :=
  if u % r.t = 0 then (if i = 0 then u else 0) else u * r.g^i

def Exceptional (d : Data) (m : Nat) (r : Rule) :=
  ∀ u ∈ List.range r.q, ∀ v ∈ List.range r.q, ∀ i ∈ List.range m, ∀ j ∈ List.range m,
    (r.project u i ≡ r.project v j + d.gap [MOD r.q] ∨
     (r.t ∣ u ∧ 0 ≡ r.project v j + d.gap [MOD r.q]) ∨
     (r.t ∣ v ∧ r.project u i ≡ d.gap [MOD r.q])) →
    flag (r.table m u v) (i+m*j) = true

theorem Rule.shown (ht : r.t ≠ 0) (hd : r.t ∣ r.q) (hh : r.h = 1)
    (hv : r.View a i x) :
    x ≡ r.project (a % r.q) i [MOD r.q] ∨
      (r.t ∣ a % r.q ∧ x ≡ 0 [MOD r.q]) := by
  have he : a ≡ a % r.q [MOD r.q] := (Nat.mod_mod _ _).symm
  unfold View at hv
  unfold project
  rw [Nat.mod_mod_of_dvd _ hd]
  split at hv
  · rename_i hb
    have hp := (Rule.bad_eq.mp hb).2
    rcases hv with ⟨rfl,hv⟩ | hz
    · rw [if_pos (Nat.mod_eq_zero_of_dvd hp),if_pos rfl]
      exact .inl (hv.trans he)
    · exact .inr ⟨(he.dvd_iff hd).mp hp, hz⟩
  · rename_i hb
    have he' : a % r.t ≠ 0 := fun h =>
      hb (Rule.bad_eq.mpr ⟨ht,Nat.dvd_of_mod_eq_zero h⟩)
    rw [if_neg he']
    rw [hh,pow_one,pow_one] at hv
    exact .inl (hv.trans (he.mul_right _))

theorem exceptional_sound (hr : Rule.Rotates d k m r) (ht : r.t ≠ 0)
    (hv : r.s ≠ 0 ∧ Exceptional d m r)
    (hi : i < m) (hj : j < m) (ha : r.View a i x) (hb : r.View b j y)
    (hc : x ≡ y + d.gap [MOD d.base]) (hdg : ¬ r.q ∣ d.gap) :
    Has (r.raw m a b) (i+m*j) := by
  obtain ⟨hq,_,hd,_,_,hs⟩ := hr
  obtain ⟨hh,htq,_,_⟩ := hs.resolve_left ht
  unfold Rule.raw
  rw [show Nat.beq r.s 0 = false from Bool.eq_false_iff.mpr (fun h => hv.1 (Nat.beq_eq.mp h)),
    Rule.value_eq,Rule.value_eq,hh,pow_one,pow_one]
  apply flag_iff.mp
  apply hv.2 _ (List.mem_range.mpr (Nat.mod_lt a hq))
    _ (List.mem_range.mpr (Nat.mod_lt b hq)) _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj)
  rcases Rule.shown ht htq hh ha with h | ⟨ha',h⟩ <;>
    rcases Rule.shown ht htq hh hb with g | ⟨hb',g⟩ <;>
    have v := h.symm.trans ((hc.of_dvd hd).trans (g.add_right d.gap))
  · exact .inl v
  · rw [zero_add] at v
    exact .inr (.inr ⟨hb',v⟩)
  · exact .inr (.inl ⟨ha',v⟩)
  · rw [zero_add] at v
    exact (hdg (Nat.modEq_zero_iff_dvd.mp v.symm)).elim

def Rule.Good (d : Data) (k m : Nat) (r : Rule) :=
  Rule.Rotates d k m r ∧
  if r.t = 0 then (if r.s = 0 then r.q ∣ d.gap else Ordinary d m r)
  else (r.s ≠ 0 ∧ Exceptional d m r) ∧ ¬ r.q ∣ d.gap

theorem Rule.Good.has (hr : Rule.Good d k m r) (hm : Base m) (hi : i < m) (hj : j < m)
    (ha : r.View a i x) (hb : r.View b j y) (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (r.code m a b) (i+m*j) := by
  obtain ⟨hs,ht⟩ := hr
  apply Has.low
  · split at ht
    · rename_i he
      exact ordinary_sound hs he ht hm hi hj ha hb hc
    · rename_i he
      exact exceptional_sound hs he ht.1 hi hj ha hb hc ht.2
  · change i+m*j < m*m
    rcases hm with rfl | rfl <;> omega

/-- One bit for every combination of digits. A genuine pair keeps
its bit through every test. -/
def mask (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :=
  pick m (width m us vs) (r.code m a b)
    (leftSide m us vs (r.tone a)) (rightSide m us vs (r.tone b))

def sieve (m : Nat) (us vs : List Nat) (a b : Nat) : Nat → List Rule → Nat
  | z, [] => z
  | z, r::rs => bif Nat.beq z 0 then 0 else sieve m us vs a b (Nat.land z (mask m us vs a b r)) rs

theorem sieve_mem {us vs : List Nat} {f g : Nat → Nat} {rs : List Rule} {z : Nat}
    (hm : Base m) (hr : ∀ r ∈ rs, Rule.Good d k m r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z (pos m us vs f g)) :
    Has (sieve m us vs a b z rs) (pos m us vs f g) := by
  induction rs generalizing z with
  | nil => exact hz
  | cons r rs ih =>
    have h := hr r (.head _)
    obtain ⟨hl,hr'⟩ := sides_mem hm f g
      (fun p hp => h.1.bound hm a (hu p hp).1)
      (fun p hp => h.1.bound hm b (hv p hp).1)
    have H := h.has hm (shade_lt hm f _ us) (shade_lt hm g _ vs)
      (h.1.view hu hx) (h.1.view hv hy) hc
    rw [sieve,show Nat.beq z 0 = false from
        Bool.eq_false_iff.mpr (fun h => hz.ne (Nat.beq_eq.mp h)),cond_false]
    exact ih (fun t ht => hr t (.tail _ ht)) (hz.both
      (pick_mem hm (shade_lt hm _ _ _) (shade_lt hm _ _ _) hl hr' Rule.code_lt H))

end LiftGrid12p

namespace LiftGrid12p

/-- Traverse the most significant places first. A zero mask discharges
an entire subtree, including all choices of the remaining digits. -/
def rank (m : Nat) (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => span m ps * (f p % m) + rank m f ps

variable {m n a z i k p : Nat} {ps us vs : List Nat} {f g : Nat → Nat}

theorem addr_snoc (m : Nat) (f : Nat → Nat) (ps : List Nat) (p : Nat) :
    addr m f (ps ++ [p]) = span m ps * (f p % m) + addr m f ps := by
  induction ps with
  | nil => simp [addr,span]
  | cons x xs ih =>
    rw [List.cons_append,addr,addr,ih,span_cons,Nat.mul_add,← Nat.mul_assoc]
    omega

theorem rank_reverse (m : Nat) (f : Nat → Nat) (ps : List Nat) :
    rank m f ps = addr m f ps.reverse := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [rank,List.reverse_cons,addr_snoc,ih]
    simp only [span,List.length_reverse]

theorem pv_snoc (f : Nat → Nat) (ps : List Nat) (p : Nat) :
    pv f (ps ++ [p]) = p^f p * pv f ps := by
  induction ps with
  | nil => rfl
  | cons q ps ih => rw [List.cons_append,pv,ih,pv]; ac_rfl

theorem pv_reverse (f : Nat → Nat) (ps : List Nat) : pv f ps.reverse = pv f ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.reverse_cons,pv_snoc,ih,pv]

def scan (m k n : Nat) (next : Nat → Nat → Bool) : List Nat → Nat → Nat → Bool
  | [], a, z => Nat.beq z 0 || next a z
  | p::ps, a, z =>
    Nat.beq z 0 ||
    let w := Nat.mul n (span m ps)
    let hi := Nat.shiftRight z w
    let lim := full w
    let b := Nat.mul a (Nat.pow p k)
    scan m k n next ps a (Nat.land z lim) &&
      (bif Nat.beq m 2 then scan m k n next ps b hi
       else scan m k n next ps b (Nat.land hi lim) &&
        scan m k n next ps (Nat.mul b (Nat.pow p k)) (Nat.shiftRight hi w))

theorem scan_has {next : Nat → Nat → Bool} (hm : Base m) (hi : i < n)
    (hz : Has z (n*rank m f ps+i)) (he : scan m k n next ps a z = true) :
    ∃ t, Has t i ∧ next (nextVal a k m ps f) t = true := by
  induction ps generalizing a z with
  | nil =>
    rw [rank,Nat.mul_zero,Nat.zero_add] at hz
    rw [scan,Bool.or_eq_true,Nat.beq_eq] at he
    refine ⟨z,hz,?_⟩
    rw [nextVal,pv,one_pow,mul_one]
    exact he.resolve_left hz.ne
  | cons p ps ih =>
    rw [scan,Bool.or_eq_true,Nat.beq_eq] at he
    have h := he.resolve_left hz.ne
    rw [Bool.and_eq_true] at h
    have hlt : n*rank m f ps+i < n*span m ps := by
      have h' := addr_lt hm f ps.reverse
      rw [← rank_reverse] at h'
      simp only [span,List.length_reverse] at h'
      have hh := Nat.mul_le_mul_left n (show rank m f ps + 1 ≤ span m ps from h')
      rw [Nat.mul_succ] at hh
      omega
    rw [rank,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc] at hz
    rw [nextVal,pv,mul_pow,← Nat.mul_assoc]
    have hd := Nat.mod_lt (f p) hm.pos
    rcases hm with rfl | rfl
    · rcases (show f p % 2 = 0 ∨ f p % 2 = 1 by omega) with h0 | h1
      · rw [h0,Nat.mul_zero,Nat.zero_add] at hz
        rw [h0,pow_zero,one_pow,mul_one]
        exact ih (hz.both (full_has hlt)) h.1
      · rw [h1,Nat.mul_one] at hz
        rw [h1,pow_one]
        exact ih (Has.back hz) h.2
    · rcases (show f p % 3 = 0 ∨ f p % 3 = 1 ∨ f p % 3 = 2 by omega) with h0 | h1 | h2
      · rw [h0,Nat.mul_zero,Nat.zero_add] at hz
        rw [h0,pow_zero,one_pow,mul_one]
        exact ih (hz.both (full_has hlt)) h.1
      · rw [h1,Nat.mul_one] at hz
        rw [h1,pow_one]
        have hh := h.2
        simp only [show Nat.beq 3 2 = false by rfl,cond_false,Bool.and_eq_true] at hh
        exact ih ((Has.back hz).both (full_has hlt)) hh.1
      · rw [h2,Nat.mul_two,Nat.add_assoc] at hz
        rw [h2,pow_two,mul_pow,← Nat.mul_assoc]
        have hh := h.2
        simp only [show Nat.beq 3 2 = false by rfl,cond_false,Bool.and_eq_true] at hh
        exact ih (Has.back (Has.back hz)) hh.2

def check (m k : Nat) (us vs : List Nat) (a b z : Nat) (next : Nat → Nat → Bool) :=
  scan m k (span m us)
    (fun v w => scan m k 1 (fun u _ => next u v) us.reverse a w) vs.reverse b z

theorem check_has {b : Nat} {next : Nat → Nat → Bool} (hm : Base m)
    (hz : Has z (pos m us vs f g)) (he : check m k us vs a b z next = true) :
    next (nextVal a k m us f) (nextVal b k m vs g) = true := by
  unfold pos at hz
  rw [Nat.add_comm] at hz
  have eq : rank m g vs.reverse = addr m g vs := by rw [rank_reverse,List.reverse_reverse]
  rw [← eq] at hz
  unfold check at he
  obtain ⟨u,hu,hh⟩ := scan_has hm (addr_lt hm f us) hz he
  have hg : nextVal b k m vs.reverse g = nextVal b k m vs g := by unfold nextVal; rw [pv_reverse]
  rw [hg] at hh
  have hx : Has u (1*rank m f us.reverse+0) := by
    rw [Nat.one_mul,Nat.add_zero,rank_reverse,List.reverse_reverse]
    exact hu
  obtain ⟨_,_,hc⟩ := scan_has hm Nat.zero_lt_one hx hh
  unfold nextVal at hc
  rw [pv_reverse] at hc
  exact hc

end LiftGrid12p

namespace LiftGrid12p

variable {d : Data} {us vs : List Nat}
  {m k a b x y : Nat} {f g : Nat → Nat}

theorem Based.next (ha : Based d us a) : Based d us (nextVal a k m us f) :=
  fun p hp => ⟨(ha p hp).1,dvd_mul_of_dvd_left (ha p hp).2 _⟩

end LiftGrid12p

namespace LiftGrid12p

/-- Two sets of residues, interchanged by the primes whose bits are set
in flips. Only the stated finite closure conditions are used. -/
structure Color where
  q : Nat
  omitP : Nat
  flips : Nat
  pos : Nat
  neg : Nat

structure Row where
  p : Nat
  col : Nat
  color : Color
  x : Bool
  y : Bool

def primes (us : List Row) := us.map Row.p

def Color.Fits (c : Color) (x : Nat) (b : Bool) : Prop :=
  Has (bif b then c.neg else c.pos) (x%c.q)

def Color.Good (d : Data) (c : Color) : Prop :=
  0 < c.q ∧ c.Fits 1 false ∧
    ∀ p ∈ d.ps, p ≠ c.omitP → ∀ z ∈ List.range c.q, ∀ b ∈ [false,true],
      c.Fits z b → c.Fits (p*z) (Bool.xor (flag c.flips p) b)

def parity (mask : Nat) : List Row → Nat
  | [] => 0
  | p::ps =>
    bif flag mask p.p then Nat.xor p.col (parity mask ps) else parity mask ps

def oddBit (n : Nat) := Nat.beq (Nat.mod n 2) 1

def Aligned (j : Nat) (f : Nat → Nat) (rs : List Row) :=
  ∀ r ∈ rs, r.col.testBit j = oddBit (f r.p)

def rich : List Row → Nat → Bool
  | [], v => !(Nat.beq v 0)
  | r::rs, v =>
    rich rs (Nat.land v r.col) && rich rs (Nat.land v (Nat.xor v r.col))

variable {d : Data} {c : Color} {v j z p x y : Nat} {b : Bool} {rs : List Row}
  {f : Nat → Nat}

theorem rich_sound (h : rich rs v = true) (f : Nat → Nat) :
    ∃ j, Has v j ∧ Aligned j f rs := by
  induction rs generalizing v with
  | nil =>
    rw [rich,Bool.not_eq_true',Bool.eq_false_iff] at h
    have h : v ≠ 0 := fun hv => h (Nat.beq_eq.mpr hv)
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h
    exact ⟨i,hi,by simp [Aligned]⟩
  | cons r rs ih =>
    rw [rich,Bool.and_eq_true] at h
    cases he : oddBit (f r.p) with
    | false =>
      obtain ⟨i,hi,ha⟩ := ih h.2
      change (v &&& (v ^^^ r.col)).testBit i = true at hi
      rw [Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true] at hi
      refine ⟨i,hi.1,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [he]
        have ht := hi.2
        simp [hi.1] at ht
        exact ht
      · exact ha s hs
    | true =>
      obtain ⟨i,hi,ha⟩ := ih h.1
      change (v &&& r.col).testBit i = true at hi
      rw [Nat.testBit_and,Bool.and_eq_true] at hi
      refine ⟨i,hi.1,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hi.2.trans he.symm
      · exact ha s hs

theorem Color.Fits.move (h : c.Fits x b) (e : x ≡ y [MOD c.q]) : c.Fits y b := by
  unfold Color.Fits at *
  rwa [← show x%c.q = y%c.q from e]

theorem Color.Good.step (h : c.Good d) (hp : p ∈ d.ps) (ho : p ≠ c.omitP)
    (hz : c.Fits z b) : c.Fits (p*z) (Bool.xor (flag c.flips p) b) := by
  have eq : z % c.q ≡ z [MOD c.q] := Nat.mod_mod z c.q
  exact (h.2.2 p hp ho _ (List.mem_range.mpr (Nat.mod_lt _ h.1)) b
    (by cases b <;> simp) (hz.move eq.symm)).move (eq.mul_left p)

theorem Color.Good.steps (h : c.Good d) (hp : p ∈ d.ps) (ho : p ≠ c.omitP)
    (hz : c.Fits z b) (n : Nat) :
    c.Fits (p^n*z) (bif flag c.flips p then Bool.xor (oddBit n) b else b) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; cases flag c.flips p <;> cases b <;> exact hz
  | succ n ih =>
    rw [pow_succ',Nat.mul_assoc]
    have hi := h.step hp ho ih
    have hn : oddBit (n+1) = !(oddBit n) := by
      apply Bool.eq_iff_iff.mpr
      simp only [oddBit,Nat.beq_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
      change (n+1)%2 = 1 ↔ ¬ n%2 = 1
      omega
    rw [hn]
    generalize flag c.flips p = t at hi ⊢
    generalize oddBit n = w at hi ⊢
    cases t <;> cases w <;> cases b <;> exact hi

theorem Color.Good.product (h : c.Good d) (ha : Aligned j f rs)
    (hp : ∀ r ∈ rs, r.p ∈ d.ps ∧ r.p ≠ c.omitP) :
    c.Fits (pv f (primes rs)) ((parity c.flips rs).testBit j) := by
  induction rs with
  | nil =>
    simp only [primes,List.map_nil,pv,parity,Nat.zero_testBit]
    exact h.2.1
  | cons r rs ih =>
    have m := hp r (.head _)
    have ht := ih (fun s hs => ha s (.tail _ hs)) (fun s hs => hp s (.tail _ hs))
    have hl := h.steps m.1 m.2 ht (f r.p)
    rw [← ha r (.head _)] at hl
    change c.Fits (r.p^f r.p * pv f (primes rs)) _
    rw [parity]
    generalize flag c.flips r.p = u at hl ⊢
    cases u
    · exact hl
    · simp only [cond_true]
      change c.Fits _ ((r.col ^^^ parity c.flips rs).testBit j)
      rw [Nat.testBit_xor]
      exact hl

end LiftGrid12p

namespace LiftGrid12p

def aim (all v : Nat) (neg : Bool) : Nat := bif neg then v else Nat.xor all v

def constrain (all : Nat) (left : Bool) (us : List Row) : List Row → Nat → Nat
  | [], m => m
  | p::ps, m => bif Nat.beq m 0 then 0 else
    constrain all left us ps
      (Nat.land m (aim all (parity p.color.flips us) (bif left then p.x else p.y)))

def Row.goal (r : Row) (d : Data) (left : Bool) (a : Nat) : Prop :=
  if left then a ≡ d.gap [MOD r.p] else 0 ≡ a + d.gap [MOD r.p]

def Row.Good (d : Data) (r : Row) : Prop :=
  r.p ∈ d.ps ∧ r.p ∣ d.base ∧ ¬r.p ∣ d.gap ∧ r.color.q = r.p ∧
  r.color.omitP = r.p ∧ r.color.Good d ∧
  ∀ a ∈ List.range r.p, ∀ b ∈ [false,true], r.color.Fits a b →
    ∀ left ∈ [false,true], r.goal d left a → b = (bif left then r.x else r.y)

structure Side (d : Data) (j : Nat) (f : Nat → Nat) (rs : List Row) (x : Nat) : Prop where
  sound : ∀ r ∈ rs, r.Good d ∧ 0 < f r.p
  bits : Aligned j f rs
  product : x = pv f (primes rs)

variable {d : Data} {r : Row} {all j x y v z p : Nat} {b left : Bool}
  {us vs rs : List Row} {f g : Nat → Nat}

theorem aim_bit (ha : Has all j) (v : Nat) (t : Bool) :
    (aim all v t).testBit j = (v.testBit j == t) := by
  cases t
  · change (all ^^^ v).testBit j = _
    rw [Nat.testBit_xor,show all.testBit j = true from ha]
    cases v.testBit j <;> rfl
  · change v.testBit j = _
    cases v.testBit j <;> rfl

theorem Has.aim_of (ha : Has all j) (h : v.testBit j = b) : Has (aim all v b) j := by
  unfold Has
  rw [aim_bit ha,h,beq_self_eq_true]

theorem Side.dvd (hx : Side d j f us x) (hr : r ∈ us) : r.p ∣ x := by
  rw [hx.product]
  exact active_dvd (List.mem_map.mpr ⟨_,hr,rfl⟩) (hx.sound r hr).2.ne'

theorem Side.fits {c : Color} (hx : Side d j f us x) (hc : c.Good d)
    (ho : ∀ r ∈ us, r.p ≠ c.omitP) :
    c.Fits x ((parity c.flips us).testBit j) := by
  rw [hx.product]
  exact hc.product hx.bits (fun r hr => ⟨(hx.sound r hr).1.1,ho r hr⟩)

theorem Row.Good.force (hr : r.Good d) (hc : r.goal d left x)
    (hx : Side d j f us x) :
    (parity r.color.flips us).testBit j = (bif left then r.x else r.y) := by
  obtain ⟨_,_,hgap,hq,ho,hv,hs⟩ := hr
  have ht : ¬r.p ∣ x := by
    intro hp
    apply hgap
    unfold Row.goal at hc
    split at hc
    · exact (hc.dvd_iff (dvd_refl _)).mp hp
    · exact (Nat.dvd_add_right hp).mp (Nat.modEq_zero_iff_dvd.mp hc.symm)
  have hd := hx.fits hv (fun s h he => ht ((he.trans ho) ▸ hx.dvd h))
  have he : x % r.p ≡ x [MOD r.p] := Nat.mod_mod _ _
  refine hs (x % r.p) (List.mem_range.mpr (Nat.mod_lt _ (hq ▸ hv.1))) _
    (by cases (parity r.color.flips us).testBit j <;> simp)
    (hd.move (by rw [hq]; exact he.symm)) left (by cases left <;> simp) ?_
  unfold Row.goal at hc ⊢
  split at hc <;> rename_i e <;> simp only [e,if_true]
  · exact he.trans hc
  · exact hc.trans (he.symm.add_right _)

theorem constrain_mem (ha : Has all j) (hx : Side d j f us x)
    (h : ∀ r ∈ rs, r.Good d ∧ r.goal d left x) (hz : Has z j) :
    Has (constrain all left us rs z) j := by
  induction rs generalizing z with
  | nil => exact hz
  | cons r rs ih =>
    obtain ⟨hr,hg⟩ := h r (.head _)
    rw [constrain, show Nat.beq z 0 = false from
      Bool.eq_false_iff.mpr (fun h => hz.ne (Nat.beq_eq.mp h)),cond_false]
    exact ih (fun s hs => h s (.tail _ hs)) (hz.both (ha.aim_of (hr.force hg hx)))

theorem single_left (_hx : Side d j f us x) (hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    ∀ r ∈ vs, r.Good d ∧ r.goal d true x := by
  intro r hr
  have h := (hy.sound r hr).1
  have hz := Nat.modEq_zero_iff_dvd.mpr (hy.dvd hr)
  refine ⟨h,?_⟩
  change x ≡ d.gap [MOD r.p]
  exact (hc.of_dvd h.2.1).trans (by simpa only [zero_add] using hz.add_right d.gap)

theorem single_right (hx : Side d j f us x) (_hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    ∀ r ∈ us, r.Good d ∧ r.goal d false y := by
  intro r hr
  have h := (hx.sound r hr).1
  exact ⟨h,(Nat.modEq_zero_iff_dvd.mpr (hx.dvd hr)).symm.trans (hc.of_dvd h.2.1)⟩

end LiftGrid12p

namespace LiftGrid12p

def member (p : Nat) (us : List Row) : Bool := us.any fun q => Nat.beq p q.p
def away (p : Nat) (us vs : List Row) := !(member p us || member p vs)

def line (all : Nat) (us vs : List Row) (r : Row) (n : Bool) :=
  Nat.land (aim all (parity r.color.flips us) n) (aim all (parity r.color.flips vs) r.x)

/-- For a missing prime, neither side vanishes modulo that prime.
The modulus 3 determines both colors. The modulus 5 forbids a pair. -/
def Row.Pair (d : Data) (includeLine : Bool) (r : Row) : Prop :=
  r.Good d ∧ ∀ a ∈ List.range r.p, ∀ b ∈ List.range r.p,
    ∀ e ∈ [false,true], ∀ f ∈ [false,true], r.color.Fits a e → r.color.Fits b f →
      a ≡ b + d.gap [MOD r.p] →
      (if includeLine then e = r.y ∧ f = r.x else ¬ (e = r.x ∧ f = r.x))

def pairTest (all : Nat) (us vs : List Row) (r : Row) (incl : Bool) (v : Nat) :=
  bif away r.p us vs then
    Nat.land v (bif incl then line all us vs r r.y else Nat.xor all (line all us vs r r.x))
  else v

variable {d : Data} {r : Row} {all j x y v p : Nat} {b incl : Bool}
  {us vs : List Row} {f g : Nat → Nat}

theorem missing (h : member p us = false) : ∀ r ∈ us, r.p ≠ p := by
  intro r hr e
  have hm : member p us = true := List.any_eq_true.mpr ⟨r,hr,Nat.beq_eq.mpr e.symm⟩
  exact Bool.noConfusion (h.symm.trans hm)

theorem line_bit (ha : Has all j) :
    Has (line all us vs r b) j ↔
    (parity r.color.flips us).testBit j = b ∧ (parity r.color.flips vs).testBit j = r.x := by
  change (_ &&& _ : Nat).testBit j = true ↔ _
  rw [Nat.testBit_and,Bool.and_eq_true,aim_bit ha,aim_bit ha,beq_iff_eq,beq_iff_eq]

theorem Has.negative (ha : Has all j) (h : ¬Has v j) : Has (Nat.xor all v) j := by
  change (all ^^^ v).testBit j = true
  rw [Nat.testBit_xor,show all.testBit j = true from ha,show v.testBit j = false from Bool.eq_false_iff.mpr h]
  rfl

theorem pair_mem (ha : Has all j) (hx : Side d j f us x) (hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) (hr : r.Pair d incl) (hv : Has v j) :
    Has (pairTest all us vs r incl v) j := by
  unfold pairTest
  cases he : away r.p us vs
  · exact hv
  rw [away,Bool.not_eq_true',Bool.or_eq_false_iff] at he
  obtain ⟨⟨_,hd,_,hq,ho,hv',_⟩,hrel⟩ := hr
  have pos : 0 < r.p := hq ▸ hv'.1
  have ex : x ≡ x % r.p [MOD r.p] := (Nat.mod_mod _ _).symm
  have ey : y ≡ y % r.p [MOD r.p] := (Nat.mod_mod _ _).symm
  have fx := hx.fits hv' (by rw [ho]; exact missing he.1)
  have fy := hy.fits hv' (by rw [ho]; exact missing he.2)
  have h := hrel _ (List.mem_range.mpr (Nat.mod_lt x pos)) _ (List.mem_range.mpr (Nat.mod_lt y pos))
    _ (by cases (parity r.color.flips us).testBit j <;> simp)
    _ (by cases (parity r.color.flips vs).testBit j <;> simp)
    (fx.move (by rw [hq]; exact ex)) (fy.move (by rw [hq]; exact ey))
    (ex.symm.trans ((hc.of_dvd hd).trans (ey.add_right _)))
  apply hv.both
  cases incl
  · exact ha.negative (fun e => h ((line_bit ha).mp e))
  · exact (line_bit ha).mpr h

end LiftGrid12p

namespace LiftGrid12p

structure Octet where
  two : Row
  low : Color
  high : Color

def tail8 (d : Data) (t : Nat) := (t + 8 - d.gap%8)%8
def low8 (d : Data) (t : Nat) := Nat.beq (tail8 d t % 4) 3
def high8 (d : Data) (t : Nat) :=
  Nat.beq (tail8 d t) 3 || Nat.beq (tail8 d t) 5

def expected (d : Data) (all b c t : Nat) :=
  Nat.land (aim all b (low8 d t)) (aim all c (high8 d t))

def octTest (d : Data) (all twos a b c : Nat) :=
  Nat.lor (expected d all b c 0)
    (Nat.lor (Nat.land (Nat.xor all twos) (expected d all b c 4))
      (Nat.land twos (Nat.lor (Nat.land a (expected d all b c 6))
        (Nat.land (Nat.xor all a) (expected d all b c 2)))))

def Octet.Good (d : Data) (o : Octet) :=
  o.two.p = 2 ∧ 8 ∣ d.base ∧
  o.low.Good d ∧ o.low.q = 8 ∧ o.low.omitP = 2 ∧ flag o.low.flips 2 = false ∧
  o.high.Good d ∧ o.high.q = 8 ∧ o.high.omitP = 2 ∧
  ∀ u ∈ List.range 8, ∀ v ∈ List.range 8, ∀ a ∈ [false,true], ∀ b ∈ [false,true], ∀ c ∈ [false,true],
    o.low.Fits u a → o.low.Fits v b → o.high.Fits v c →
    (0 ≡ v + d.gap [MOD 8] → b = low8 d 0 ∧ c = high8 d 0) ∧
    (4*u ≡ v + d.gap [MOD 8] → b = low8 d 4 ∧ c = high8 d 4) ∧
    (2*u ≡ v + d.gap [MOD 8] →
      b = low8 d (bif a then 6 else 2) ∧ c = high8 d (bif a then 6 else 2))

def Tail (two : Row) (us : List Row) : Prop :=
  ∃ ls, us = ls ++ [two] ∧ ∀ r ∈ ls, r.p ≠ 2

variable {d : Data} {o : Octet} {all j x y v t a b c : Nat}
  {us vs : List Row} {f g : Nat → Nat}

theorem parity_snoc {r : Row} (ht : flag t r.p = false) (ls : List Row) :
    parity t (ls++[r]) = parity t ls := by
  induction ls with
  | nil => simp only [List.nil_append,parity,ht,cond_false]
  | cons p ls ih => rw [List.cons_append,parity,parity,ih]

theorem expected_ok (ha : Has all j)
    (h : b.testBit j = low8 d t ∧ c.testBit j = high8 d t) :
    Has (expected d all b c t) j := (ha.aim_of h.1).both (ha.aim_of h.2)

theorem oct_mem (ho : o.Good d) (ha : Has all j)
    (hx : Side d j f us x) (hy : Side d j g vs y)
    (hl : Tail o.two us) (hr : ∀ r ∈ vs, r.p ≠ 2)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (octTest d all o.two.col (parity o.low.flips us)
      (parity o.low.flips vs) (parity o.high.flips vs)) j := by
  obtain ⟨ls,rfl,hl⟩ := hl
  obtain ⟨h2,hd,c4,q4,s4,f4,c8,q8,s8,hh⟩ := ho
  let u := pv f (primes ls)
  have hm : o.two ∈ ls++[o.two] := by simp
  have hn : 0 < f 2 := h2 ▸ (hx.sound _ hm).2
  have he : o.two.col.testBit j = oddBit (f 2) := by rw [hx.bits _ hm,h2]
  have hx' : x = 2^f 2 * u := by
    rw [hx.product,primes,List.map_append,List.map_singleton,pv_snoc,h2]
    rfl
  have hu : o.low.Fits u ((parity o.low.flips ls).testBit j) := by
    apply c4.product (fun r h => hx.bits r (List.mem_append_left _ h))
    exact fun r h => ⟨(hx.sound r (List.mem_append_left _ h)).1.1,by rw [s4];exact hl r h⟩
  have hy4 := hy.fits c4 (by rw [s4];exact hr)
  have hy8 := hy.fits c8 (by rw [s8];exact hr)
  have eu : u ≡ u%8 [MOD 8] := (Nat.mod_mod _ _).symm
  have ey : y ≡ y%8 [MOD 8] := (Nat.mod_mod _ _).symm
  obtain ⟨hz,hw,ht⟩ := hh _ (List.mem_range.mpr (Nat.mod_lt u (by decide))) _
    (List.mem_range.mpr (Nat.mod_lt y (by decide)))
    _ (by cases (parity o.low.flips ls).testBit j <;> simp)
    _ (by cases (parity o.low.flips vs).testBit j <;> simp)
    _ (by cases (parity o.high.flips vs).testBit j <;> simp)
    (hu.move (by rw [q4]; exact eu)) (hy4.move (by rw [q4]; exact ey))
    (hy8.move (by rw [q8]; exact ey))
  have h := (hc.of_dvd hd).trans (ey.add_right _)
  rw [hx'] at h
  rw [parity_snoc (by rw [h2]; exact f4)]
  unfold octTest
  rcases (show f 2 = 1 ∨ f 2 = 2 ∨ 3 ≤ f 2 by omega) with h1 | h2' | h3
  · rw [h1] at he h
    have hi : Has o.two.col j := he
    have e := ht ((eu.symm.mul_left 2).trans h)
    apply Has.right
    apply Has.right
    apply hi.both
    cases hbit : (parity o.low.flips ls).testBit j <;> rw [hbit] at e
    · exact Has.right ((ha.negative (Bool.eq_false_iff.mp hbit)).both (expected_ok ha e)) _
    · exact Has.left ((show Has _ _ from hbit).both (expected_ok ha e)) _
  · rw [h2'] at he h
    have hi : ¬ Has o.two.col j := Bool.eq_false_iff.mp he
    exact Has.right (Has.left ((ha.negative hi).both
      (expected_ok ha (hw ((eu.symm.mul_left 4).trans h)))) _) _
  · have zero : 2^f 2*u ≡ 0 [MOD 8] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 h3) _)
    exact Has.left (expected_ok ha (hz (zero.symm.trans h))) _

end LiftGrid12p

namespace LiftGrid12p

abbrev Solver := List Nat → List Nat → Nat → Nat → Bool

def Safe (d : Data) (go : Solver) : Prop :=
  ∀ {us vs : List Nat} {a b x y : Nat} {f g : Nat → Nat},
    2 ∣ a → Based d us a → Based d vs b →
    x = a * (pv f us)^2 → y = b * (pv g vs)^2 →
    x ≡ y + d.gap [MOD d.base] → go us vs a b = true → False

/-- On each support the exponent is positive. Keep one copy for an
odd exponent or two for an even exponent, then halve the remainder. -/
def lowExp (f : Nat → Nat) (p : Nat) := if oddBit (f p) then 1 else 2
def halfExp (f : Nat → Nat) (p : Nat) := (f p - 1)/2

def walk (next : Nat → Nat → Bool) : List Row → Nat → Nat → Bool
  | [], a, z => Nat.beq z 0 || next a z
  | r::rs, a, z =>
    Nat.beq z 0 ||
    let t := Nat.mul a r.p
    walk next rs t (Nat.land z r.col) &&
      walk next rs (Nat.mul t r.p) (Nat.land z (Nat.xor z r.col))

def drill (go : Solver) (us vs : List Row) (z : Nat) : Bool :=
  walk (fun a u => walk (fun b _ => go (primes us) (primes vs) a b) vs 1 u) us 1 z

variable {d : Data} {us vs rs : List Row} {a x y j z : Nat} {f g : Nat → Nat}

theorem low_high (hp : ∀ r ∈ rs, 0 < f r.p) :
    pv f (primes rs) = pv (lowExp f) (primes rs) * (pv (halfExp f) (primes rs))^2 := by
  induction rs with
  | nil => simp [primes,pv]
  | cons r rs ih =>
    have hi := ih (fun s h => hp s (.tail _ h))
    have h : f r.p = lowExp f r.p + halfExp f r.p * 2 := by
      have hn := hp r (.head _)
      unfold lowExp halfExp oddBit
      simp only [Nat.beq_eq]
      change f r.p = (if f r.p%2 = 1 then 1 else 2) + (f r.p-1)/2*2
      split <;> omega
    change r.p^f r.p * pv f (primes rs) =
      (r.p^lowExp f r.p * pv (lowExp f) (primes rs)) *
      (r.p^halfExp f r.p * pv (halfExp f) (primes rs))^2
    rw [hi,h,pow_add,pow_mul,mul_pow]
    ac_rfl

theorem Side.based (h : Side d j f us x) :
    Based d (primes us) (pv (lowExp f) (primes us)) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact ⟨(h.sound r hr).1.1,active_dvd hp (by unfold lowExp; split <;> decide)⟩

theorem walk_sound {next : Nat → Nat → Bool} (hal : Aligned j f rs) (hz : Has z j)
    (he : walk next rs a z = true) :
    ∃ t, Has t j ∧ next (a * pv (lowExp f) (primes rs)) t = true := by
  induction rs generalizing a z with
  | nil =>
    rw [walk,Bool.or_eq_true,Nat.beq_eq] at he
    exact ⟨z,hz,by simpa only [primes,List.map_nil,pv,mul_one] using he.resolve_left hz.ne⟩
  | cons r rs ih =>
    rw [walk,Bool.or_eq_true,Nat.beq_eq] at he
    have hh := he.resolve_left hz.ne
    rw [Bool.and_eq_true] at hh
    have hr := hal r (.head _)
    have ht : Aligned j f rs := fun s h => hal s (.tail _ h)
    change ∃ t, Has t j ∧ next (a * (r.p^lowExp f r.p * pv (lowExp f) (primes rs))) t = true
    rw [← Nat.mul_assoc]
    cases e : oddBit (f r.p)
    · have hn : ¬ Has r.col j := Bool.eq_false_iff.mp (hr.trans e)
      rw [show lowExp f r.p = 2 by simp [lowExp,e],pow_two,← Nat.mul_assoc]
      exact ih ht (hz.both (hz.negative hn)) hh.2
    · rw [show lowExp f r.p = 1 by simp [lowExp,e],pow_one]
      exact ih ht (hz.both (show Has r.col j from hr.trans e)) hh.1

theorem drill_sound {go : Solver} (h : Safe d go)
    (hx : Side d j f us x) (hy : Side d j g vs y)
    (hc : x ≡ y + d.gap [MOD d.base]) (ht : 2 ∈ primes us)
    (hz : Has z j) (he : drill go us vs z = true) : False := by
  obtain ⟨t,hh,he'⟩ := walk_sound hx.bits hz he
  rw [one_mul] at he'
  obtain ⟨_,_,hv⟩ := walk_sound hy.bits hh he'
  rw [one_mul] at hv
  exact h (hx.based 2 ht).2 hx.based hy.based
    (hx.product.trans (low_high (fun r hr => (hx.sound r hr).2)))
    (hy.product.trans (low_high (fun r hr => (hy.sound r hr).2))) hc hv

end LiftGrid12p

namespace LiftGrid12p

/-- The auxiliary character is used when a divisor of the gap forces
the product of the operands to be a square modulo that divisor. -/
def Color.Squares (d : Data) (c : Color) : Prop :=
  c.Good d ∧ c.q ∣ d.base ∧ c.q ∣ d.gap ∧ c.omitP ∉ d.ps ∧
    ∀ z ∈ List.range c.q, ¬ c.Fits (z*z) true

structure Seed where
  oct : Octet
  three : Row
  five : Row
  aux : Color
  all : Nat

def Seed.Good (d : Data) (s : Seed) :=
  s.oct.Good d ∧ s.three.Pair d true ∧ s.five.Pair d false ∧ s.aux.Squares d

def screen (d : Data) (s : Seed) (us vs : List Row) (z : Nat) :=
  let v := constrain s.all true us vs z
  bif Nat.beq v 0 then 0 else
  let v := constrain s.all false vs us v
  bif Nat.beq v 0 then 0 else
  let v := pairTest s.all us vs s.three true v
  let v := pairTest s.all us vs s.five false v
  bif Nat.beq v 0 then 0 else
  Nat.land v (octTest d s.all s.oct.two.col
    (parity s.oct.low.flips us) (parity s.oct.low.flips vs) (parity s.oct.high.flips vs))

def first (s : Seed) (rs : List Row) :=
  Nat.xor s.all (parity s.aux.flips rs)

variable {d : Data} {s : Seed} {rs us vs : List Row} {j z x y : Nat}
  {f g : Nat → Nat}

theorem pv_add (f g : Nat → Nat) (ps : List Nat) :
    pv (fun p => f p + g p) ps = pv f ps * pv g ps := by
  induction ps with
  | nil => simp [pv]
  | cons p ps ih =>
    rw [pv,pow_add,pv,pv,ih]
    ac_rfl

theorem first_mem (hs : s.Good d) (hp : primes rs = d.ps)
    (hc : pv f d.ps ≡ pv g d.ps + d.gap [MOD d.base])
    (ha : Has s.all j) (hal : Aligned j (fun p => f p + g p) rs) :
    Has (first s rs) j := by
  obtain ⟨h,hd,hg,hout,hb⟩ := hs.2.2.2
  have hl : ∀ r ∈ rs, r.p ∈ d.ps ∧ r.p ≠ s.aux.omitP := by
    intro r hr
    have hm : r.p ∈ d.ps := hp ▸ (show r.p ∈ primes rs from List.mem_map.mpr ⟨_,hr,rfl⟩)
    exact ⟨hm,fun e => hout (e ▸ hm)⟩
  have hfit := h.product hal hl
  rw [hp,pv_add] at hfit
  have he : pv f d.ps ≡ pv g d.ps [MOD s.aux.q] := by
    simpa only [Nat.add_zero] using
      (hc.of_dvd hd).trans ((Nat.modEq_zero_iff_dvd.mpr hg).add_left (pv g d.ps))
  have ey : pv g d.ps ≡ pv g d.ps % s.aux.q [MOD s.aux.q] := (Nat.mod_mod _ _).symm
  apply ha.negative
  intro hbit
  rw [show (parity s.aux.flips rs).testBit j = true from hbit] at hfit
  exact hb _ (List.mem_range.mpr (Nat.mod_lt _ h.1)) (hfit.move ((he.trans ey).mul ey))

theorem Has.nonempty (hz : Has z j) : Nat.beq z 0 = false :=
  Bool.eq_false_iff.mpr (fun h => hz.ne (Nat.beq_eq.mp h))

theorem screen_mem (hs : s.Good d) (ha : Has s.all j)
    (hx : Side d j f us x) (hy : Side d j g vs y)
    (hl : Tail s.oct.two us) (hr : ∀ r ∈ vs, r.p ≠ 2)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z j) :
    Has (screen d s us vs z) j := by
  have t := constrain_mem ha hx (single_left hx hy hc) hz
  have u := constrain_mem ha hy (single_right hx hy hc) t
  have w := pair_mem ha hx hy hc hs.2.2.1 (pair_mem ha hx hy hc hs.2.1 u)
  unfold screen
  dsimp only
  rw [t.nonempty,cond_false,u.nonempty,cond_false,w.nonempty,cond_false]
  exact w.both (oct_mem hs.1 ha hx hy hl hr hc)

end LiftGrid12p

namespace LiftGrid12p

/-- Split the odd primes by support. The first operand is the even one
and hence always uses the prime 2. -/
def visit (d : Data) (s : Seed) (go : Solver) :
    List Row → List Row → List Row → Nat → Bool
  | [], us, vs, z =>
    let m := screen d s us vs z
    Nat.beq m 0 || drill go us vs m
  | r::rs, us, vs, z =>
    visit d s go rs us vs (Nat.land z (Nat.xor s.all r.col)) &&
    (visit d s go rs (r::us) vs z && visit d s go rs us (r::vs) z)

structure Part (d : Data) (j : Nat) (f : Nat → Nat) (rs us : List Row) (x : Nat) : Prop where
  sound : ∀ r ∈ us, r.Good d ∧ 0 < f r.p
  bits : Aligned j f us
  product : x = pv f (primes us) * pv f (primes rs)

variable {d : Data} {s : Seed} {go : Solver} {r : Row} {us vs rs : List Row}
  {x y z j : Nat} {f g : Nat → Nat}

theorem Part.finish (h : Part d j f [] us x) : Side d j f us x := by
  exact ⟨h.sound,h.bits,by simpa only [primes,List.map_nil,pv,mul_one] using h.product⟩

theorem Part.skip (h : Part d j f (r::rs) us x) (he : f r.p = 0) :
    Part d j f rs us x := by
  refine ⟨h.sound,h.bits,?_⟩
  have ht : x = pv f (primes us) * (r.p^f r.p * pv f (primes rs)) := h.product
  rwa [he,pow_zero,one_mul] at ht

theorem Part.take (h : Part d j f (r::rs) us x) (hr : r.Good d)
    (he : f r.p ≠ 0) (hb : r.col.testBit j = oddBit (f r.p)) :
    Part d j f rs (r::us) x := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hr,Nat.pos_of_ne_zero he⟩
    · exact h.sound _ hq
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb
    · exact h.bits _ hq
  · have ht : x = pv f (primes us) * (r.p^f r.p * pv f (primes rs)) := h.product
    change x = r.p^f r.p * pv f (primes us) * pv f (primes rs)
    rw [ht]
    ac_rfl

theorem Tail.cons (h : Tail s.oct.two us) (hr : r.p ≠ 2) : Tail s.oct.two (r::us) := by
  obtain ⟨ls,rfl,h⟩ := h
  refine ⟨r::ls,rfl,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hr
  · exact h _ ht

theorem visit_sound (hs : s.Good d) (hg : Safe d go) (ha : Has s.all j)
    (hc : x ≡ y + d.gap [MOD d.base])
    (hp : ∀ r ∈ rs, r.Good d ∧ r.p ≠ 2 ∧ (f r.p = 0 ∨ g r.p = 0))
    (hal : Aligned j (fun p => f p + g p) rs)
    (hx : Part d j f rs us x) (hy : Part d j g rs vs y)
    (hl : Tail s.oct.two us) (hr : ∀ r ∈ vs, r.p ≠ 2)
    (hz : Has z j) (he : visit d s go rs us vs z = true) : False := by
  induction rs generalizing us vs z with
  | nil =>
    have hm := screen_mem hs ha hx.finish hy.finish hl hr hc hz
    have ht : 2 ∈ primes us := by
      obtain ⟨ls,rfl,_⟩ := hl
      exact List.mem_map.mpr ⟨_,by simp,hs.1.1⟩
    rw [visit,Bool.or_eq_true,Nat.beq_eq] at he
    exact drill_sound hg hx.finish hy.finish hc ht hm (he.resolve_left hm.ne)
  | cons r rs ih =>
    have h := hp r (.head _)
    have ht : ∀ u ∈ rs, u.Good d ∧ u.p ≠ 2 ∧ (f u.p = 0 ∨ g u.p = 0) :=
      fun u hu => hp u (.tail _ hu)
    have hs' : Aligned j (fun p => f p + g p) rs := fun t h => hal t (.tail _ h)
    have hb : r.col.testBit j = oddBit (f r.p + g r.p) := hal _ (.head _)
    rw [visit,Bool.and_eq_true,Bool.and_eq_true] at he
    by_cases hf : f r.p = 0
    · by_cases hh : g r.p = 0
      · rw [hf,hh] at hb
        exact ih ht hs' (hx.skip hf) (hy.skip hh) hl hr
          (hz.both (ha.negative (Bool.eq_false_iff.mp hb))) he.1
      · rw [hf,Nat.zero_add] at hb
        have hnr : ∀ u ∈ r::vs, u.p ≠ 2 := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact h.2.1
          · exact hr _ hu
        exact ih ht hs' (hx.skip hf) (hy.take h.1 hh hb) hl hnr hz he.2.2
    · have hh := h.2.2.resolve_left hf
      rw [hh,Nat.add_zero] at hb
      exact ih ht hs' (hx.take h.1 hf hb) (hy.skip hh) (hl.cons h.2.1) hr hz he.2.1

theorem branch
    (skip : visit d s go rs us vs (Nat.land z (Nat.xor s.all r.col)) = true)
    (left : visit d s go rs (r::us) vs z = true)
    (right : visit d s go rs us (r::vs) z = true) :
    visit d s go (r::rs) us vs z = true := by
  rw [visit,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨skip,left,right⟩

def Prepared (d : Data) (s : Seed) (rs : List Row) :=
  s.Good d ∧ s.oct.two.Good d ∧ (∀ r ∈ rs, r.Good d ∧ r.p ≠ 2) ∧
    rich (s.oct.two::rs) s.all = true

theorem exhaust (hp : primes (s.oct.two::rs) = d.ps)
    (hv : Prepared d s rs) (hg : Safe d go)
    (he : visit d s go rs [s.oct.two] [] (first s (s.oct.two::rs)) = true)
    (h2 : f 2 ≠ 0) (hd : ∀ p ∈ d.ps, f p = 0 ∨ g p = 0) :
    ¬ pv f d.ps ≡ pv g d.ps + d.gap [MOD d.base] := by
  intro hc
  obtain ⟨hs,ht,hr,hm⟩ := hv
  obtain ⟨i,ha,hi⟩ := rich_sound hm (fun p => f p + g p)
  have hz := first_mem hs hp hc ha hi
  have hn : f s.oct.two.p ≠ 0 := by rwa [hs.1.1]
  have hy : g s.oct.two.p = 0 := (hd _ ht.1).resolve_left hn
  have px : Part d i f (s.oct.two::rs) [] (pv f d.ps) :=
    ⟨by simp,by simp [Aligned],by rw [hp];simp [primes,pv]⟩
  have py : Part d i g (s.oct.two::rs) [] (pv g d.ps) :=
    ⟨by simp,by simp [Aligned],by rw [hp];simp [primes,pv]⟩
  have hb : s.oct.two.col.testBit i = oddBit (f s.oct.two.p + g s.oct.two.p) := hi _ (.head _)
  rw [hy,Nat.add_zero] at hb
  exact visit_sound hs hg ha hc
    (fun r h => ⟨(hr r h).1,(hr r h).2,hd _ (hr r h).1.1⟩) (fun r h => hi r (.tail _ h))
    (px.take ht hn hb) (py.skip hy) ⟨[],rfl,by simp⟩ (by simp) hz he

end LiftGrid12p

namespace LiftGrid12p

instance fitsDec (c : Color) (x : Nat) (b : Bool) : Decidable (c.Fits x b) := by
  unfold Color.Fits Has
  infer_instance

instance colorDec (c : Color) (d : Data) : Decidable (c.Good d) := by
  unfold Color.Good
  infer_instance

instance goalDec (r : Row) (d : Data) (b : Bool) (x : Nat) : Decidable (r.goal d b x) := by
  unfold Row.goal
  infer_instance

instance rowDec (r : Row) (d : Data) : Decidable (r.Good d) := by
  unfold Row.Good
  infer_instance

instance pairDec (r : Row) (d : Data) (b : Bool) : Decidable (r.Pair d b) := by
  unfold Row.Pair
  infer_instance

instance sqDec (c : Color) (d : Data) : Decidable (c.Squares d) := by
  unfold Color.Squares
  infer_instance

instance octDec (o : Octet) (d : Data) : Decidable (o.Good d) := by
  unfold Octet.Good
  infer_instance

end LiftGrid12p

namespace LiftGrid12p

/-- Preconditions shared by all the lifting stages. -/
def EvenData (d : Data) :=
  16 ∣ d.base ∧ d.gap % 2 = 1

variable {d : Data} {a b k m x y p : Nat} {us vs : List Nat} {f g : Nat → Nat}

theorem right_odd (hd : EvenData d) (he : 2 ∣ a)
    (_ha : Based d us a) (hx : x = a * (pv f us)^k)
    (hy : y = b * (pv g vs)^k) (hc : x ≡ y + d.gap [MOD d.base]) : ¬2 ∣ b := by
  have h2 : 2 ∣ d.base := dvd_trans (by decide : 2 ∣ 16) hd.1
  have h : 2 ∣ x := hx.symm ▸ dvd_mul_of_dvd_left he _
  have hv : 2 ∣ y + d.gap := (hc.dvd_iff h2).mp h
  intro hb
  have h' : 2 ∣ y := hy.symm ▸ dvd_mul_of_dvd_left hb _
  have he' := Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right h').mp hv)
  exact Nat.zero_ne_one (he'.symm.trans hd.2)

/-- Before lifting from period 2 to 6, independently try lifting to 4.
Modulo 16 an even number times a square has only three possibilities. -/
def switch16 (p : Nat) := bif Nat.beq (Nat.mod (Nat.pow (Nat.mod p 16) 2) 16) 9 then 1 else 0

def admits16 (a v : Nat) := Nat.beq (Nat.mod v 16) 0 ||
  (Nat.beq (Nat.mod v 16) (Nat.mod a 16) ||
   Nat.beq (Nat.mod v 16) (Nat.mod (Nat.mul 4 a) 16))

def screen16 (d : Data) (us vs : List Nat) (a b : Nat) :=
  let B := rightSide 2 us vs switch16
  Nat.lor (bif admits16 a (Nat.add b d.gap) then B.x else 0)
    (bif admits16 a (Nat.add (Nat.mul b 9) d.gap) then B.y else 0)

theorem square16 (ha : 2 ∣ a) (u : Nat) :
    admits16 a (a * u^2) = true := by
  have e : a%16 * (u%16)^2 ≡ a*u^2 [MOD 16] :=
    (show a%16 ≡ a [MOD 16] from Nat.mod_mod _ _).mul
      ((show u%16 ≡ u [MOD 16] from Nat.mod_mod _ _).pow _)
  have ho : 2 ∣ a%16 :=
    ((show a%16 ≡ a [MOD 16] from Nat.mod_mod _ _).dvd_iff (by decide)).mpr ha
  have h : ∀ t ∈ List.range 16, ∀ w ∈ List.range 16,
      2 ∣ t → admits16 t (t*w^2) = true := by decide +kernel
  have hr := h _ (List.mem_range.mpr (Nat.mod_lt a (by decide)))
    _ (List.mem_range.mpr (Nat.mod_lt u (by decide))) ho
  have eq : 4*(a%16) ≡ 4*a [MOD 16] :=
    (show a%16 ≡ a [MOD 16] from Nat.mod_mod _ _).mul_left _
  unfold admits16 at *
  change (Nat.beq (a%16*(u%16)^2%16) 0 ||
    (Nat.beq (a%16*(u%16)^2%16) (a%16%16) ||
     Nat.beq (a%16*(u%16)^2%16) (4*(a%16)%16))) = true at hr
  rw [show a%16*(u%16)^2%16 = a*u^2%16 from e,Nat.mod_mod,show 4*(a%16)%16 = 4*a%16 from eq] at hr
  exact hr

theorem screen16_mem (hd : EvenData d)
    (hp : ∀ p ∈ d.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16])
    (he : 2 ∣ a) (ha : Based d us a) (hb : Based d vs b)
    (hx : x = a * (pv f us)^2) (hy : y = b * (pv g vs)^2)
    (hc : x ≡ y + d.gap [MOD d.base]) : Has (screen16 d us vs a b) (pos 2 us vs f g) := by
  have nod := right_odd hd he ha hx hy hc
  have hs : y ≡ b * 9^(shade 2 g switch16 vs) [MOD 16] := by
    rw [hy]
    apply rotated (by decide)
    intro p h
    obtain ⟨h',hd'⟩ := hb p h
    exact (hp p h' (fun e => nod (e ▸ hd'))).mul_left _
  have h := (hc.of_dvd hd.1).trans (hs.add_right d.gap)
  have hi := square16 he (pv f us)
  rw [← hx] at hi
  have ht : admits16 a (b * 9^(shade 2 g switch16 vs) + d.gap) = true := by
    unfold admits16 at *
    change x.mod 16 = Nat.mod _ 16 at h
    rw [h] at hi
    exact hi
  have hm : Base 2 := Or.inl rfl
  have hu : ∀ p ∈ us, 0 < 2 := fun _ _ => by decide
  have hv : ∀ p ∈ vs, switch16 p < 2 := by
    intro p _
    unfold switch16
    cases Nat.beq ((p.mod 16).pow 2 |>.mod 16) 9 <;> decide
  have hside := (sides_mem hm f g (t := fun _ => 0) hu hv).2
  have he' := shade_lt hm g switch16 vs
  unfold screen16
  rcases (show shade 2 g switch16 vs = 0 ∨ shade 2 g switch16 vs = 1 by omega) with hs' | hs'
  · rw [hs',pow_zero,mul_one] at ht
    rw [hs'] at hside
    rw [show admits16 a (Nat.add b d.gap) = true from ht]
    exact hside.left _
  · rw [hs',pow_one] at ht
    rw [hs'] at hside
    rw [show admits16 a (Nat.add (Nat.mul b 9) d.gap) = true from ht]
    exact hside.right _

end LiftGrid12p

namespace LiftGrid12p

def stopMask (r : Rule) (p : Nat) : Nat := bif Nat.beq p r.t then 1 else 0

def ready (m : Nat) (us vs : List Nat) (u v : Nat → Nat) (c : Nat) :=
  pick m (width m us vs) c (leftSide m us vs u) (rightSide m us vs v)

def board (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :=
  let c := r.code m a b
  bif Nat.beq r.t 0 then ready m us vs r.mark r.mark c else
  bif r.bad a then
    bif r.bad b then ready m us vs (stopMask r) (stopMask r) c
    else ready m us vs (stopMask r) r.mark c
  else bif r.bad b then ready m us vs r.mark (stopMask r) c else ready m us vs r.mark r.mark c

def flatTag (r : Rule) (a : Nat) :=
  bif Nat.beq r.h 1 && Nat.beq r.s r.q then Nat.mod a r.q
  else Nat.mod (r.value a) r.s

def shortCode (r : Rule) (a b : Nat) :=
  bif Nat.beq r.s 0 then r.code 2 a b else
  bif Nat.beq r.tags 0 then
    Nat.mod (Nat.shiftRight r.bits (Nat.mul 4 (Nat.add (Nat.mul (flatTag r a) r.s) (flatTag r b)))) 16
  else r.code 2 a b

/-- In the binary stages, use a tape containing all 16 possible
unions. For the powers of two only the first operand can vanish. -/
def plate (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :=
  bif Nat.beq m 2 then
    bif Nat.beq r.t 0 then ready 2 us vs r.mark r.mark (shortCode r a b) else
    bif Nat.beq r.t 2 then ready 2 us vs (stopMask r) r.mark (shortCode r a b) else
    board m us vs a b r
  else board m us vs a b r

variable {r : Rule} {m k a b x y z : Nat} {us vs : List Nat} {d : Data}
  {f g : Nat → Nat}

theorem flatTag_eq (ht : r.tags = 0) (a : Nat) :
    flatTag r a = r.tag (r.value a) := by
  unfold flatTag Rule.tag
  rw [ht]
  have hh : Nat.beq 0 0 = true := rfl
  rw [hh,cond_true]
  cases he : (Nat.beq r.h 1 && Nat.beq r.s r.q)
  · rfl
  · rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at he
    rw [Rule.value_eq,he.1,he.2,pow_one]
    exact (Nat.mod_mod _ _).symm

theorem shortCode_eq (r : Rule) (a b : Nat) : shortCode r a b = r.code 2 a b := by
  unfold shortCode
  cases hs : Nat.beq r.s 0
  · cases ht : Nat.beq r.tags 0
    · rfl
    · unfold Rule.code Rule.raw
      rw [hs,flatTag_eq (Nat.beq_eq.mp ht),flatTag_eq (Nat.beq_eq.mp ht)]
      rfl
  · rfl

theorem board_eq (m : Nat) (us vs : List Nat) (a b : Nat) (r : Rule) :
    board m us vs a b r = mask m us vs a b r := by
  unfold board mask Rule.tone
  cases ht : Nat.beq r.t 0
  · cases r.bad a <;> cases r.bad b <;> rfl
  · have h (v : Nat) : r.bad v = false := by unfold Rule.bad; rw [ht]; rfl
    rw [h a,h b]
    rfl

theorem plate_eq (ha : 2 ∣ a) (hb : ¬2 ∣ b) (m : Nat) (us vs : List Nat) (r : Rule) :
    plate m us vs a b r = mask m us vs a b r := by
  unfold plate
  rw [shortCode_eq]
  cases hm : Nat.beq m 2
  · exact board_eq _ _ _ _ _ _
  · rw [Nat.beq_eq] at hm
    subst m
    simp only [cond_true]
    rw [← board_eq]
    unfold board
    cases ht : Nat.beq r.t 0
    · cases hu : Nat.beq r.t 2
      · rfl
      · have h : r.t = 2 := Nat.beq_eq.mp hu
        have hl : r.bad a = true := Rule.bad_eq.mpr (by rw [h];exact ⟨by decide,ha⟩)
        have hr : r.bad b = false :=
          Bool.eq_false_iff.mpr (fun e => hb (h ▸ (Rule.bad_eq.mp e).2))
        rw [hl,hr]
        rfl
    · rfl

end LiftGrid12p

namespace LiftGrid12p

abbrev Gate := List Nat → List Nat → Nat → Nat → Nat

/-- A gate retains every possible digit vector. A solver returns true
only for a branch without solutions. -/
def Keeps (d : Data) (k m : Nat) (gate : Gate) : Prop :=
  ∀ {us vs : List Nat} {a b x y : Nat} {f g : Nat → Nat},
    2 ∣ a → Based d us a → Based d vs b →
    x = a * (pv f us)^k → y = b * (pv g vs)^k →
    x ≡ y + d.gap [MOD d.base] → Has (gate us vs a b) (pos m us vs f g)

def Solves (d : Data) (k : Nat) (go : Solver) : Prop :=
  ∀ {us vs : List Nat} {a b x y : Nat} {f g : Nat → Nat},
    2 ∣ a → Based d us a → Based d vs b →
    x = a * (pv f us)^k → y = b * (pv g vs)^k →
    x ≡ y + d.gap [MOD d.base] → go us vs a b = true → False

def sweep (m : Nat) (us vs : List Nat) (a b : Nat) : Nat → List Rule → Nat
  | z, [] => z
  | z, [r] => Nat.land z (plate m us vs a b r)
  | z, r::t::rs =>
    let v := Nat.land (Nat.land z (plate m us vs a b r)) (plate m us vs a b t)
    bif Nat.beq v 0 then 0 else sweep m us vs a b v rs

variable {d : Data} {us vs : List Nat} {k m a b x y z : Nat} {f g : Nat → Nat}
  {rs : List Rule} {gate : Gate} {go : Solver}

theorem sweep_mem (he : 2 ∣ a) (ho : ¬2 ∣ b)
    (hm : Base m) (hr : ∀ r ∈ rs, Rule.Good d k m r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z (pos m us vs f g)) :
    Has (sweep m us vs a b z rs) (pos m us vs f g) := by
  have step (r : Rule) (h : r.Good d k m) {w : Nat} (hw : Has w (pos m us vs f g)) :
      Has (Nat.land w (plate m us vs a b r)) (pos m us vs f g) := by
    rw [plate_eq he ho]
    have hs := sieve_mem (rs := [r]) hm (by simpa only [List.forall_mem_singleton] using h)
      hu hv hx hy hc hw
    rw [sieve,hw.nonempty,cond_false] at hs
    exact hs
  induction z,rs using sweep.induct m us vs a b with
  | case1 z => exact hz
  | case2 z r => exact step r (hr r (.head _)) hz
  | case3 z r t rs v hzero =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    exact (h.ne (Nat.beq_eq.mp hzero)).elim
  | case4 z r t rs v _ ih =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    rw [sweep,h.nonempty,cond_false]
    exact ih (fun a h => hr a (.tail _ (.tail _ h))) h

theorem full_gate (hd : EvenData d) (hm : Base m) (hr : ∀ r ∈ rs, Rule.Good d k m r) :
    Keeps d k m (fun us vs a b => sweep m us vs a b (full (width m us vs)) rs) := by
  intro us vs a b x y f g he hu hv hx hy hc
  exact sweep_mem he (right_odd hd he hu hx hy hc) hm hr hu hv hx hy hc
    (full_has (pos_lt hm f g))

theorem four_gate (hd : EvenData d)
    (hp : ∀ p ∈ d.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16])
    (hr : ∀ r ∈ rs, Rule.Good d 2 2 r) :
    Keeps d 2 2 (fun us vs a b => sweep 2 us vs a b (screen16 d us vs a b) rs) := by
  intro us vs a b x y f g he hu hv hx hy hc
  exact sweep_mem he (right_odd hd he hu hx hy hc) (.inl rfl) hr hu hv hx hy hc
    (screen16_mem hd hp he hu hv hx hy hc)

theorem Solves.stop (h : Keeps d k m gate) :
    Solves d k (fun us vs a b => Nat.beq (gate us vs a b) 0) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  exact (h he hu hv hx hy hc).ne (Nat.beq_eq.mp halt)

theorem Solves.lift (hm : Base m) (h : Keeps d k m gate) (next : Solves d (k*m) go) :
    Solves d k (fun us vs a b => check m k us vs a b (gate us vs a b) (go us vs)) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  exact next (dvd_mul_of_dvd_left he _) hu.next hv.next (higher hx m) (higher hy m)
    hc (check_has hm (h he hu hv hx hy hc) halt)

theorem Solves.precheck (h : Keeps d 2 2 gate) (next : Solves d 2 go) :
    Safe d (fun us vs a b => Nat.beq (gate us vs a b) 0 || go us vs a b) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  rw [Bool.or_eq_true,Nat.beq_eq] at halt
  exact next he hu hv hx hy hc (halt.resolve_left (h he hu hv hx hy hc).ne)

end LiftGrid12p

namespace LiftGrid12p

variable {d : Data} {s : Seed} {go : Solver} {rs : List Row} {x y n M D : Nat}

theorem product_form {ps : List Nat} (hd : ps.Nodup) (hs : ps.toFinset = n.primesBelow)
    (hx : x ∈ n.smoothNumbers) : pv x.factorization ps = x := by
  have hp : x.factorization.support ⊆ ps.toFinset := by
    rw [hs,Nat.support_factorization]
    exact Nat.primeFactors_subset_of_mem_smoothNumbers hx
  calc
    _ = ∏ p ∈ ps.toFinset, p^x.factorization p := by
      rw [List.prod_toFinset _ hd]
      clear hd hs hp
      induction ps with
      | nil => simp [pv]
      | cons p ps ih => simp only [pv,List.map_cons,List.prod_cons,ih]
    _ = ∏ p ∈ x.factorization.support, p^x.factorization p := by
      symm
      apply Finset.prod_subset hp
      intro p _ h
      rw [Finsupp.notMem_support_iff.mp h,pow_zero]
    _ = x := Nat.prod_factorization_pow_eq_self (Nat.ne_zero_of_mem_smoothNumbers hx)

/-- A common prime factor would divide both the modulus and the gap.
This justifies the three support branches at each odd prime. -/
theorem universal
    (hd : d.ps.Nodup) (hs : d.ps.toFinset = n.primesBelow)
    (ha : ∀ p ∈ d.ps, p ∣ d.base ∧ ¬p ∣ d.gap)
    (hp : primes (s.oct.two::rs) = d.ps)
    (hv : Prepared d s rs) (hg : Safe d go)
    (he : visit d s go rs [s.oct.two] [] (first s (s.oct.two::rs)) = true)
    (hx : x ∈ n.smoothNumbers) (hy : y ∈ n.smoothNumbers) (ht : 2 ∣ x) :
    ¬ x ≡ y + d.gap [MOD d.base] := by
  intro hc
  have h2 := Nat.prime_two.factorization_pos_of_dvd (Nat.ne_zero_of_mem_smoothNumbers hx) ht
  have dis : ∀ p ∈ d.ps, x.factorization p = 0 ∨ y.factorization p = 0 := by
    intro p h
    by_cases hpx : p ∣ x
    · right
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpy
      obtain ⟨hbase,hgap⟩ := ha p h
      exact hgap ((Nat.dvd_add_right hpy).mp ((hc.dvd_iff hbase).mp hpx))
    · exact .inl (Nat.factorization_eq_zero_of_not_dvd hpx)
  apply exhaust hp hv hg he h2.ne' dis
  rw [product_form hd hs hx,product_form hd hs hy]
  exact hc

end LiftGrid12p


namespace LiftGrid12p

/-- At the ternary step the first list uses its least significant place
at the end. The second list uses its least significant place at the head.
Initialize the three masks for the second list directly from the choices
allowed by the first, avoiding a pair of repeated full-size arrays. -/
def origin3 (c : Nat) (a : Bands) : Bands :=
  ⟨select3 c a, select3 (Nat.shiftRight c 6) a, select3 (Nat.shiftRight c 3) a⟩

def pr3 (u : Nat → Nat) : List Nat → Nat → Nat → Nat → Nat → Bands
  | [], _, x,y,z => ⟨x,y,z⟩
  | p :: rs, w, x,y,z =>
    let h := u p
    bif Nat.beq h 1 then pr3 u rs (Nat.mul w 3) (tri w x z y) (tri w y x z) (tri w z y x)
    else bif Nat.beq h 2 then pr3 u rs (Nat.mul w 3) (tri w x y z) (tri w y z x) (tri w z x y)
    else pr3 u rs (Nat.mul w 3) (tri w x x x) (tri w y y y) (tri w z z z)

def make3 (u : Nat → Nat) (n : Nat) : List Nat → Bands
  | [] => ⟨1,0,0⟩
  | p :: rs => extend 3 (Nat.mul n (span 3 rs)) (u p) (make3 u n rs)

def flat3 (us vs : List Nat) (u v : Nat → Nat) (c : Nat) : Nat :=
  let a := (make3 u 1 us)
  let b := origin3 c a
  (pr3 v vs (span 3 us) b.x b.y b.z).x

def merge3 (us vs : List Nat) (a b : Nat) (r : Rule) :=
  let c := r.code 3 a b
  bif Nat.beq r.t 0 then flat3 us vs r.mark r.mark c else
  bif r.bad a then
    bif r.bad b then flat3 us vs (stopMask r) (stopMask r) c
    else flat3 us vs (stopMask r) r.mark c
  else bif r.bad b then flat3 us vs r.mark (stopMask r) c else flat3 us vs r.mark r.mark c

def quick3 (us vs : List Nat) (w c : Nat) (r : Rule) : Nat :=
  bif Nat.beq c 511 then full w else
  bif Nat.beq c 0 then 0 else flat3 us vs r.mark r.mark c

variable {u v : Nat → Nat} {us vs : List Nat} {f g : Nat → Nat} {i j e c : Nat}

theorem pr3_eq (t : Nat → Nat) (rs : List Nat) (w x y z : Nat) :
    pr3 t rs w x y z = paint 3 t rs w ⟨x,y,z⟩ := by
  induction rs generalizing w x y z with
  | nil => rfl
  | cons p ps ih =>
    rw [pr3,paint,extend]
    cases h1 : Nat.beq (t p) 1 <;> cases h2 : Nat.beq (t p) 2 <;> exact ih _ _ _ _

theorem make3_has (hu : ∀ p ∈ us, u p < 3) (f : Nat → Nat) :
    Has ((make3 u 1 us).get (shade 3 f u us)) (addr 3 f us.reverse) := by
  rw [← rank_reverse]
  induction us with
  | nil => exact show Has 1 0 from rfl
  | cons p ps ih =>
    have h := extend_mem (w := 1*span 3 ps) (.inr rfl) (Nat.mod_lt (f p) (by decide : 0 < 3))
      (shade_lt (.inr rfl) f u ps) (hu p (.head _)) (ih (fun a ha => hu a (.tail _ ha)))
    rw [make3,shade,rank, Nat.add_comm (f p % 3 * u p), Nat.add_comm (span 3 ps * (f p % 3))]
    rw [Nat.one_mul] at h
    change Has ((extend 3 (1 * span 3 ps) _ _).get _) _
    rw [Nat.one_mul]
    exact h

theorem origin3_has {A : Bands} (hi : i < 3) (hj : j < 3)
    (hx : Has (A.get i) e) (hc : Has c (i + 3*j)) :
    Has ((origin3 c A).get ((3-j)%3)) e := by
  rw [Nat.add_comm] at hc
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [Nat.mul_zero,Nat.zero_add] at hc
    exact select3_mem hi hx hc
  · exact select3_mem hi hx (Has.back (w := 3) hc)
  · exact select3_mem hi hx (Has.back (w := 6) hc)

theorem flat3_has (hu : ∀ p ∈ us, u p < 3) (hv : ∀ p ∈ vs, v p < 3)
    (hc : Has c (shade 3 f u us + 3 * shade 3 g v vs)) :
    Has (flat3 us vs u v c) (pos 3 us.reverse vs f g) := by
  have hlt := shade_lt (.inr rfl) g v vs
  have ho := origin3_has (shade_lt (.inr rfl) f u us) hlt (make3_has hu f) hc
  have h := paint_mem (w := span 3 us) (.inr rfl) g hv (Nat.mod_lt _ (by decide : 0 < 3)) ho
  rw [show ((3 - shade 3 g v vs) % 3 + shade 3 g v vs) % 3 = 0 by omega] at h
  unfold pos flat3
  simp only [span,List.length_reverse,pr3_eq]
  exact h

def launch3 (us vs : List Nat) (a b : Nat) (r : Rule) : Nat :=
  bif Nat.beq r.t 0 then quick3 us vs (width 3 us vs) (r.code 3 a b) r
  else merge3 us vs a b r

theorem launch3_has {d : Data} {k a b x y : Nat} {r : Rule}
    (hr : Rule.Good d k 3 r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) :
    Has (launch3 us vs a b r) (pos 3 us.reverse vs f g) := by
  have h := hr.has (.inr rfl) (shade_lt (.inr rfl) f _ us) (shade_lt (.inr rfl) g _ vs)
    (hr.1.view hu hx) (hr.1.view hv hy) hc
  have hp := flat3_has (fun p hp => hr.1.bound (.inr rfl) a (hu p hp).1)
    (fun p hp => hr.1.bound (.inr rfl) b (hv p hp).1) h
  unfold launch3
  cases ht : Nat.beq r.t 0
  · simp only [cond_false]
    unfold merge3
    simp only [ht,cond_false]
    unfold Rule.tone at hp
    cases ha : r.bad a <;> cases hb : r.bad b <;> rw [ha,hb] at hp <;> exact hp
  · have hh (w : Nat) : r.bad w = false := by unfold Rule.bad; rw [ht]; rfl
    simp only [cond_true,quick3]
    cases hg : Nat.beq (r.code 3 a b) 511
    · rw [h.nonempty]
      unfold Rule.tone at hp
      rw [hh a,hh b] at hp
      exact hp
    · apply full_has
      simpa only [width,span,List.length_reverse] using pos_lt (us := us.reverse) (vs := vs) (.inr rfl : Base 3) f g

def sift3 (us vs : List Nat) (a b : Nat) : Nat → List Rule → Nat
  | z, [] => z
  | z, [r] => Nat.land z (launch3 us vs a b r)
  | z, r::t::rs =>
    let v := Nat.land (Nat.land z (launch3 us vs a b r)) (launch3 us vs a b t)
    bif Nat.beq v 0 then 0 else sift3 us vs a b v rs

variable {d : Data} {us vs : List Nat} {k m a b x y z : Nat} {f g : Nat → Nat}
  {rs : List Rule} {gate : Gate} {go : Solver}

theorem sift3_mem
    (hr : ∀ r ∈ rs, Rule.Good d k 3 r)
    (hu : Based d us a) (hv : Based d vs b)
    (hx : x = a * (pv f us)^k) (hy : y = b * (pv g vs)^k)
    (hc : x ≡ y + d.gap [MOD d.base]) (hz : Has z (pos 3 us.reverse vs f g)) :
    Has (sift3 us vs a b z rs) (pos 3 us.reverse vs f g) := by
  have step (r : Rule) (h : r.Good d k 3) {w : Nat} (hw : Has w (pos 3 us.reverse vs f g)) :
      Has (Nat.land w (launch3 us vs a b r)) (pos 3 us.reverse vs f g) :=
    hw.both (launch3_has h hu hv hx hy hc)
  induction z,rs using sift3.induct us vs a b with
  | case1 z => exact hz
  | case2 z r => exact step r (hr r (.head _)) hz
  | case3 z r t rs v hzero =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    exact (h.ne (Nat.beq_eq.mp hzero)).elim
  | case4 z r t rs v _ ih =>
    have h := step t (hr t (.tail _ (.head _))) (step r (hr r (.head _)) hz)
    rw [sift3,h.nonempty,cond_false]
    exact ih (fun a h => hr a (.tail _ (.tail _ h))) h


theorem ternary_step (hr : ∀ r ∈ rs, Rule.Good d k 3 r)
    (next : Solves d (k*3) go) :
    Solves d k (fun us vs a b => check 3 k us.reverse vs a b
      (sift3 us vs a b (full (width 3 us vs)) rs) (go us vs)) := by
  intro us vs a b x y f g he hu hv hx hy hc halt
  have h0 : Has (full (width 3 us vs)) (pos 3 us.reverse vs f g) := by
    apply full_has
    simpa only [width,span,List.length_reverse] using
      pos_lt (us := us.reverse) (vs := vs) (.inr rfl : Base 3) f g
  have hm := sift3_mem hr hu hv hx hy hc h0
  have h := check_has (.inr rfl) hm halt
  rw [show nextVal a k 3 us.reverse f = nextVal a k 3 us f by unfold nextVal; rw [pv_reverse]] at h
  exact next (dvd_mul_of_dvd_left he _) hu.next hv.next (higher hx 3) (higher hy 3) hc h

end LiftGrid12p


namespace LiftGrid12p

variable {d : Data} {us vs : List Nat} {go : Solver} {a b x y p k : Nat}
  {f g : Nat → Nat}

/-- If the remaining power is coprime to p, the slot for p can be deleted. -/
theorem pv_erase (h : ¬p ∣ pv f us) : pv f (us.erase p) = pv f us := by
  induction us with
  | nil => rfl
  | cons r us ih =>
    by_cases eq : r = p
    · subst r
      have hz : f p = 0 := by
        by_contra hpos
        exact h (active_dvd (.head _) hpos)
      simp [pv,hz]
    · have ht : ¬p ∣ pv f us := fun hv => h (by rw [pv]; exact dvd_mul_of_dvd_right hv _)
      rw [List.erase_cons_tail (by simpa using eq),pv,pv,ih ht]

theorem Based.erase (h : Based d us a) (p : Nat) : Based d (us.erase p) a :=
  fun t ht => h t (List.mem_of_mem_erase ht)

theorem oddSquare8 {z : Nat} (h : ¬2 ∣ z) : z^2 ≡ 1 [MOD 8] := by
  have hc : ∀ w ∈ List.range 8, ¬2 ∣ w → w^2 ≡ 1 [MOD 8] := by decide +kernel
  have he : z%8 ≡ z [MOD 8] := Nat.mod_mod _ _
  exact (he.symm.pow 2).trans (hc _ (List.mem_range.mpr (Nat.mod_lt z (by decide)))
    (fun hv => h ((he.dvd_iff (by decide)).mp hv)))

/-- If b plus the gap is nonzero modulo 8, the even operand cannot
receive any extra square of 2. This fixes its 2-adic valuation. -/
theorem pinTwo (hd : EvenData d) (hg : Safe d go) :
    Safe d (fun us vs a b =>
      bif Nat.beq (Nat.mod (Nat.add b d.gap) 8) 0 then go us vs a b
      else go (us.erase 2) vs a b) := by
  intro us vs a b x y f g he hu hv hx hy hc h
  have h8 : 8 ∣ d.base := dvd_trans (by decide : 8 ∣ 16) hd.1
  dsimp only at h
  cases ht : Nat.beq (Nat.mod (Nat.add b d.gap) 8) 0
  · have hn : ¬2 ∣ pv f us := by
      intro hw
      have hp : 8 ∣ x := hx.symm ▸ (Nat.mul_dvd_mul he (pow_dvd_pow_of_dvd hw 2))
      have hor : ¬2 ∣ y := by
        intro hdv
        have hm := (hc.dvd_iff (dvd_trans (by decide : 2 ∣ 8) h8)).mp
          (dvd_trans (by decide : 2 ∣ 8) hp)
        have hm' := Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right hdv).mp hm)
        exact Nat.zero_ne_one (hm'.symm.trans hd.2)
      have hpo : ¬2 ∣ pv g vs := by
        intro hpt
        exact hor (hy.symm ▸ dvd_mul_of_dvd_right (dvd_pow hpt (by decide : 2 ≠ 0)) _)
      have hh : y ≡ b [MOD 8] := by
        rw [hy]
        simpa only [mul_one] using (oddSquare8 hpo).mul_left b
      have hz := ((hc.of_dvd h8).trans (hh.add_right _)).dvd_iff (dvd_refl 8)
      exact Bool.eq_false_iff.mp ht (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd (hz.mp hp)))
    rw [ht,cond_false] at h
    exact hg he (hu.erase 2) hv (by rw [pv_erase hn];exact hx) hy hc h
  · rw [ht,cond_true] at h
    exact hg he hu hv hx hy hc h

end LiftGrid12p

namespace TwelvePos
open LiftGrid12p

def data : Data := ⟨[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37], 186323681,
  37015717931572634155657345461869145520424307262006184456070386749277400503532318242936031096738409340513122649348255040⟩

def r2 : Row := ⟨2, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  ⟨2, 2, 0x0, 0x2, 0x0⟩, false, false⟩

def r3 : Row := ⟨3, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  ⟨3, 3, 0x20820824, 0x2, 0x4⟩, true, false⟩

def r5 : Row := ⟨5, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  ⟨5, 5, 0x200082208c, 0x12, 0xc⟩, false, false⟩

def r7 : Row := ⟨7, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
  ⟨7, 7, 0x800a2028, 0x16, 0x68⟩, true, false⟩

def r11 : Row := ⟨11, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
  ⟨11, 11, 0x200a2084, 0x23a, 0x5c4⟩, false, true⟩

def r13 : Row := ⟨13, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
  ⟨13, 13, 0x20800808a4, 0x161a, 0x9e4⟩, true, true⟩

def r17 : Row := ⟨17, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
  ⟨17, 17, 0x20a08008a8, 0x1a316, 0x5ce8⟩, false, false⟩

def r19 : Row := ⟨19, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
  ⟨19, 19, 0x20a000200c, 0x30af2, 0x4f50c⟩, true, false⟩

def r23 : Row := ⟨23, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,
  ⟨23, 23, 0x20000a08a0, 0x5335e, 0x7acca0⟩, true, false⟩

def r29 : Row := ⟨29, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨29, 29, 0x20800a080c, 0x13d122f2, 0xc2edd0c⟩, true, true⟩

def r31 : Row := ⟨31, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨31, 31, 0x2020822808, 0x121d47b6, 0x6de2b848⟩, false, true⟩

def r37 : Row := ⟨37, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  ⟨37, 37, 0xa08a2024, 0x165e211e9a, 0x9a1dee164⟩, true, true⟩

def odds : List Row := [r3, r5, r7, r11, r13, r17, r19, r23, r29, r31, r37]

def seed : Seed :=
  ⟨⟨r2, ⟨8, 2, 0x80880888, 0x22, 0x88⟩, ⟨8, 2, 0x2020082828, 0x82, 0x28⟩⟩,
   r3, r5, ⟨293, 293, 0x208828ac, 0x1298f1b857e491ff37511e6cf2a50416835373b2b05a082953cd9e22bb3fe249fa8763c652, 0xd670e47a81b6e00c8aee1930d5afbe97cac8c4d4fa5f7d6ac3261dd44c01db605789c39ac⟩,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩

theorem prime_list : primes (seed.oct.two::odds) = data.ps := by rfl

set_option maxRecDepth 7000 in
set_option maxHeartbeats 7000000 in
theorem prepared : Prepared data seed odds := by
  unfold Prepared Seed.Good
  decide +kernel

theorem evenData : EvenData data := by unfold EvenData; decide +kernel

theorem roots16 : ∀ p ∈ data.ps, p ≠ 2 → p^2 ≡ 9^switch16 p [MOD 16] := by
  decide +kernel

def t4_5 : Rule := ⟨5, 1, 0, 4, 0x200082208c, 0x0, 5, 0x0, 0x140a841204821002805300c0⟩
def t4_13 : Rule := ⟨13, 3, 0, 12, 0x20800808a4, 0x0, 9, 0x0, 0x40010b0ea0000000000000000008002070d5000000000b00e0d070000000000700d0e0b0300c00000⟩
def t4_17 : Rule := ⟨17, 4, 0, 16, 0x20a08008a8, 0x0, 7, 0x0, 0x70d0eb00000000b0e0d700000000e0b0eb5d070d7a00003c0⟩
def t4_29 : Rule := ⟨29, 7, 0, 28, 0x20800a080c, 0x0, 10, 0x0, 0xff0000ff00fd00007f500000000000000000000000000000000000000000fe0000bfa0ff0000ff000c0000300⟩
def t4_37 : Rule := ⟨37, 9, 0, 36, 0xa08a2024, 0x0, 8, 0x0, 0xff0f00faff0f00f500000000ff0f00f00000000000000000ff0f00f03c000000⟩
def t4_293 : Rule := ⟨293, 73, 0, 292, 0x208828ac, 0x0, 8, 0x0, 0x900600000960000006900000600900000000f⟩
def t4_635917 : Rule := ⟨635917, 158979, 0, 635916, 0x2000000824, 0x0, 0, 0x0, 0x0⟩
def t4_41 : Rule := ⟨41, 10, 0, 40, 0x200a2888, 0x0, 6, 0x0, 0x7ffda0ffff00ffff00bffe50c0030⟩

def stage4 : List Rule := [t4_5, t4_13, t4_17, t4_29, t4_37, t4_293, t4_635917, t4_41]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t4_5 : Rule.Good data 2 2 t4_5 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t4_13 : Rule.Good data 2 2 t4_13 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t4_17 : Rule.Good data 2 2 t4_17 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t4_29 : Rule.Good data 2 2 t4_29 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t4_37 : Rule.Good data 2 2 t4_37 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t4_293 : Rule.Good data 2 2 t4_293 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t4_635917 : Rule.Good data 2 2 t4_635917 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t4_41 : Rule.Good data 2 2 t4_41 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

theorem pass4 : ∀ r ∈ stage4, Rule.Good data 2 2 r := by
  unfold stage4
  simp only [List.forall_mem_cons]
  exact ⟨good_t4_5, good_t4_13, good_t4_17, good_t4_29, good_t4_37, good_t4_293, good_t4_635917, good_t4_41, by simp⟩

def gate4 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := screen16 data us vs a b
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_5.mark) (rightSide 2 us vs t4_5.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_5.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 5) 5) (Nat.mod b 5)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_13.mark) (rightSide 2 us vs t4_13.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_13.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 13) 3) 13) 9) 9) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 13) 3) 13) 9)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_17.mark) (rightSide 2 us vs t4_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 17) 4) 17) 7) 7) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 17) 4) 17) 7)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_29.mark) (rightSide 2 us vs t4_29.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_29.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 29) 7) 29) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 29) 7) 29) 10)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_37.mark) (rightSide 2 us vs t4_37.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_37.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 37) 9) 37) 8) 8) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 37) 9) 37) 8)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_293.mark) (rightSide 2 us vs t4_293.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_293.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 293) 73) 293) 8) 8) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 293) 73) 293) 8)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_635917.mark) (rightSide 2 us vs t4_635917.mark)) (Nat.mul n (shortCode t4_635917 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t4_41.mark) (rightSide 2 us vs t4_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t4_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 10) 41) 6) 6) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 10) 41) 6)))) 16)))
  bif Nat.beq z 0 then 0 else
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric4 : Keeps data 2 2 gate4 := by
  have e : gate4 = fun us vs a b => sweep 2 us vs a b (screen16 data us vs a b) stage4 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact four_gate evenData roots16 pass4 he hu hv hx hy hc

def t6_7 : Rule := ⟨7, 1, 0, 4, 0x2000880024, 0x80020808, 7, 0x0, 0x8001100200800c9200044008020022488610022220020002000600081001124145000604400400014500220600200000000380001f8000⟩
def t6_9 : Rule := ⟨9, 1, 3, 4, 0x20000884, 0x80802020, 9, 0x0, 0x49400009300001248500000a100000a800000008e00000e40000e400000004b00000930000124540000214000028400000003c00003c00001c100000004b000009a00001254200001500000850000000038000038000038000⟩
def t6_635917 : Rule := ⟨635917, 105986, 0, 375995, 0x20, 0x2080020000, 0, 0x0, 0x0⟩
def t6_13 : Rule := ⟨13, 2, 0, 3, 0x202080080c, 0xa0080, 13, 0x0, 0xa00207020000000005007000e1240000000000000000000000000000008400446200000000042046008c24a42003206800000000218d00020c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140040a84000000000a00a801504925001123400000000028e800106000000000000000000000000000000012800890a400000000145480011401c0000e00000000000007000000000⟩
def t6_19 : Rule := ⟨19, 3, 0, 7, 0x2002c, 0x20802000, 13, 0x0, 0x1a84a8000035550028c0000002a449871680000d0b44007400000008b0000000000000000000000000000000000000000000000000000000000000f027000001e3880306000000313242aad00000a568800a900000011600000000000000000000000000000002b12300000571c00314000000391240000000000000000000000000000000000000000000000000000000000000000000000000000000000000001472900001a94c004680000001940000e00000000038000000000007000⟩
def t6_31 : Rule := ⟨31, 5, 0, 25, 0x20000a0088, 0x2820, 9, 0x0, 0x18fad1f95600f8801aa00be3cfcade004bc019b24d5de8bd8f003d400d1803755deb5ac00b7003b6480000000000000000000073ea6767500770014e00000000000000000000001f3aee5ed4005f005d925c00001c00001c0000000⟩
def t6_37 : Rule := ⟨37, 6, 0, 26, 0x20004, 0x820a8, 14, 0x0, 0x8d5f5a96f0028c0000000000000f6a4baeef5ff7401fa00000000000002f6003a3ef42df004380000000000000edc939f773ffb801f9000000000000037a000000000000000000000000000000000153bea56dc005500000000000003ec49000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3e7e7ff3007f000000000000007f0007000e00000007000000000000000000⟩
def t6_43 : Rule := ⟨43, 7, 0, 36, 0x2080880028, 0x20022080, 8, 0x0, 0xf3f77f8ef004fef692d5ef9ebf60057b6e00ebfbbf577002ff7a49af5f757ed003d6de00000000000000000000e7fcff39f001fdfd247abeebddb006adbe000001c0038000038000⟩
def t6_73 : Rule := ⟨73, 12, 0, 64, 0xa0082004, 0x2000800820, 10, 0x0, 0xdddfc00007bff401def7a4bbfef00003f77f003fffa000000000000000000000000000000000000000000000007eefc0000afff801ebfb927efdf00003fcff006fff60000000000000000000000002fcff000035ffb007d7bf24f7fdc0000feefc017fff0007000000000e00007000000⟩
def t6_61 : Rule := ⟨61, 10, 0, 47, 0x20a4, 0xa00a0000, 9, 0x0, 0xe5ae7fe57ffffa480000ab6abfeb5ffffc9200007ffffffffffffe000000316f1ff97bffff9200001fffffffffffff8000000fffffffffffffc0000000e00e00e00000000⟩
def t6_109 : Rule := ⟨109, 18, 0, 63, 0x200020a8, 0x2080000800, 10, 0x0, 0x1ff007ffdfffbf803fa920000000000000000000000001ff007ffefffdf803fc49007bc01fdff5ffee00df80001ff007ffbfff7f803f7240077c01fbfebffde00bf8000000000000000000000000007dc01fefdeffbe007f80000380001c01c0000000000⟩
def t6_67 : Rule := ⟨67, 11, 0, 37, 0x20008a2004, 0xa0000880, 16, 0x0, 0x7fffe00000000000007fffe00007fffe49007effe00000000000003fffe000077ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe00000000000007fffe00007ffff24007fbfe00000000000006fffe00007dffe00000000000000000000000000000000000000000000000000000000000000000000000000007fffe00000000000007fffe00007fffe92007f7fe00000000000005fffe00007bffe00000038000000000000000000e00000007000⟩
def t6_79 : Rule := ⟨79, 13, 0, 23, 0x200000200c, 0xa08808a0, 10, 0x0, 0x1ff007ffffffff803fe920000000000000000000000001ff007ffffffff803fe490077c01fbffbfffe00ff80001ff007ffffffff803ff24007dc01feffefffe00ff8000000000000000000000000007bc01fdffdfffe00ff8000000000038000038007000⟩
def t6_97 : Rule := ⟨97, 16, 0, 35, 0x20a00020ac, 0x820800, 11, 0x0, 0x1fedfffc0000fbffffe4900003f6ffff80001dfffffe4800007ffffff00003ffffff800000000000000000000000000000000000000000000000000000003fb7fff80001efffffd2400007ffffff00003ffffff8000000ffffffe00007ffffff000000007e000000001c0000000⟩
def t6_139 : Rule := ⟨139, 23, 0, 96, 0x20082804, 0x20800200a8, 10, 0x0, 0x1ffffffc0000fffffff24007ffffff00003ffffff924017ffeffc0000f7ffffe00000000000000000000000000000000000000000000000007ffffff00003ffffffa4801bfff7fc0000fbffffe00003fff7ff00003bfffff8000000000e000000001f8000⟩
def t6_157 : Rule := ⟨157, 26, 0, 12, 0xa0828, 0x2080002000, 10, 0x0, 0x3ffbffffdfffff2400000017ff7ffffbffffa480000007ffffffffffffe000000001bffbffffdffff9240000007ffffffffffffe000000001fffffffffffff8000000007007000038000000⟩
def t6_223 : Rule := ⟨223, 37, 0, 183, 0x80880008, 0x2020000820, 15, 0x0, 0x1ff007fffe000000001ffff803ff24000000000000000000000000000000000000007fc01ffff8000000007fffe00ffa480000df803efff000000000ff7fc01ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff007fffe000000001ffff803fe4900002fe00f7ffc000000003fbff007fc00000000000000000000000000000000000000007f803bfff000000000fdffc01ff000000000000000e000000000001c0038000⟩
def t6_277 : Rule := ⟨277, 46, 0, 160, 0xa0000008, 0x8208a0, 14, 0x0, 0x7fc0000fffffffff00003fe000000000000000000000000000000000000000000000000000000000000000000000001ff00003ffffffffc0000ff8000000007fc0000ffffbffbf00003ee490000001ff00003ffffffffc0000ff8000000007fc0000fffeffeff00003bf240000000000000000000000000000000000000000000000000000000000000000000001ff00003fffdffdfc0000f7a4800000000000000001c01c0000007000⟩

def stage6 : List Rule := [t6_7, t6_9, t6_635917, t6_13, t6_19, t6_31, t6_37, t6_43, t6_73, t6_61, t6_109, t6_67, t6_79, t6_97, t6_139, t6_157, t6_223, t6_277]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_7 : Rule.Good data 2 3 t6_7 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_9 : Rule.Good data 2 3 t6_9 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_635917 : Rule.Good data 2 3 t6_635917 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_13 : Rule.Good data 2 3 t6_13 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_19 : Rule.Good data 2 3 t6_19 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_31 : Rule.Good data 2 3 t6_31 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_37 : Rule.Good data 2 3 t6_37 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_43 : Rule.Good data 2 3 t6_43 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_73 : Rule.Good data 2 3 t6_73 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_61 : Rule.Good data 2 3 t6_61 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_109 : Rule.Good data 2 3 t6_109 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_67 : Rule.Good data 2 3 t6_67 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_79 : Rule.Good data 2 3 t6_79 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_97 : Rule.Good data 2 3 t6_97 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_139 : Rule.Good data 2 3 t6_139 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_157 : Rule.Good data 2 3 t6_157 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_223 : Rule.Good data 2 3 t6_223 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t6_277 : Rule.Good data 2 3 t6_277 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

theorem pass6 : ∀ r ∈ stage6, Rule.Good data 2 3 r := by
  unfold stage6
  simp only [List.forall_mem_cons]
  exact ⟨good_t6_7, good_t6_9, good_t6_635917, good_t6_13, good_t6_19, good_t6_31, good_t6_37, good_t6_43, good_t6_73, good_t6_61, good_t6_109, good_t6_67, good_t6_79, good_t6_97, good_t6_139, good_t6_157, good_t6_223, good_t6_277, by simp⟩

def gate6 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 3 us vs
  let z := full n
  let z := Nat.land z (launch3 us vs a b t6_7)
  let z := Nat.land z (launch3 us vs a b t6_9)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (launch3 us vs a b t6_635917)
  let z := Nat.land z (launch3 us vs a b t6_13)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (launch3 us vs a b t6_19)
  let z := Nat.land z (launch3 us vs a b t6_31)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (launch3 us vs a b t6_37)
  let z := Nat.land z (launch3 us vs a b t6_43)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (launch3 us vs a b t6_73)
  let z := Nat.land z (launch3 us vs a b t6_61)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (launch3 us vs a b t6_109)
  let z := Nat.land z (launch3 us vs a b t6_67)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (launch3 us vs a b t6_79)
  let z := Nat.land z (launch3 us vs a b t6_97)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (launch3 us vs a b t6_139)
  let z := Nat.land z (launch3 us vs a b t6_157)
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (launch3 us vs a b t6_223)
  let z := Nat.land z (launch3 us vs a b t6_277)
  bif Nat.beq z 0 then 0 else
  z

def t12_16 : Rule := ⟨16, 1, 2, 9, 0x2020082828, 0x0, 16, 0x0, 0x10000000200000030100000c0400000000100000002000030001000c0004000000001000000020030000010c00000400a0a0a0b0a0a0a0a70000000d0000000020000000100000030400000c0100000000200000001000030004000c0001000000002000000010030000040c0000010050505070505050530000000c0000000⟩
def t12_5 : Rule := ⟨5, 1, 0, 4, 0x200082208c, 0x0, 5, 0x0, 0x140a841204821002805300c0⟩
def t12_13 : Rule := ⟨13, 1, 0, 12, 0x20800808a4, 0x0, 13, 0x0, 0x4080000002010000800002000510008002000400100082000400001002800400000012008400000002100480000002001400800002000410008002000400100080000400001000a80400000010200c00000000300⟩
def t12_293 : Rule := ⟨293, 73, 0, 292, 0x208828ac, 0x0, 8, 0x0, 0x900600000960000006900000600900000000f⟩
def t12_635917 : Rule := ⟨635917, 52993, 0, 635916, 0x2000000824, 0x0, 0, 0x0, 0x0⟩
def t12_37 : Rule := ⟨37, 3, 0, 36, 0xa08a2024, 0x0, 24, 0x0, 0x9000000006064200000081900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000009098100000042600000000000000000000000006000000009001c0200803400400000000108080528502020200000000805120800208450000000000000000000000000000000000002c100c3004380000000000000200528500805000000000000100a14a0040a000000000001c200c300834000000000000000000000000010000000040a2104001048a0800000000204040a14a010109000000006002c01004038000000000000000000c3000000⟩
def t12_17 : Rule := ⟨17, 4, 0, 16, 0x20a08008a8, 0x0, 7, 0x0, 0x70d0eb00000000b0e0d700000000e0b0eb5d070d7a00003c0⟩
def t12_29 : Rule := ⟨29, 7, 0, 28, 0x20800a080c, 0x0, 10, 0x0, 0xff0000ff00fd00007f500000000000000000000000000000000000000000fe0000bfa0ff0000ff000c0000300⟩
def t12_61 : Rule := ⟨61, 5, 0, 60, 0x20a0820884, 0x0, 22, 0x0, 0xa08500500500520a50000000000000000000000000000000000000000000000000504a00a00a00a105a0000000000000000000000300c020210c4001304808000000000000000000000001004020660180024099080c0030806901300c4069020000000000000000000000000000508809f00f6022050c0030401a0f0000f0a401000000000000000000000000000000000000000000000c003080250f0000f05802000000a04406f00f90110a00000000000000000000000c0030409602300c809601020080109902400180660400000000000000000000000300c010120c80023084040c003000000000000000000⟩
def t12_73 : Rule := ⟨73, 6, 0, 72, 0xa00228a0, 0x0, 17, 0x0, 0x8085052020057d5a0063e0bc9000741d00851401452008aa2003e270d8bc00900600000000000000000003d1b0e47c006009004a28028a100455100093d07c6000b82e00404a0a10100abea5000000000000000000000000000000000003789062dc000eb00072c00038d00e69b00b1c00034e00d967003b46091ec000d7000c000000030000000⟩
def t12_97 : Rule := ⟨97, 8, 0, 96, 0x20208a20a0, 0x0, 33, 0x0, 0x73400900b000002800000e006001cd0005e6008003000003c00000c002009b500026600c00b000005500000e0030099800000000000000000000000000000000000000000000000000000000000000000000098a00700400000ff00000100d00a26000000000000000000000000000000000000000000000000000000000000000000000d5d00200000000d700000000800757a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045300f00b000008200000e00f00c510008a300f007000004100000d00f00ca2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eae00100000000eb00000000400bab50000000000000000000000000000000000000000000000000000000000000000000064500b00800000ff00000200e0051900000000000000000000000000000000000000000000000000000000000000000000019900c00700000aa00000d00300664000ad9004003000003c00000c0010067a000b38006007000001400000d009002ce00000000000c0000000000003000000000⟩
def t12_109 : Rule := ⟨109, 9, 0, 108, 0x20008a2804, 0x0, 24, 0x0, 0x3d007c000d00eb00eb00700a210048a00d00b5005e00700d82008270000075005d00050000000000000000000000000000000000000000000000000e410041b00000ba00ae000a05120084500e007a00ad00b0003e00bc000e00d700d700b00000000000000000000000000000000000000000000000000dd00007700b006e00b900e000000000000000000000000000000000000000000000000007be00bed006009d007600900bcc0033e00700db00e700d000000000000000000000000000000000000000000000000007cc0033d00b00e700db00e00b7d007de009006e00b900600000000000000000000000000000000000000000000000000ee0000bb007009d007600d0000c00300000000000000000⟩
def t12_157 : Rule := ⟨157, 13, 0, 156, 0x208000a4, 0x0, 20, 0x0, 0x9f0fe0f7df0bf0f60000f005d0ad7a07500f500000000000000000000000fc0fb0dff70ef03f00007d0bb07ebd0ee07d000000000000000000000000f30de0d2870b70cf0000ed0f7026980df07b0000de0fb019640ef0b70000f30ed0e14b07b0cf000000000000000000000000be0770bd7e0dd0be0000fc0f70effb0df03f000000000000000000000000f00ae05eb50ba00fa0006f0fd0fbef07f0f900000c000000000000300⟩
def t12_181 : Rule := ⟨181, 15, 0, 180, 0x808a0084, 0x0, 32, 0x0, 0xd7000007d0fb0800000020ef07d00000eb00000be0f70400000010df0be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb00000bb0df07000000d0f70ee00000d700000b207f07000000d0fd08e0000000000000000000000000000000000000ff00000de0bd07000000d07e0b700000be00000ff0dd0b000000e0770ff00000000000000000000000000000000000001400000ee0eb0400000010eb0bba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000dd0d70800000020d707750000000000000000000000000000000000007d00000ff0ee07000000d0bb0ff00000ff00000ed07e0b000000e0bd07b0000000000000000000000000000000000000eb00000710bf0b000000e0fe04d00000d700000770ef0b000000e0fb0dd0000000000000000003000000c0000000⟩
def t12_193 : Rule := ⟨193, 16, 0, 192, 0x20200a2820, 0x0, 29, 0x0, 0xecb70de3b0b000f00000000f000e0a7770ddda0a0005000000005000aad79e0b6d70f000f00000000f000f077e906bdd0f000d000000007000f000000000000000000000000000000bbd6097ee0f000e00000000b000f0eb6d079eb0f000f00000000f000f05bbb0eee505000a00000000a00055dc7b0ed3707000f00000000f000d000000000000000000000000000000dcff0ff370e000b00000000e000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3fb0efcf0d0006000000009000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3f70dfcf0e0009000000006000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecff0ff3b0d000700000000d000700c000003000000000000000000000⟩
def t12_229 : Rule := ⟨229, 19, 0, 228, 0xa0802084, 0x0, 16, 0x0, 0xdf0bffe0f707ffd0fb0f7df0ef0bffe00000000000000000bf0bffe0fe04ff10fe0fbef0bf07d7d0fd0f7df07f0bebe07f07ffd0fd08ff200000000000000000f70fbef0df07ffd0ef07ffd0fb0bffe00000000000000000eb04eb10eb0bebeaff0fd7f0ff0728d0ff0febf0ff0b14e0d708d720d707d7d500000000000300c0⟩
def t12_241 : Rule := ⟨241, 20, 0, 240, 0x20808a2880, 0x0, 26, 0x0, 0x7000d00d7d7007000d0f07d0fa000000000000000000000000000000000000000000000000000000000000000000000000000000b000700b7de00d000e0f0ff0f00000000000000000000000000000000000000000000000000000b000d00ffff007000e0e07d0b07000700febf00d000d0e0ff0b0b000b00fd7f00e000e0d0ff0707000e00ffff00b000d0d0be07000000000000000000000000000000000000000000000000000007000b007bed00e000d0f0ff0f0000000000000000000000000000000000000000000000000000000000000000000000000000000b000e00ebeb00b000e0f0be0f500000000000000000000000000f000f00eebb00f000f070d70d0000000000000000000000000007000f007ffd00f000d0b0eb0e0b000f00bffe00f000e070d70d000000000000000000000000000f000f00dd7700f000f0b0eb0e0c0000000000000000300000000⟩
def t12_277 : Rule := ⟨277, 23, 0, 276, 0x2080020824, 0x0, 37, 0x0, 0xff0b00000000e0ff00d000ff00000ff000700fd0f00000000f07f00f000fb00000ef000f000000000000000000000000000000000000000bf0f00000000f0fe00f0007f00000fd000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f0f00000000f0fd00f000bf00000fe000f000000000000000000000000000000000000000fe0f00000000f0bf00f000f700000df000f00ff0700000000d0ff00e000ff00000ff000b0000000000000000000000000000000000000000000000000000000000000000000000000000df0f00000000f0f700b000ff00000ff000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0e00000000b0ff00f0000e00000b0000fa0fb0f00000000f0ef00f0007f00000fd000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f70f00000000f0df00f000bf00000fe000f00ff0d0000000070ff00f0000d0000070000f50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef0f00000000f0fb007000ff00000ff000d00000000000000000000000030000000c00000⟩
def t12_313 : Rule := ⟨313, 26, 0, 312, 0x20808200a0, 0x0, 30, 0x0, 0xe000ff0000ff000b0b00a5005a00e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff0000ff000f0f00ff00ff00f0f000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000ff0000ff000f0f00ff00ff00f0f000ff0000ff000f0f00ff00ff00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000ff0000ff000707005a00a500da000000000000000000000000000000d000ff0000ff00070900ff00ff0060000000000000000000000000000000000000000000000000000000000000c000ff0000ff00030f006f00f900f03000ff0000ff000c0f00f700df00f00000000000000000000000000000000000000000000000000000000000003000ff0000ff000c0f00fb00ef00f0c000ff0000ff00030f009f00f600f0000000000000000000000000000000000000000000000000000000000000e000ff0000ff000b0600ff00ff0090300000000000000c00000000000000⟩
def t12_349 : Rule := ⟨349, 29, 0, 348, 0x2884, 0x0, 31, 0x0, 0xff0f00f00000000f00f0ff0f0f0f0f0fd0f00300000000c00f07f0f0f0f0f00000000000000000000000000000000ff0d00f00000000f0070ff0f0f0f0f000000000000000000000000000000000000000000000000000000000000000fa0f00d00000000700f0af0d0d0707500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f50f00e00000000b00f05f0e0e0b0ba00000000000000000000000000000000000000000000000000000000000000ff0e00f00000000f00b0ff0f0f0f0f00000000000000000000000000000000fe0f00300000000c00f0bf0f0f0f0f0ff0f00f00000000f00f0ff0f0f0f0f00000000000000000000000000000000ff0f00d00000000700f0ff060f0f0900000000000000000000000000000000ff0f00d00000000700f0ff0f0f0f0f00000000000000000000000000000000ff0f00e00000000b00f0ff0f0f0f0f00000000000000000000000000000000ff0f00e00000000b00f0ff090f0f060000000c000000003000000000000000⟩
def t12_409 : Rule := ⟨409, 34, 0, 408, 0x20a0082880, 0x0, 22, 0x0, 0xf00f000ffffb00effff00000000000000000000000000000000000000000000000f00f000ffff700dffff000000000000000000000000000000000000000000000000000000000000000000000f00f000ebfff00fffeb000f00f000dffff00ffff7000f00f000ff1bf00fe4ff500f00f000ffdfd007f7ff000d007000fffbf00fefff00000000000000000000000000000000000000000000000e00b000fff7f00fdfff000f00f000ffefe00bfbff000f00f000ff27f00fd8ffa00f00f000effff00ffffb000f00f000d7fff00fffd70000000000003000000c000⟩
def t12_337 : Rule := ⟨337, 28, 0, 336, 0xa08a0820, 0x0, 25, 0x0, 0xef0b00e0fb00b0fe000bf0e50fe0f00f0bf00f0ff000ff0f000000000000000000000000000df0f00f0f700f0ff000ff0f0000000000000000000000000000000000000000000000000000ef0f00f0fb00f0ff000ff0f000000000000000000000000000fd0f00f07f00f0ff000ff0f00df0700d0f70070fd0007f0da000000000000000000000000000000000000000000000000000df0f00f0f700e0ff000ff0b000000000000000000000000000ff0f00f0ff00f0ef000fb0f00ef0f00f0fb00f0ff000ff0f00000000000000000000000000000000000000000000000000000000000000000000000000000df0f00f0f700f0ff000ff0f00ff0f00f0ff00f0df000f70f000000000000000000000000000ef0f00f0fb00d0ff000ff0700300000000c00000000000000⟩
def t12_41 : Rule := ⟨41, 10, 0, 40, 0x200a2888, 0x0, 6, 0x0, 0x7ffda0ffff00ffff00bffe50c0030⟩
def t12_373 : Rule := ⟨373, 31, 0, 372, 0x880824, 0x0, 41, 0x0, 0xdf0f0000000f0000ff0000f0000000f0f700f0f00ff0f0000000f0000ff0000f0000000f0ff00f0f0000000000000000000000000000000000000000000ff0f0000000e0000ff0000b0000000f0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff07000000020000ff000080000000d0ff0070d5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000f0000d70000f0000000f0ff00f0f00ff0f0000000f0000eb0000f0000000f0ff00f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0b000000010000ff000040000000e0ff00b0ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000d0000ff000070000000f0ff00f0f0000000000000000000000000000000000000000000ff0f0000000f0000ff0000f0000000f0ff00f0f00ef0f0000000f0000ff0000f0000000f0fb00f0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0f0000000e0000ff0000b0000000f0ff00f0f0000000000000000000000000000000000000000000ff0f0000000d0000ff000070000000f0ff00f0f0000000000000c0000000000300000000000000000⟩
def t12_397 : Rule := ⟨397, 33, 0, 396, 0x220a4, 0x0, 27, 0x0, 0xf0f000f00f00ffffff00f00f000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00dfebf700f00f000f0f000f00f00fbd7ef00f00f000f0f000f00f007dff7d00f00f500f0f000f00f00beffbe00f00fa00f0f000f00f00f7ebdf00f00f000f0f000f00f00efd7fb00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f000000000000000000000000000000000000000000000000000000000f0f000f00f00ffffff00f00f00000000000000000c3000000000⟩
def t12_457 : Rule := ⟨457, 38, 0, 456, 0x2080802820, 0x0, 16, 0x0, 0xf0ff0f0febffebf50000000000000000f07d0f0ffffffff0f0be0f0ffffffff00000000000000000f0ff0f0fd7ffd7fa0000000000000000f0ff0f0effffffb0e0ff0b0ffffffff0d0ff070ffffffff0f0ff0f0ffffffff0f0ff0f0ffffffff0e0ff0b0ffffffff0d0ff070ffffffff0f0ff0f0dffffff7030000c0000000000⟩
def t12_433 : Rule := ⟨433, 36, 0, 432, 0xa08800a0, 0x0, 31, 0x0, 0xff000f0f000ff000ff000f0f000ff00ff000d0f000ff000ff000f07000ffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb000f0d000ff000ff00070f000ef000000000000000000000000000000000ff000b07000ff000ff000d0e000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000f0f000ff000ff000f0f000ff00ff000f0f000ff000ff000f0f000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00070b000ff000ff000e0d000ff000000000000000000000000000000000f7000f0e000ff000ff000b0f000df00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000e0f000ff000ff000f0b000ff50ff000f0f000ff000ff000f0f000ff000c0000000000000000000000000300⟩
def t12_421 : Rule := ⟨421, 35, 0, 420, 0x2020882004, 0x0, 18, 0x0, 0xf0ff00ff0f0ffffff0000000000000000000f0ff00ff0f0ffffff0f0fd007f0f0bffffe0000000000000000000000000000000000000f0fe00bf0f07ffffd0f0ff00ff0f0ffffff0000000000000000000f0ff00ff0f0ffffff0000000000000000000f0fb00ef0f0bffffeaf0ff00ff0f0ffffff0f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0f0ff00ff0f0ffffff0f0f700df0f07ffffd50000000000030000c0⟩

def stage12 : List Rule := [t12_16, t12_5, t12_13, t12_293, t12_635917, t12_37, t12_17, t12_29, t12_61, t12_73, t12_97, t12_109, t12_157, t12_181, t12_193, t12_229, t12_241, t12_277, t12_313, t12_349, t12_409, t12_337, t12_41, t12_373, t12_397, t12_457, t12_433, t12_421]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_16 : Rule.Good data 6 2 t12_16 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_5 : Rule.Good data 6 2 t12_5 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_13 : Rule.Good data 6 2 t12_13 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_293 : Rule.Good data 6 2 t12_293 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_635917 : Rule.Good data 6 2 t12_635917 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_37 : Rule.Good data 6 2 t12_37 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_17 : Rule.Good data 6 2 t12_17 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_29 : Rule.Good data 6 2 t12_29 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_61 : Rule.Good data 6 2 t12_61 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_73 : Rule.Good data 6 2 t12_73 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_97 : Rule.Good data 6 2 t12_97 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_109 : Rule.Good data 6 2 t12_109 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_157 : Rule.Good data 6 2 t12_157 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_181 : Rule.Good data 6 2 t12_181 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_193 : Rule.Good data 6 2 t12_193 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_229 : Rule.Good data 6 2 t12_229 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_241 : Rule.Good data 6 2 t12_241 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_277 : Rule.Good data 6 2 t12_277 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_313 : Rule.Good data 6 2 t12_313 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_349 : Rule.Good data 6 2 t12_349 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_409 : Rule.Good data 6 2 t12_409 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_337 : Rule.Good data 6 2 t12_337 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_41 : Rule.Good data 6 2 t12_41 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_373 : Rule.Good data 6 2 t12_373 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_397 : Rule.Good data 6 2 t12_397 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_457 : Rule.Good data 6 2 t12_457 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_433 : Rule.Good data 6 2 t12_433 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t12_421 : Rule.Good data 6 2 t12_421 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

theorem pass12 : ∀ r ∈ stage12, Rule.Good data 6 2 r := by
  unfold stage12
  simp only [List.forall_mem_cons]
  exact ⟨good_t12_16, good_t12_5, good_t12_13, good_t12_293, good_t12_635917, good_t12_37, good_t12_17, good_t12_29, good_t12_61, good_t12_73, good_t12_97, good_t12_109, good_t12_157, good_t12_181, good_t12_193, good_t12_229, good_t12_241, good_t12_277, good_t12_313, good_t12_349, good_t12_409, good_t12_337, good_t12_41, good_t12_373, good_t12_397, good_t12_457, good_t12_433, good_t12_421, by simp⟩

def gate12 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := full n
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs (stopMask t12_16)) (rightSide 2 us vs t12_16.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_16.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 16) 16) (Nat.mod b 16)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_5.mark) (rightSide 2 us vs t12_5.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_5.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 5) 5) (Nat.mod b 5)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_13.mark) (rightSide 2 us vs t12_13.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_13.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 13) 13) (Nat.mod b 13)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_293.mark) (rightSide 2 us vs t12_293.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_293.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 293) 73) 293) 8) 8) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 293) 73) 293) 8)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_635917.mark) (rightSide 2 us vs t12_635917.mark)) (Nat.mul n (shortCode t12_635917 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_37.mark) (rightSide 2 us vs t12_37.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_37.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 37) 3) 37) 24) 24) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 37) 3) 37) 24)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_17.mark) (rightSide 2 us vs t12_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 17) 4) 17) 7) 7) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 17) 4) 17) 7)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_29.mark) (rightSide 2 us vs t12_29.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_29.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 29) 7) 29) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 29) 7) 29) 10)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_61.mark) (rightSide 2 us vs t12_61.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_61.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 61) 5) 61) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 61) 5) 61) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_73.mark) (rightSide 2 us vs t12_73.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_73.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 73) 6) 73) 17) 17) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 73) 6) 73) 17)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_97.mark) (rightSide 2 us vs t12_97.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_97.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 97) 8) 97) 33) 33) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 97) 8) 97) 33)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_109.mark) (rightSide 2 us vs t12_109.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_109.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 109) 9) 109) 24) 24) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 109) 9) 109) 24)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_157.mark) (rightSide 2 us vs t12_157.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_157.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 157) 13) 157) 20) 20) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 157) 13) 157) 20)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_181.mark) (rightSide 2 us vs t12_181.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_181.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 181) 15) 181) 32) 32) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 181) 15) 181) 32)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_193.mark) (rightSide 2 us vs t12_193.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_193.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 193) 16) 193) 29) 29) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 193) 16) 193) 29)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_229.mark) (rightSide 2 us vs t12_229.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_229.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 229) 19) 229) 16) 16) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 229) 19) 229) 16)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_241.mark) (rightSide 2 us vs t12_241.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_241.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 241) 20) 241) 26) 26) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 241) 20) 241) 26)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_277.mark) (rightSide 2 us vs t12_277.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_277.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 277) 23) 277) 37) 37) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 277) 23) 277) 37)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_313.mark) (rightSide 2 us vs t12_313.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_313.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 313) 26) 313) 30) 30) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 313) 26) 313) 30)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_349.mark) (rightSide 2 us vs t12_349.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_349.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 349) 29) 349) 31) 31) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 349) 29) 349) 31)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_409.mark) (rightSide 2 us vs t12_409.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_409.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 409) 34) 409) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 409) 34) 409) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_337.mark) (rightSide 2 us vs t12_337.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_337.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 337) 28) 337) 25) 25) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 337) 28) 337) 25)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_41.mark) (rightSide 2 us vs t12_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 10) 41) 6) 6) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 10) 41) 6)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_373.mark) (rightSide 2 us vs t12_373.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_373.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 373) 31) 373) 41) 41) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 373) 31) 373) 41)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_397.mark) (rightSide 2 us vs t12_397.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_397.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 397) 33) 397) 27) 27) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 397) 33) 397) 27)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_457.mark) (rightSide 2 us vs t12_457.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_457.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 457) 38) 457) 16) 16) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 457) 38) 457) 16)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_433.mark) (rightSide 2 us vs t12_433.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_433.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 433) 36) 433) 31) 31) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 433) 36) 433) 31)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t12_421.mark) (rightSide 2 us vs t12_421.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t12_421.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 421) 35) 421) 18) 18) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 421) 35) 421) 18)))) 16)))
  bif Nat.beq z 0 then 0 else
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric12 : Keeps data 6 2 gate12 := by
  have e : gate12 = fun us vs a b => sweep 2 us vs a b (full (width 2 us vs)) stage12 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inl rfl) pass12 he hu hv hx hy hc

def t24_32 : Rule := ⟨32, 1, 2, 17, 0x2020082828, 0x0, 32, 0x0, 0x10000000000000002000000000000003010000000000000c040000000000000000100000000000000020000000000003000100000000000c000400000000000000001000000000000000200000000003000001000000000c000004000000000000000010000000000000002000000003000000010000000c000000040000000000000000100000000000000020000003000000000100000c000000000400000000000000001000000000000000200003000000000001000c000000000004000000000000000010000000000000002003000000000000010c0000000000000400a0a0a0a0a0a0a0b0a0a0a0a0a0a0a0a7000000000000000d000000000000000020000000000000001000000000000003040000000000000c010000000000000000200000000000000010000000000003000400000000000c000100000000000000002000000000000000100000000003000004000000000c000001000000000000000020000000000000001000000003000000040000000c000000010000000000000000200000000000000010000003000000000400000c000000000100000000000000002000000000000000100003000000000004000c000000000001000000000000000020000000000000001003000000000000040c000000000000010050505050505050705050505050505053000000000000000c000000000000000⟩
def t24_73 : Rule := ⟨73, 3, 0, 72, 0xa00228a0, 0x0, 25, 0x18001700000016151413000000000000120000001110000f00000e00000d0000000000000000000000000c00000b00000a000908000000070000000000000605040300000002000100, 0x82004140800002014100820010000083000c3000c20000040200001818040010242400008000099400080000200016600000009020041200841008060000408420001200008400081201081100008012008402000044204a80001000014000040002a100010480040a00a010021040001001828000400100028240040004020203400001c08080100005000008000280002000005050a00000400014000100000a0a008010103800002c0404020002002414000800200014180080002084008050050200120800085400020000280000800015204220000402100480100008810804810002100004800042102000060100821004820040900000006680004000010002990000100002424080020181800004020000043000c3000c10000080041008280400001028200410000000000000c3000000000000⟩
def t24_97 : Rule := ⟨97, 4, 0, 96, 0x20208a20a0, 0x0, 25, 0x18000017001600001500000000000014000000000013001200000000000000001100100f0000000000000e0000000d00000c0000000b0000000000000a090008000000000000000007000600000000000500000000000004000003000200000100, 0x4003801002c3800402c001002000c01412800284140300080000084088091460220120000000010021302c380c4800400005a80010201000040804002a50802016940000000016940802001040960002288000960104001281420012000084008142840018500010a8002a040005240004001004c88002231004001004894004088000022010016210a01a0040000000000100a40a5502500800000000002005805a846800804400001102002912008002008c4400113200800200024a0002054001508000a1800214281002100004800428148002080690001144000690208004010296800000000296804010a5400201020000804080015a000020012301c340c84008000000004804406289011021000001000c0282140014828030004008003402001c3400801c00200000000000003c000000000000⟩
def t24_17 : Rule := ⟨17, 2, 0, 16, 0x20a08008a8, 0x0, 10, 0x0, 0x6902400180960180024000000000004101282840280403c010000850052a0004a00a15140803c020820214148000000c3000⟩
def t24_193 : Rule := ⟨193, 8, 0, 192, 0x20200a2820, 0x0, 25, 0x18000000000017001600001500000014000000000000000000000000000000000000000000000000000013000000000012000000000011000000000000001000000000000000000000000000000000000f00000e0d000000000000000000000000000000000000000000000c0b00000a000000000000000000000000000000000009000000000000000800000000000700000000000600000000000000000000000000000000000000000000000000000500000004000003000200000000000100, 0x64d04201a2328c8a4081071902609440162482189401160980b08410c0270410d80304120e00920d40b04841210e01708600221b0a65100d700459a0e48804202c13844300c112c438081000a0658380414102c2590a000110d3850ea0280ab052c70440c640128e7900006db284019304472020c90b3ce0630808d110520805200d05507008502085a4822b01405369c50140e88210841170280a396ca0280d44120a1040a100e0aa0b004a0104a588b1010c6073cd0930404e220c980214db600009e714802630220e34a0d50140570a1cb088000509a4340828201c1a6050008101c23488300c221c83404201127059a200eb008a650d84400610e80708482120d02b04900704820c01b0820e40308210d0190688029184124680229064098e0810251314c4580420b2600000000000c00300000000000⟩
def t24_241 : Rule := ⟨241, 10, 0, 240, 0x20808a2880, 0x0, 25, 0x1817001600000015000000000000141300000000000000000000000000120011000000000000000000000000000000000000000000000000000000100000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000d0c0000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000009000000000000000000000000000000000000000000000000000000080007000000000000000000000000000605000000000000040000000300020100, 0x79812b3459651ce8426d000007544fb42282881ef115d0007760122084a14a12088409dd093007a449192864611ad00c6082170713a084120ac4d0d4820124c780b59082065e02d318404f4210e0275825d80b0481f10dd025d000805502000758077a5289c340e0d1470b01c362850242109780e355cb02d604818034c98030b582825e0c02631c098142883134691c4c2281426064281443238962c8c1142819038c640307a4141ad0c01932c0181206b40d3aac701e9084240a146c380d0e28b0702c3914a0ee01ae00040aa01000ba40bb58f8120d01ba41ae4070842f20218cb407a604109ad01e32480412b0b2350482105c8e0e84106300b58862614989225e00c90bb90211048528521044806ee000ba88f781141442df22ae00000b6421738a69a2cd4819e0000000000c00000000300000000⟩
def t24_313 : Rule := ⟨313, 13, 0, 312, 0x20808200a0, 0x0, 25, 0x180000001700000000000000000000000000000000000000160000001500000000000000000000000000140000000000000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000001211000000000000000000000000000000000000000000000000001000000000000f000000000e00000000000000000d000000000000000000000000000000000000000000000c00000000000000000b000000000a0000000000090000000000000000000000000000000000000000000000000008070000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000500000000000000000000000000040000000300000000000000000000000000000000000000020000000100, 0xbd0a467ec1096043bd91a07e0d2471ea252369c858ab4d18700494197aceb69eb3ad64161003e400761a7bc3eda49d001bc0488027e01c4961340bd802210679ee0e97403c01d6b0bb6d90e3e677023d03c07c80dd9bcb07238092d533ebcc578602c8d05c538eac4a4c31a13ab2c5350827e54da3984126ca715bd8200abb400a41014041a001eea0a96659aa754828215daa659960699a655ba841412ae559a669005778005820280825002dd50541bda8e53648219c5b2a7e410aca34d5c858c32523571ca3a0b134061ea33d7ccab4901c4e0d3d9bb013e03c0bc40ee67c709b6dd0d6b803c02e970779e6084401bd02c86923807e4011203d800b925b7c3de586e0027c0086826b5cd796d735e9829200e18b2d51a1396c4a4578e24b07e0589bdc20690837e6250bd00000000000300c00000000000⟩
def t24_337 : Rule := ⟨337, 14, 0, 336, 0xa08a0820, 0x0, 25, 0x1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170000000000000000000000000000000000160000000000000000000000001500000000000000000000140000000000000000000000000000130000000000120000000000000000000011100000000000000000000000000000000000000f000000000000000e00000000000000000d0000000000000c00000000000000000b000000000000000a00000000000000000000000000000000000009080000000000000000000007000000000006000000000000000000000000000005000000000000000000000400000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100, 0x6b20712281deb742884d08e90deb35932944281168c65ceb704d1b187237baaedc8d24e471005d00d8085fd7f5202700750a7310faded4882217b7af04cd0198bc7142263c98814d3e26404578b1032b17d4e8c04e2d5104440e258bd769d7e258b011108958b44d7eb28ebd711e25620127324dbe028280be718cd840b2df8617d40aa017d492f78e0e4cb857648c693219d52e31b0d8c74ab984c963126ea1d327071ef492be805502be861fb4d021b318e7d0141407db24ce48046a4788ebd714d7eb22d1a9108880d1a47eb96ebd1a47022208ab47203172be8d4c08d1ea202647cb281193c64428e3d1980b320f5ede844112b7b5f08ce00ae00e404afebfa101b00ba058e2724b13b755dec4e18d8b20ed73a631688142294c9acd7b09710b21142ed7b81448e04d60000c000000000000000030000⟩
def t24_41 : Rule := ⟨41, 5, 0, 40, 0x200a2888, 0x0, 15, 0x0, 0x4010b3600009ce0000000000000000802073900006cd0000000000000000b0e00b100004e0aa0a0bd5000057e060908cd0000732000000000000000000000000000000000000000000000000000000000000090604ce0000b31050507ea0000abd070d007200008d050000300000000c0⟩
def t24_433 : Rule := ⟨433, 18, 0, 432, 0xa08800a0, 0x0, 25, 0x180000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000150000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000120000000000001100000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000e0d000000000000000000000000000000000000000000000000000000000000000000000c0b0000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000900000000000000080000000000000700000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000400000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000100, 0x6c123b177f6289fdd4ec84390a11a0fbb11baae44eef0a44a5110dba6fead827abf9ae704404cb687f2371964dc8fd29e31050d88ef7c45eb513dfb227050dfc7e6198a1824a2649bd3f701d6ff1e3f8f28f2fcb4ff97407df479580a6eb9a0256d1f7d071e5a8f0ece3cb3b0f2a5b4d0f1c72c8cae97d6ba3238d34f06db131f6e985526b9f4c4e7904c89e84e573ffcd5b12b623108c46d48dab3ffcea7217913209e7232f9d64aa1976f8c8db60f2cb1c4c5d6be9753134e38f0b2da54f0dcd3c7370f15a78e0bef8b6a4059d76501a9e2fbe02e9ff2d3f4f14f1fc78ff6b80efcbd926452418519867e3fb0a0e44dfbc8ad7a23ef711b0a08c794bf13b2698ec4fe16d320220e759fd5e41b57f65db088052250f7722755d88ddf05885a9c21372bbf9146fee8dc483600300000000000000000000c00⟩
def t24_409 : Rule := ⟨409, 17, 0, 408, 0x20a0082880, 0x0, 25, 0x180000000000170000000000000000000000000000000000000000000000160000000000001500000000000000000000140000001312000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000d0000000000000000000000000000000000000000000000000c00000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000007060000000500000000000000000000040000000000000300000000000000000000000000000000000000000000000200000000000100, 0x2e1efbffd5182457ffefb4b807d20ccf84297d6812f33087d082457ddbbce3cb3ee77d5182070cb1b4eb7f41fdeb1e4e30d0f5e899768f0000f29d662b5f0b5db90cbdda00a77e306e75e0ffd4e52bef4821fbe85b17ff0f1b76bb4701be40d1ee9de4f0d4bb1d7e9a6829a6bd74ee170c25efdf03023c80c0f7fb5830897f034862d7d78921c0fd6201ea4001b1aebeba4e4001ab4a2d58002725d7d758d8002578546bf038491ebeb4612c0fe910c1adfef03013c40c0fbf7a430e8772ebd659416597eb8dd2b0f27b9778b027d80e2dd6ed8f0ffe8da17df8412f7d4a72bff07ae760c7ee5005bbd309dbad0fad466b94f0000f16e9917af0b0c7278d7bf82fed72d8d30e0418abee77cd3c73ddbbea2410be10ccf4816be9421f3304be01d2df7ffea2418abffdf78740000000000003c000000000000⟩
def t24_457 : Rule := ⟨457, 19, 0, 456, 0x2080802820, 0x0, 25, 0x180000000000000000000000000000000017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000150014000000000000000000000000000000130000000000121100000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000d000000000000000000000000000000000000000000000c0000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000900000000080700000000000600000000000000000000000000000005000400000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100, 0x27ca7debcdfd7f73eb7da3d80e9cbdf4614bbee1491f7e36b0552ad36a1a5be5a4a9c7a85503b30bd94c2dc3783167e0cec0eddb2bdf07f96fd0f7e8e77b0dfadb99727b7ded8d66e7af707469d99e03b28ec0b667691d0b634fe74cee41bb31dbf1c9e0588502052727d8d8508052255d432eea7eddd777bdabb8c170fbcdfbb72d07d078deef73ef0dbb59e24eded7b7b18b65ee70e77a6d18dedeb7b72479addb0f7cef77b1e0be0b4eddfb3df0e831dd5bdeeebbb7e5774c2b0a44a010a1b1be4e4a040a11aa7938fdb8cdd827732e7f2c6d0b896e66d03714dc0799b962e0ef5e766b1b7bede4e99db5fb0dee717ef0bf69fe0fbd4dbb7037307e68c1ec3b4329bd0cdc0aa15e39525a7da5856cb54aa0d6c7ef892877dd2862fbd39701bc5bed7cefebfb3d7be53e4000000000c0000003000000000⟩
def t24_577 : Rule := ⟨577, 24, 0, 576, 0x20200020a0, 0x0, 25, 0x18000000000000001700000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000001500000000000014000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000001100000000000000001000000000000000000000000000000000000f0e000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000b0a000000000000000000000000000000000009000000000000000008000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000500000000000004000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000002000000000000000100, 0x79aa0df699eaab669f70aa6d0986bec7d9b7ffde67d3be9260c68cfbbb5ead7ab5eeef32930cda0dfbaa3cc33caaef70a7300efbfaa14a1be4a14aafefb05badfc63dffbebeff7c93f7ae0f7ddc5eafe9006bfab5377df06bdc1bc7f73ebcdfd3e437e90993c2fff1f93c6f4fff83c6609de5cfe7f67ffd9fdbf35b760e7ca1d9597f7dfd65674a3db0cfbade0e5f769df5b0b7aef30cf75ed0dafb96efa707b5df30dbc52e6a6bfbefe9a9b853e706edacfdbf9bffe6fe7f3a7b90663c1fff2f63c9f8fff43c99097ec27cbfb3d7cefe3d83bd60fbeecad5fd60097f57a3bbef075efc93eff7d7dffbc63fb5d00df7f5528527d852855fdf70ace50ef7553cc33c55dfb05b30c94cf777ad5eb57adddf316306497dcbe67bffed9be37d6190b6550ef966d557996fb0559e00000300000000000000c00000⟩
def t24_601 : Rule := ⟨601, 25, 0, 600, 0xa00a0880, 0x0, 25, 0x1800000017000000000000000000000000000000000000161500000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000012000000000000110000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000d000000000000000000000c0000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000008000000000000070000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000403000000000000000000000000000000000000020000000100, 0x2effaf971bd7d7e4d6faffb807be5d8b4ff3ffcff1e275bed0f7ddef7ce4caa31b3dfb77df0fcd9f78f6fb41ef9f2df673f03d7f92fbbf7ffdfeef86fd7c0f1fe2f33f9d7d76fccf8bf4f09be1fa67d77ffdd7d9af4be60e45fbaebfaaebaafebaef51ba8f76bfdfbfe14bfef7fe9df20bf4ff9e3fd7ebd7fcb6ff1fe0da5bede37e9d76bdcb7be5a70ef34fef787dff7d2dfbf1cfb0df38fdfb4beffbe1ef7f2cf70e5a7ded3bd6eb97ec7b7da5b07f8ff6d3febd7ebfc79ff2fd04fb97fef7fd287fdfbfd6ef10d8af75d7f55d755fd75dfa27567d2f59bebbffeebe65f87d90f2fd1f33f6ebeb9fccf47f8f03ebf61f77fbffefddf49febc0fce6fb4f9f782df6f1ef9b3f0fbeedfbcd8c553273ef7bbef0b7dae478ff3ffcff2d1ba7de01dff5f6b27ebebd8e9f5ff7400000000300000000c00000000⟩
def t24_89 : Rule := ⟨89, 11, 0, 88, 0x20a0882088, 0x0, 14, 0x0, 0x6f0ff0f90c0030ff0ff0ff0300c000000000000000ff0960ff0f00f0ff0690ff0f00f000000000000000ff0ff0ff0300c09f0ff0f60c0030000000000000005a0ff0a50b00ea0000000000000000000000000000a50ff05a0700d5000000000300c0⟩
def t24_113 : Rule := ⟨113, 14, 0, 112, 0x20208a0028, 0x0, 12, 0x0, 0xe0ff0b0ffff0000000000000f0ff0f0effb0f0ff0f0dff70000000000000d0ff070ffff0000000000000f0eb0f0ebeb5f0ff0f0deb70f0ff0f0ed7b0f0d70f0d7d7a0000000300c0⟩
def t24_137 : Rule := ⟨137, 17, 0, 136, 0xa0802028, 0x0, 22, 0x0, 0xb0f0f00f0f0e000700d0000000000000000000000000f0d0f00f070f000b00e0000000000000000000000000f0f0f00f0f0f000f00f00000000000000000000000000000000000000000000000f0f0f00f0f0f000f00f0000000000000000000000000f0e0f00f0b0f000700d000000000000000000000000070f0f00f0f0d000b00e000000000000000000000000000000000000000000000000000000000000000000000e0b0f00f0e0b000b00ea0000000000000000000000000000000000000000000000d070f00f0d07000700d500000000000000000300c0⟩
def t24_257 : Rule := ⟨257, 32, 0, 256, 0x20000800a8, 0x0, 13, 0x0, 0x7d0f0ff0ff0f0be0f0ff0ff0f00000000000000ff0f0f70df0fa0000000000000ff0f0ff0ff0f0ff070ff0ff0d00000000000000ff0b0ff0ff0e0ff0f0ff0ff0f00000000000000ff0f0fb0ef0f5000c000000030⟩
def t24_233 : Rule := ⟨233, 29, 0, 232, 0x20828, 0x0, 14, 0x0, 0xffff0f00ff00f0ffff0f00ff00f0ffff0f00ff00f0ffff0f00ff00f000000000000000ffff0d00ff00750000000000000000000000000000ffff0f00ff00f0ffff0f00ff00f00000000000000000000000000000ffff0e00ff00ba00000c00000030⟩

def stage24 : List Rule := [t24_32, t24_73, t24_97, t24_17, t24_193, t24_241, t24_313, t24_337, t24_41, t24_433, t24_409, t24_457, t24_577, t24_601, t24_89, t24_113, t24_137, t24_257, t24_233]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_32 : Rule.Good data 12 2 t24_32 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_73 : Rule.Good data 12 2 t24_73 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_97 : Rule.Good data 12 2 t24_97 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_17 : Rule.Good data 12 2 t24_17 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_193 : Rule.Good data 12 2 t24_193 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_241 : Rule.Good data 12 2 t24_241 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_313 : Rule.Good data 12 2 t24_313 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_337 : Rule.Good data 12 2 t24_337 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_41 : Rule.Good data 12 2 t24_41 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_433 : Rule.Good data 12 2 t24_433 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_409 : Rule.Good data 12 2 t24_409 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_457 : Rule.Good data 12 2 t24_457 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_577 : Rule.Good data 12 2 t24_577 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_601 : Rule.Good data 12 2 t24_601 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_89 : Rule.Good data 12 2 t24_89 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_113 : Rule.Good data 12 2 t24_113 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_137 : Rule.Good data 12 2 t24_137 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_257 : Rule.Good data 12 2 t24_257 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t24_233 : Rule.Good data 12 2 t24_233 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

theorem pass24 : ∀ r ∈ stage24, Rule.Good data 12 2 r := by
  unfold stage24
  simp only [List.forall_mem_cons]
  exact ⟨good_t24_32, good_t24_73, good_t24_97, good_t24_17, good_t24_193, good_t24_241, good_t24_313, good_t24_337, good_t24_41, good_t24_433, good_t24_409, good_t24_457, good_t24_577, good_t24_601, good_t24_89, good_t24_113, good_t24_137, good_t24_257, good_t24_233, by simp⟩

def gate24 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := full n
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs (stopMask t24_32)) (rightSide 2 us vs t24_32.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_32.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 32) 32) (Nat.mod b 32)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_73.mark) (rightSide 2 us vs t24_73.mark)) (Nat.mul n (shortCode t24_73 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_97.mark) (rightSide 2 us vs t24_97.mark)) (Nat.mul n (shortCode t24_97 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_17.mark) (rightSide 2 us vs t24_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 17) 2) 17) 10) 10) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 17) 2) 17) 10)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_193.mark) (rightSide 2 us vs t24_193.mark)) (Nat.mul n (shortCode t24_193 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_241.mark) (rightSide 2 us vs t24_241.mark)) (Nat.mul n (shortCode t24_241 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_313.mark) (rightSide 2 us vs t24_313.mark)) (Nat.mul n (shortCode t24_313 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_337.mark) (rightSide 2 us vs t24_337.mark)) (Nat.mul n (shortCode t24_337 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_41.mark) (rightSide 2 us vs t24_41.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_41.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 41) 5) 41) 15) 15) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 41) 5) 41) 15)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_433.mark) (rightSide 2 us vs t24_433.mark)) (Nat.mul n (shortCode t24_433 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_409.mark) (rightSide 2 us vs t24_409.mark)) (Nat.mul n (shortCode t24_409 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_457.mark) (rightSide 2 us vs t24_457.mark)) (Nat.mul n (shortCode t24_457 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_577.mark) (rightSide 2 us vs t24_577.mark)) (Nat.mul n (shortCode t24_577 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_601.mark) (rightSide 2 us vs t24_601.mark)) (Nat.mul n (shortCode t24_601 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_89.mark) (rightSide 2 us vs t24_89.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_89.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 89) 11) 89) 14) 14) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 89) 11) 89) 14)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_113.mark) (rightSide 2 us vs t24_113.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_113.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 113) 14) 113) 12) 12) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 113) 14) 113) 12)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_137.mark) (rightSide 2 us vs t24_137.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_137.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 137) 17) 137) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 137) 17) 137) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_257.mark) (rightSide 2 us vs t24_257.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_257.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 257) 32) 257) 13) 13) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 257) 32) 257) 13)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t24_233.mark) (rightSide 2 us vs t24_233.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t24_233.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 233) 29) 233) 14) 14) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 233) 29) 233) 14)))) 16)))
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric24 : Keeps data 12 2 gate24 := by
  have e : gate24 = fun us vs a b => sweep 2 us vs a b (full (width 2 us vs)) stage24 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inl rfl) pass24 he hu hv hx hy hc

def t48_64 : Rule := ⟨64, 1, 2, 33, 0x2020082828, 0x0, 64, 0x0, 0x200000000000000000000000000000001000000000000000000000000000000c0400000000000000000000000000000301000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000c0004000000000000000000000000000300010000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000c0000040000000000000000000000000300000100000000000000000000000000000000200000000000000000000000000000001000000000000000000000000c0000000400000000000000000000000300000001000000000000000000000000000000002000000000000000000000000000000010000000000000000000000c0000000004000000000000000000000300000000010000000000000000000000000000000020000000000000000000000000000000100000000000000000000c0000000000040000000000000000000300000000000100000000000000000000000000000000200000000000000000000000000000001000000000000000000c0000000000000400000000000000000300000000000001000000000000000000000000000000002000000000000000000000000000000010000000000000000c0000000000000004000000000000000300000000000000010000000000000000000000000000000020000000000000000000000000000000100000000000000c0000000000000000040000000000000300000000000000000100000000000000000000000000000000200000000000000000000000000000001000000000000c0000000000000000000400000000000300000000000000000001000000000000000000000000000000002000000000000000000000000000000010000000000c0000000000000000000004000000000300000000000000000000010000000000000000000000000000000020000000000000000000000000000000100000000c0000000000000000000000040000000300000000000000000000000100000000000000000000000000000000200000000000000000000000000000001000000c0000000000000000000000000400000300000000000000000000000001000000000000000000000000000000002000000000000000000000000000000010000c0000000000000000000000000004000300000000000000000000000000010000000000000000000000000000000020000000000000000000000000000000100c0000000000000000000000000000040300000000000000000000000000000100505050505050505050505050505050705050505050505050505050505050505d0000000000000000000000000000000700000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000c0100000000000000000000000000000304000000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000c0001000000000000000000000000000300040000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000c0000010000000000000000000000000300000400000000000000000000000000000000100000000000000000000000000000002000000000000000000000000c0000000100000000000000000000000300000004000000000000000000000000000000001000000000000000000000000000000020000000000000000000000c0000000001000000000000000000000300000000040000000000000000000000000000000010000000000000000000000000000000200000000000000000000c0000000000010000000000000000000300000000000400000000000000000000000000000000100000000000000000000000000000002000000000000000000c0000000000000100000000000000000300000000000004000000000000000000000000000000001000000000000000000000000000000020000000000000000c0000000000000001000000000000000300000000000000040000000000000000000000000000000010000000000000000000000000000000200000000000000c0000000000000000010000000000000300000000000000000400000000000000000000000000000000100000000000000000000000000000002000000000000c0000000000000000000100000000000300000000000000000004000000000000000000000000000000001000000000000000000000000000000020000000000c0000000000000000000001000000000300000000000000000000040000000000000000000000000000000010000000000000000000000000000000200000000c0000000000000000000000010000000300000000000000000000000400000000000000000000000000000000100000000000000000000000000000002000000c0000000000000000000000000100000300000000000000000000000004000000000000000000000000000000001000000000000000000000000000000020000c0000000000000000000000000001000300000000000000000000000000040000000000000000000000000000000010000000000000000000000000000000200c0000000000000000000000000000010300000000000000000000000000000400a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ac000000000000000000000000000000030000000000000000000000000000000⟩
def t48_17 : Rule := ⟨17, 1, 0, 16, 0x20a08008a8, 0x0, 17, 0x0, 0x42810000000000004200810000000000420000810000000042000000810000004200000000810000420000000000810042000000000000810200000000000000851000000000000004a810000000000004200810000000000420000810000000042000000810000004200000000810000420000000000810042000000000000814200000000000000c300000000⟩
def t48_97 : Rule := ⟨97, 2, 0, 96, 0x20208a20a0, 0x0, 49, 0x302f2e2d002c002b2a00292800000027002600000025002423002200000021201f001e1d0000000000001c1b00001a191817000016150000000000001413001211100000000f000e0d000c0000000b000a00000009080007060005000403020100, 0x201000000021000000000000480000000408000000000020000000101000020000000000800004040000000800000000000084000000400000082000000100000012000000000040008000000000000002400001800000000000000200010000006000000002000004000000001000008000000009000000008000004040002000000000000000080001010000020000400000000008000000400020080001000000200000000001000000000000000801100000280000044020000000000000001080000000020004000000000000000010008000000002040002002000000000100000100004000004000000000800800000000000000000000010818002420400000000000000000000100028040000000000000000000000000000001028000400000000000000003084000000000000120c0000000000000000100400000000000000280000002800000000000000100400000000080000500000000000000000000005000020000000a000004002100000800000000000000002000004800100000040200001000080000000000000000000000200004000080101000000100002000000000800200000000080000400000040040000200010000000080000000020000000040008000010000002000000004000080100000040200001000000008000000004000000800800000100000000400000200200000010000000200000110000000000002800000000000044000008000000000040008000000800000410000020000002000100000000080000400000000000004200810000000000000100002000004000080000000000000810042000000000000020000100000000080004000000400000820000010000001000200000000001000002200000000000014000000000000880000040000000800000040040000020000000080000010010000002000000001000000008000040200000080100002000000004000000800001000200000000400000000100000000800040000200200000020000100000000040010000000004000080000008080100002000040000000000000000000000100008000040200000080012000004000000000000000010000084002000000000000040000a0000000000000000000000a00001000000050200800000000000000140000001400000000000000200800000000000000003048000000000000210c00000000000000002000140800000000000000000000000000000020140008000000000000000000002042400181080000000000000000000001001000000000200000200008000008000000000400400020400000000100080000000000000000200040000000010800000000000000040220000014000008801000000000000000800000000004000000800010040002000000100000000002000040000080800010000000000000000400020200000100000000900000000100000800000000200000400000000600000080004000000000000001800002400000000000000100020000000000480000008000000410000002000000210000000000001000000020200001000000000040000808000000040000000000102000000012000000000000840000000804000000000000000000000c0000000000000000003000000000000000⟩
def t48_193 : Rule := ⟨193, 4, 0, 192, 0x20200a2820, 0x0, 49, 0x30002f2e00002d002c00002b0000002a0000000029000000000028270000000000000026000000000000250000240023222100000000200000001f00001e1d1c000000000000000000000000000000001b00001a19000000000000000000000000000000000000000000001817000016000000000000000000000000000000001514130000120000001100000000100f0e000d00000c0000000000000b000000000000000a09000000000008000000000700000006000005000400000302000100, 0x400002040010000400802800280200100004001080000100260900000001000080000400001000020000400000006098000000200220041100000240000180000044100880080000000906008000100004008000000000020010000400020090600000000188000040200040081420010008010000224000000000400000102000000000302c380c00000000080400000100040081008804010008000000000000002000401022004200100000808001080000108010100404020400002040020200000204081801000000000020000000080000000000402420108000400001002000080c00000c300000302000080040000100000010420040088000040020000800100002200100810400001100000800000002210100200800404880000000200000440002000100080040002008001400200800010020004000800000102000008020400010c0000003040001080200000804000001000000000020604180080020024109080000000000400000024000080400600010080000200400090010200001800002800008100040000841000000000041200001000420000280000000000a0140202000050000500008080140a0000000000000800080020011110000020080000044440080020002000080002000400100800000814001420000020040010008000200040050100008a00000800000000200000a20000405001000422000000040000803010000000040c020000100000008810800084010004008000420000000081000200100040120002000001a000a0010000000000000000000000400a000a400005000025000500200000000000000000000008005000580000a4000480200080040008100000000420001002000802100010811000000080000403020000000080c01000020000000442000800a020000450000040000000010000051000080a00200040001000800200400000428002810000010080020004000100004000400100222200000100400000888800400100010000000000000502801010000a0000a000040402805000000000014000042000800004820000000000821000020008100001400001800004080090002004000010080006002010000240000002000000000010908240040010018206040000000000800000201000004010800020c000000308000204010000040800000100020004008000100400280010040002001000800040002200000400000001120200100400808440000000100000880000208100800440000800100004002000011002004208000000800002001000040c00000c300000301000040080000200010804240200000000001000000004000000000080181020400000404002040000204020200808010800001080010100000800420044080200040000000000000010008020110081002000800000201000000000301c340c00000000040800000200000000024400008010008004281002000402000011800000000609004000200008004000000000010020000800010060900000001001100822000001800002400000882004400400000019060000000200004000080000200001000080000000906400800001080020000800401400140100200008002040000200000000000000000000000003c000000000000000000000000⟩
def t48_241 : Rule := ⟨241, 5, 0, 240, 0x20808a2880, 0x0, 49, 0x302f002e0000002d00002c0000002b2a00002900002800000000000000270026000000000025000000000024000000000000000000000000000000230000222120000000000000000000001f00000000000000000000001e1d0000000000000000000000000000000000000000001c001b001a00000000191800000000170016001500000000000000000000000000000000000000000014130000000000000000000000120000000000000000000011100f00000e0000000000000000000000000000000d00000000000c00000000000b000a000000000000000900000800000706000000050000040000000300020100, 0x220000c0000034042418101c00000300008800000000000030000280041300004200810000c4100280000c00000000410008000124000082000000008200001840002000410000082000008000008404001400140010120000020000082000000000020400c0180004030280c01000240300108000000000a00001001201801000800014000200040240840040000a002000080000620060040100014000401009008900002000080201020002100090000019000000640000060004800080408000000002020000003034481004211c0c000000808000000000001480820000000850010800204005200000008202140000020002600092104000000004100000000104860009800080001800020002010000201844001124080000408000800024005020580000880240000000000000000001802200002508050004001090000200001040a2008a0104000080000604001000040080600040402800000048210000002801010009020010008011800000000108102020140808042040000000024402000a040000a100000101000024180000404000004a000010a00000000400c020808804010014004010220208030010000000a0140000a000000004000000000000100000000a0000140aa402041884008040200000000000000008010200122410801000000009480100000800904821060020000040216000000004408a00010040302000000000000000080c01004000a2011022040000810402402000400000010008018010420000108804000288000400018480010000004002124000100022800010800014400080002484002000000800121800020001140002011080000420801801000800000020004024020810000204408804500020080301000000000000000040c02008000510220000000068402000004006084120900100000801290000000080108244800408010000000000000000402010021182040205028000050000000080000000000002000000005000028055000000800c0104044080200280080201101040300200000000508000052000002020000182400008080000085000020500040224000000002042010102804040810800000000188010008004090008080140000008412000000140202000601002000080020600001000020805100450208000040000908002000a010a40000440180000000000000000002401100001a040a00240001000102000010248800221804000080400040001800010001900061208000000008200000000208490006400040000028404100000004a002040010800a10000000410128000000000001010000003038842008122c0c00000040400000000102010001200060000026000000980000090008400040804010000400009100900802000280008020060046000010000400500002002102402000400028000100080180480080000500000000010800c0240008030140c0200018030020400000000004100000400000480800280028002021000001000004100000820004000218000041000000004100002480001000820000000030000140082300008100420000c8200140000c000000000000110000c0000038081824202c000003000044000000000000000000000000030000000000c0000000000000000000⟩
def t48_337 : Rule := ⟨337, 7, 0, 336, 0xa08a0820, 0x0, 49, 0x30000000000000000000000000000000000000000000000000000000002f000000000000002e002d000000000000000000000000002c000000002b00000000002a00000000000029000000000000000000000000280000000000000000000027000000000000000026000000000025000000000024000000000000000000002322000000210000000020001f00000000001e001d000000001c00001b0000000000001a00190000000000001800170000000000001600001500000000140013000000000012001100000000100000000f0e000000000000000000000d00000000000c00000000000b00000000000000000a000000000000000000000900000000000000000000000008000000000000070000000000060000000005000000000000000000000000000400030000000000000002000000000000000000000000000000000000000000000000000000000100, 0x5008001010018808a052850a2022400404002005000000912820000000050200710800204d0080500000000828460008200104028060640001408002014000190902801040082000200018020010001850012a41a84005240004008024000800c10000400043400842000888222000812001c10001000043002880080000702001130050000500c440080d00002002280000014102200042200048010820402100088100088041400001040002010180110288080000002022804402404080001040000200280a4084550000008142000000551201a0280080000002000003012490090800004100002060061840c00000800080104008484004800002004821008000021001212001040200008ae0102001000000d0101404070000004008040ba20000806040401408020209004200008100608080201401010902000000228494029400000081144200000016801612880000000c600028c010044020000000000000080110040328000930080481000c00020006031240000184c09000800030004210201201480209000026040081000042001098000060802140840100c28010000900049000821482000610006000040283004000000a410100000a00001a0000a40000a000004041a00000a1e800010002d0008000050200805000020007800040002b403848000100004002108c081004203204800100004000212c000021c80000821048130100000040c4210482000023480000c1131000104008000202800820028080002001040004c443020041010841808000800001284000020002024120404100801008202048240400040000214800001000101821080820040c2232000208004000101400410014040001002080008c883000012c40000412084230200000080c81208410000138400003484000200008001204c042008103108400200008000121c02d400020001e00040000a010040a00001000b4000800017800000058202000005000025000058000050000080825000005200c140200006000860004128410009200090000801430080210284010600001908004200008100206400009040128048040842000c00010009032180000248c06000400030008120100c900014c02008801000000000000004022008031400063000000011486801680000004228810000002940292144000000409080802804010106008100004200904040102802020601000045d0201002000000e02028080b000000800408075100004020800484800840000100841200400001200212100208010001000003021860060400008200001090092480c00000400000010014058048aa0000004281000000aa2102501400400002080001020240220144040000001011408801808040002080000282011000811000840204108012000442000440828000001440040000b010022300a0000a00c880040e000010011400c20000800083800481000444111000421002c20002000083001000240100200024a002158254800a180008004018000400041002080140909800028040010280002606014020800410006214100000000a0100b20400108e0040a0000000041489000000a00400202002440450a14a05101180080800100a0000000000000000000000030000000000c0000000000000000000⟩
def t48_433 : Rule := ⟨433, 9, 0, 432, 0xa08800a0, 0x0, 49, 0x300000000000002f0000000000000000000000002e00000000000000000000000000000000000000000000002d00000000000000002c0000000000000000002b00000000000000002a000000290028000000000000000000000027000000000000000000000000000000000000000000000026000000000000000000000000000000000025000000002400230000000000000022000021000000000000000000000000002000001f0000001e0000000000001d0000001c00000000000000000000001b00001a19000000000000000000000000000000000000000000000000000000000000000000001817000016000000000000000000000015000000140000000000001300000012000011000000000000000000000000001000000f000000000000000e000d000000000c00000000000000000000000000000000000b00000000000000000000000000000000000000000000000a00000000000000000000000900080000000700000000000000000600000000000000000005000000000000000004000000000000000000000000000000000000000000000003000000000000000000000000020000000000000100, 0x221000408301cc000304800210c0003340c201000488000009462620804001129000000000000684400102089891600029012c480043040000840092860012000010c1002138406802480c1410800c0003208010c3040208c00030020414302180862500080812250006010000000040900058842020005892002580200015002c001c00820082003400380054000802580006440044808200048a009448211600a210008202110011900021810400128100a0c084403c0112030a004284001042480040000010960808420012626149898400812020960400000100101180860000c8c02404902806101803230000920244040010408c120004c030302081200842080c0c031000843201040a4a0202110400111800000300c0000024440010448080a1a000052008005025858000000000000002525805002008500058040c2001508c0300c102200008804300c0320540083010205800050041a81a00002800400100280000a42a41005000250580000432508c000000840282801200000032058c10000250020a001000a1100000631403c014c90000044a000400a080009026835020005000200204001080080005000805c29806000010050084200820609805800250260908200812005004000a041800120000011a01029041068040a440000084002410a00000009464100204820292941686808210800419160000000400801442980020040c9200c300863010080026811402001010900240602a004204109090060604108100a8090180060400025001a82000001a00445028051100a40000082a40058000001a00254100000250088a0140a22005800000415800a40002060018090150081082060600909082042005406024009080800402881640010080c6100c30049302004001942280100200000006898200108410161682949404120400826290000000508240021000002250201608209408058800000480018205000200a004810041090640a4001a019060410042100a0080000601943a01000a00010010800204004000a00040ac1640900010500200052200000932803c028c60000088500080050400a40000831a04c0000004801414021000000310a4c200001a0a4000a008254250000140080020014000058158200a0001a04080c1002a04c0300c201100004408300c0310a8004302010000a100400a01a4a4000000000000001a1a40a001004a000a5850101220800222400000300c0000018880020884040525020804c210008c030301042100481040c0c0320004831020800202240490000c4c018086014092024031300006101880800800000206904048100219192864648004210106908000002001242080021420050c048803c022103050081480020818400098800884041000845006884122900512000410122002260001a4010002a001c002c004100410038003400a8000401a400491a000404211a00090200000000806000a448101000a46101840c2820400c0003104020c3080104c0003001082830124016021c840083080000480061490021000020c200123480940006891910408002216000000000000948800201046462900000112000804302cc000308400120c0003380c102000844000000000000000c000000000000000000000030000000000000⟩
def t48_577 : Rule := ⟨577, 12, 0, 576, 0x20200020a0, 0x0, 49, 0x30002f000000002e2d0000000000000000002c000000002b00002a00000000000000000000000000000000000000000000000000000000002900000000280027260000000000252400000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000002000000000000000000000000000001f00000000001e00001d00000000000000000000000000000000001c1b001a00000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000017001615000000000000000000000000000000000014000013000000000012000000000000000000000000000011000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000d0c00000000000b0a00090000000008000000000000000000000000000000000000000000000000000000000007000006000000000500000000000000000004030000000002000100, 0x2043a8001010342a4053808202c501a81c0404002ac10800488910010412004009c91203c08463600100841040046221008689012030210cc09c9041004106360330480c084062920029802602821c4448000c1211448430002111348280980268051940008c04028100ce02c0960380b3004280103200016450c0060699a0256900000000300c0000000069580a669090030801009e829cc15016000080410200009405433682b60040200144898083304464200188828222400819110cc20262114000008ac4874a430001100868002920044000c1a1d213a200001254009520a90418260000814200009824106a08560015840010124a5cc002024800080d827020002180800335a1840400144a03a02900400802052813c4285080200100680ac0a11400012461250420e94400a20000008a00116b08105849184000500289320200e60300033004100cc000c09b00808c628005022a210060140900c150a21200848a0543006014090048a88040a80012082825a140101220088404014a58282084002a010c0000064148020126120cc4411330849840802141900000302990a0001604003010c0071964d003040c001094000a066800aa0e000000000014a1a400eb001a4a140000000000b0aa05399a00010003c5c000c000300c0003000353c0004000a66c05101400880844541a02084800212080a415112022001404508424a08860080014a7002051450800da14002009220a181200011050888b100442105830aa0c2504811004e22205044000850190240185020029e001c003400b68008052401806405204a026018024a010016d002c0038007940040a180240980a1000220a0444720088120a430550c1a08422008d1110a08800048185044900400285b0010a28a0400e528001006110524210a202800440488a82501048400121040582a221011002808a0366500020003cac000c000300c00030003a3c0008000599c00550d000000000028525800d700258528000000000070550a166050002908003020c00b2698e003080c002068000509940c0000098284010219210cc8822330486480401282600000308054002104141a52802021100448080285a41410480015020115120090280600c2a051210048450a830090280600845440a00146310100d90300033008200cc000c06700404c91400a000218921a0810d6880051000000450022970420a4862480002885035016008004010a1423c814a0401002009405c0522800202185acc001018400040e41b01000124040033a5248080021a8006a10560824190000428100006418209504a9002a48000045c84b85830002200494001610088000c252e1235100000288464043308898100244414111800426220cc1019122800402006d416cc2a02900004082010000680a83394179008010c0090966501a9600000000300c0000000096a405996060030a2680004c08014200cd01c0690340730081402031000298a016401901412c8884000c2122884830001222384140640194004946021030120cc06c6082008209390330840c0480916100844620020821008006c62103c0489390020048208008911200108354002020381580a3404101ca02542c08080015c2040000000000000000000030000000000c0000000000000000000⟩
def t48_673 : Rule := ⟨673, 14, 0, 672, 0x800a0820, 0x0, 49, 0x302f002e0000002d000000000000002c000000002b000000000000002a00002900000000000000000028000000000000000000000000000000270000000000260000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000002400000000000000000000002300000000000000000000000000000000000000000000000000000000000000002200210000000020000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000001d1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000001a00000000000000000019180000000000000000001700000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015140000000000000000000000000000000000000000000013000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000110000000010000f00000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000d000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000b00000000000a00000000000000000000000000000009000000000000000000080000070000000000000006000000000500000000000000040000000300020100, 0x601520099482b0832054048002101508c20e82166008540900062002a10e08483201171f00f4d4408c2120b04a8008900016062004f02ce108640002382c800019204b380f1008909403460432ac11c20884d08001c3400207122083443a8c1091c0404264404081812426268420081298981842420101198101000052000000808a085555520085555520a20200000085000a0404206429059e18868912c00384629224b650681908101009c2c00298041261004424890062181100498410268003836091fa2048853c5010400200600900800104053c522108af4602001009030d1f002239121c1434846c8800f470c0600400808e4180025b6200808101050280504042020089e5800241b2040aa1831a140105c00820845512082003504014a4c24aa010d8e480943f0101000024280550281800004040fc16021b270021018e60000110c50880a07d0a02205304400009b240480088084c111083000616c2c801402383949000c20444312022055882080040a0a61861812500584249249a0a010020822550446248802480031861c212014084834924c00218022189110002b63620510006610a0822558820a049900045089c9e800031004382090848a1ac047001400d103a4a21206082c1004c021086394411428484028800c300228012128144116c92048007008312040040a11878014aa1402d244a01001084c200d002140234801388c84440011882244001112322c4021c8014808f5144a96a02000304002803c0280010c00080a96a1145f20008a000001433710131ac8569523a4c404dcc1400000a20000045000002833b202325c4a96a1358c808ecc2800000510004fa288569501000308001403c0140020c000405695228af101280138402344c48880022441188002221311c8012c4028400b0043210800805224b4028552801e188502002048c100e0012049368822814848014400c300114021214288229c61084032008341060484525c08b002800e20358512109041c2008c0001793910a2000992050411aa4410508660008a046c6d4000889184401840032492c121028048438618c00124011246220aa44104008050592492421a00a48186186505020010411aa044048c222043000929c1c402801343686000c108883210110012024d90000220ca044050be050110a30880000671808400e4d840683f0202000018140aa0142400008080fc2901271b080552432528020ac0041048aa21041003a0802858c18550204d824001a791004042020a0140a08081010046da4001827101002006030e2f001136212c2838489c4400f8b0c09008004062f510844a3ca0208001009006004002080a3ca112045f8906c1c00164082192008818460091242200864820194003439008081098160a6d24494621c0034891611879a094260420200000a1000000404504aaaaa1004aaaaa1051010000004a0005808198808042421819194810042164642481810202264202038908315c22c10448e04002c380010b21104388354c2062c029091008f01cd204980001341c4000261087340f2004606800091001520d048431022b2f00f8e8804c1210708540046000902a10066841704310a8084001202a04c10d41299004a806000000c0000000000000000000000000000000000003000000⟩
def t48_769 : Rule := ⟨769, 16, 0, 768, 0x2020802880, 0x0, 49, 0x30002f00000000002e0000000000000000002d000000000000002c0000000000000000000000002b000000000000000000000000000000002a0000000029000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000270000000000000000000000000000002600000000000000000000000000000000000000000000000000000025000000000000240023000000000000000000000000220000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000200000000000001f00000000001e00000000000000000000000000000000000000001d0000000000000000000000000000000000000000000000000000000000000000001c00001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000015000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000130000000000120000000000001100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000f0000000000000000000000000e000d0000000000000c0000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000080000000007000000000000000000000000000000000600000000000000000000000005000000000000000400000000000000000003000000000002000100, 0x1828113d09020562b009100c3004600e895080607c44282408121000054a41a28dcc8040aa010233728a41a1500004842044801bc193200e506d083048210c207905b008c643e4021108100b002410d1206c68cc0855203329390847041800e00420101d623b4026c6230036000410009c00c8939801ec897404010d04622c880c004303a452be851ac0c1003022388910704050a0546219262249a10401182440104a6188986489150a050b014d440b108085013818022880242c40520204e0117140e003922a1d6981110144c02082820803114044426974a886c0092510891960418010886ce2008b39220402410964620458600c404840800a075923a30b2288e0cac865d0a002012101300420b606812c00040810034d8271c0042010003842909e08100101aa40110004aa04aa1a0aa0a4aa10aa10004401aa404053ce460481870200e6048564001952109b0080d2421091b3c0643040230032c012132185b28e5248c484038c00c8010c190480652901190ce460840a0d8270a012091b30644068590210db6a05c1204806100044859006521100049021084350a9e700ab600152851205808140246918014202508452854009ea000a085508a8c0c242211321314c48c4488183032a205520a00988a6c210650c8102251a100004a4588042305904839a2260105a02084a05138c804c69882269310232c450a12080a5040020003100ed2c630341196296896441c0c9387b004c00080000280414844b02db9250840140120586e780e112141028000ac832d844048c0480610891144620490210321011278c23a05c431e488084c08409204622889108601203120221b4c135000140828488701e761a0480280210a49db40d221282014000010003200de1c930382269169469882c0c634b7008c00040020a50104850a234c408c96441196320131c8a05210405a08064459c1209a0c42011a2520000858a4408130a608436511900504aa0454c0c181122312328c84c8844243031510aa105000579002a14a210a404280189624028101a048a14a8006d500e7950ac21084092000884a6009a122000860120483a056db08409a1602260cd89048050e41b05021062730988094a60120983080130031c02123124a714da184c848034c00c4020c2603cd8908424b0100d9084a980026a120670040e181206273c0020255802200085508552505505855205520008802558080a8107909421c00080420038e41b2c0081020003481606d04200c80848040050ba61353071144d0c5c49ae0500102120230061a20462690824020449cd10047361108018206989108a4900361152e9642220288c010414104032280888196b85449c007028e880720404a023424011440181c80a10108d022b280d0a050a89126191186520802241880208592446498462a050a020e08911c440c00830358a17d4a25c0c2003011344620b080202e91378019c9130039000820006c00c4636402dc46b808042007001820e2109c94cc04aa10331636048b082400d00810884027c263100da09e043084120c10b60a7004c983d80122042120000a8582514ecc408055020133b1458252a0000848102414223e06010a917006200c3008900d46a04090bc881418000000000000030000000000000000000000c0000000000000⟩
def t48_1009 : Rule := ⟨1009, 21, 0, 1008, 0x808a2800, 0x0, 49, 0x3000000000000000000000002f00000000002e00000000000000000000000000000000000000000000002d0000000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00000000000000002a29000000000000000028000000272600000000000000250000000000000000000024230000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000001f0000000000000000000000001e1d0000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000000000000000000000000001a000000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000001700000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000014130000000000000000000000001200000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0d000000000000000000000c000000000000000b0a000000090000000000000000080700000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000400000000000000000000000000000000000000000000000300000000000200000000000000000000000100, 0x9f01a41c82213576e2906969068b9d5c4882341a40f600002500805a0500a08520585055052508520a0050a5020058059c0df3c18f4f86100890309eb60c06200492f1f243cf70360f0d08cae042600c8109485f14f52160423009810ba32070f000f19c4f17086e8c30c68f0960f2930c32b920d4f1364f00081a55051201c2a325a5420aaaa0815a58ca8340845055a42030534c08ae6100c4c9818fd287f24263130049ba2031c50c04c87f810372e2637594a010aa040a165dc98b8dc042fd23108310823a2c551212a2c521000048538a84845538ac8204c2050f4e07e590321149228c6eaab9328861448c065bd0b1f0501c420862c09389c7d62d9d0280767897d362c60389208134020f61587caa0c8c9841185e41b52441263230aa3d2549f0802010620282154c4ea4154e2d78b1541ab13154828089040808360730628915932a645ce6009b3519a8c65462890cd09c20a0851a5a88554a429a256040010958a681a15522a5a4520a0c101524e24e9722041402a2558a80141088d6b18b18540430ec08ac5c39d13394625902028080658916cc476c353a203b06210039922644638296d009d760079682c91198866c00489070995c1452288424c60a4afebfa1a093181228851435660d02c046483c1d8ccc09d323002800c8c7603332743c2191038091a1121025914562004a6a2418a9a1008951465804844a4600c0cf0f886dc770320303021480c0c08c0dd37922f0f30300609f03d00707264209f0229966880f608198d0d007c0f60909c7893230324d00c2d72489966218d78300718c0c8c62d3606cb463130318e00c1eb1846699124eb4300b24c0c4c91e390906f03e00b0b198106f0116699440f904264e0e00bc0f90600c0cf0f449ecbb0310303012840c0c04c0ee3b611f0f30300625221201a628a91008595182456520046a289a40848858901c089843c2e4ccc06e313001400c4cb903331b83c12620340b066ac28a1144818c90585fd7f5250632421144a283a990e09120036611988934169e006eb900b6941c62264499c008460dc045cac36e2336891a6010140409a4629cc8b9c3a3510370c202a18d18d6b1108280151aa4540282044e9724724a80830504a25a544aa8581651a90800206a4594252aa115a58a10504390b3091462a631598acd900673a2654c9a891460ce06c1010209101412a8c8d582a8d1eb472a8257232a84140460804010f92a4bc550c4c648224ad827a1882193130553e1a86f0402c810491c06346cbe91e6e0140b9b46be391c903461042380a0f8d0bda60312286114c9d5576314492884c09a7e072f0a0432041351caa212151ca12000084a3454848aa345c4108c108c4bf4203b1d193ba68502055080529aec6474ec081fe132030a38c045d9200c8c6424fe14bf18193230086751032ca0c0425aa0a2102c1531a5a8105555042a5a4c5438048a0aa581000f26c8f2b049d4c30c94f0690f1630c317610e8f2398f000f0e04c5d081900c420684af28fa129081300642075310b0f06c0ef3c24f8f49200460306d790c09100861f2f183cfb039001a0040a50a00504a10a4a0aa0a1a04a10500a05a0100a40a006f02582c41123ab9d160969609476eac8441382580f90000c00000000000000000000000000000000000000000000300⟩
def t48_113 : Rule := ⟨113, 7, 0, 112, 0x20208a0028, 0x0, 17, 0x10000000000000000000000000000f00000e000000000000000000000000000000000d000000000c000b000a000000090000000000000000000000000000000008000000070006000500000000040000000000000000000000000000000003000002000000000000000000000000000100, 0xde5482a41a8215b70700780855202d00d5c0267291468d980304e60448be21109b1011e49a1824a61b44020243d782d7c1808031918e03c0b2464c04c8b11a41a44e23108c4722582588d132032624d03c071898c010183eb41ebc2404022d865241859278808d908847d12206720c019b162894e64030b00b404aa101e00eaeda8415825412a7b00c000000000000300⟩
def t48_1153 : Rule := ⟨1153, 24, 0, 1152, 0x20800a00a0, 0x0, 49, 0x30000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000002d00002c000000000000002b00000000000000000000002a00000000290000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000270000000000000000000000000000002600000000000000000000000000250000000000000000000000000000000000240000000000000000230022000000000000000000000000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000001d000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1a0000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000171600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000000000000000014000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000f000e00000000000000000d00000000000000000000000000000000000c000000000000000000000000000b0000000000000000000000000000000a0000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000080000000007000000000000000000000006000000000000000500000400000000000000000000030000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100, 0x868c442c6b34486c112669d82769984439211ce938113292061331a526f828142691a1a5285a4a469814282f985a4cc490856d01f0b4920b048f533999666cc5f210e0861e0f4079520a5b654c0b0091628045f3a700dacf5102894600e03159e5a021031c4352a4a032654432396c8c11598c0a1a85c134c04802c12a05fb9f0009f2015062418905408f6000f6ef50a8438043fa23f0040a27318f601500005409f24cd8a0100fc8afc10a4005f01a0a04ae11a4a4a0000a1a1a44ba10a0a40f5001a566dd3d0c0a0020b53a60c7bebed309ac5e0800a0307c77990df204920c6bf32459654ea9826ab1596518cfe93086108f705890cf0c0d0ac094a8724b5aa5e18d2a1603a07030f306250244920c00fce3652932d21755d4878c6859cb3f00308611802801c04245a584a548539aebeba6c5215a125a5181034028081d6007c04062648cbd5ceeaabb357e3219890103d00974206204595ed293c209214fc0d82703f1486083c687b56510890a4284f113324389815592a3aaca86554262c18cc44f1281a01680648159c92a419c45a806902a513641a8636542190294019f230fcc6858d13a08b3e5145bce20ac47252933f0c8f6404133216263743b23286481c963421928c8ec1dc98948cc4106c5f230c024b53f93d20140be014087c6fc5e18030c8f539061555012ae249aa4c581820eb08242531aa618ba8405554909c9c463c7cd1ce0c8e124006900184b230b3473d3c9136360b3975400d937eeb503a0006699000ac05ebbdc670015d6ce084909200e8c3dc8c619de666999b76493237c32b00860612048606100d4c3ec4c926ed9996667b986313bc317004909210736ba800e63bdd7a03500099660005c0ad77ec9b002ae9cd06c6c893cbce2cd0c4d2180096002487130738b3e3c623939092aaa0215d186558ca42410d704181a325592475480aaa8609caf130c0187a3f63e102807d02804bc9fcad24030c4fa3608233129193b83713149842c693812614c4dc2ec64684cc82026f130fcc94a4e2350473da28a7cd105c8b1a1633f0c4f98029409842a6c615826c8a54096015a2398254939a81260168058148f22331834642aa615355c549aa8191c24cc88f2142509108a6ade163c106128fc0e41b03f2849043c94b7a9a2046042e900bc08091984c7eacdd55773abd3126460203e006b8101402c0818a5a485a84a365d7d759ca12a521a5a2420380140188610c00fcd39a1631e12baae84b4c94a6c73f0030492240a460cf0c0e05c06854b187a55ad24e15290350b030f3091a0ef108610c97f318a69a8d56419572a69a24cfd63049204fb099ee3e0c0500107a3590cb7d7de3065cad04005030bcbb6605800af02505085d225858500005252588752050580fa0025a83f513f008051b324f902a0000a806f18ce450200fc45fc201c2150af76f0006f102a09182460a804f9000f9dfa054834012032c83a15850319a8831369c4c22a64c05254ac238c08405a79a8c07006291408af35b00e5cfa201468900d032a6da504a9e02f0786107084fa33666999ccaf120d0492d0f80b6a10923325a19f414281962525a14a585896428141f64a58cc860494c881c9738849c221996e41b96648836122cd63422316100000000300000000000000000000000000000000c00000000⟩
def t48_1201 : Rule := ⟨1201, 25, 0, 1200, 0x20a0822800, 0x0, 49, 0x3000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000000000000000000002d000000000000000000000000002c00000000002b000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000270000000000000000000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000250000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000002300220000000000000000000000000000000000000000000000000000000021000000000000200000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000001d00000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000001b1a000000000000000000000000000019000000000000000000000000000000000000000000000000000000001800000000000000000000000000001716000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000001100000000000010000000000000000000000000000000000000000000000000000000000f000e0000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000a00000000090000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000060000000000050000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000100, 0x8c644dd9e892dc0dea8520690852ab7037862b677119320010e62b94b4e1c914a4a3011c3440ca1a14634b1e16e89b04057207838522d47068898c9c28363262290d178852c2d08d50660d423b8b55a8c0d981240000184267032a55e2ec817099042e40b0864e740e439b12067d9084e6c1b01db1920e01b8104b12b97c40a6450b6c2853e69bc52839e0519a013d6e84e10d9aa0eb7148c7c105638801eb4022c95043d3214deb0aa670d41b15e032a350092cd91c8aa23467386005ca8c0b54e41709bc1648a088504c3e5c9eb1d74eb635bc3105220a21943e60742b404214031ae7c1c93c4aa13c6343dba4c0148101e81d0172c731310d8820b0ed702982680d7b0e0822704c4cd38d4098dce65aca10832061773217d48cdd4908c204a3a59b37260254344ec08119b0ce097e7a3cadbd60b30e644203b11c1580d9e10c50432abb1cb5bcc06009033e5e34eea8c105304b670580570805702080700077d2d787dd000d02080d5020d5025504604b09aeb055e49b339867d926cce61b550eba60e109100d31da6c275067b09262c2a1144a8389860ed905d839a74c7074199565c8780c0b602baa1824aae809e0302d235956641d03391b2ad55de9b0a2204ed714d7b1088a0e6b7557a8e46cc01a18811999eee5ea5b4d10c0030471e5ab5bbb66644224a40c0522c187a0a75e92378d4782d172dc86b5da0ad24388503028940a05b522e0d133d0492c386107cc470b885e50a016280085067818498362688e5e2d6978b5b22989c261242d9052006520e673d31ea0de8180156289540242b70ab4c7cd9b085909a10d9b3e32d50ed42402a9146a801817b0578cbce6704a6004a09b424864391944dad1e96b47a711646c192181e60a1001468050a7a11d0e233e0861c34920bcc8b0744ada05029140c0a11c24b505bad613b4e8b41e2b1ec497ae505e18344a0302524422666dddad5a78e20c00308b2da57a777999881185803362715eaaed67051108deb28eb7204450d97baab54d89cc0b8266a9ac4b40c07901755241855d406d0301e13a6a9982e0e32e59c1ba09b706191c15228854346490de60ae4365b8cb0089087065d70aad86733649be619ccd927aa0d7590d206200a40ab040ab01040b000bbe1eb4bee000e01040ea010ea01aae6d20ca08315772c7a7cc09006033dad38dd54c20a30879b01a8388dc0422670cd06bdb53c5e7e90730d988103722c2a4064ecd9a5c520431092bb312be84cee8604c108535a673b1902b1cb32320e441070deb01641940eb70d0411b08c8ce34e80b8178081280325dbc2c63c85523c9383e758c0284202d42e067c29845044a08c3dac6d72eb8d793a7c320a110512683d90e8272ad03153a0061ce62c4551389b34900ac54c07a8d82b0e6550d7b284cbc20a934402d78011c6a083e3128ed70559b0872176bc80598a079c14a3d967ca1436d0a265023e9d48d2081d8070498db80d83672109be6048d9c2702e72610d027420990e813747aa54c0e64218000024819b0315aad1dc42b0660ab10b434a11e8b094464c6c14393191160e2b44a1c1e04ea020d9176878d2c6285853022c3880c5252893872d29d46708004c988ee6d461ec0ed54a109604a157b03b49179bb226310000000000000000c0000000000000000003000000000000000⟩
def t48_257 : Rule := ⟨257, 16, 0, 256, 0x20000800a8, 0x0, 22, 0x0, 0x6effb90c707e0ff0bd0d30e6ff9b0eb0d30550c70eb0ff00ff0df06b0be0e90f70ff00ff0ef09707d0d60fb0d9ff670d70e30aa0cb0d709dff760cb0bd0ff07e0e300000000000000000000000aebeba0f00a101404a00f57dff7d00e0ff0c30ff0b0000000000000000000000007b69ed0cf0e50eb05b0f30e5d75b01f03809602c0f400000000000000000000000f3d7cf01a0e908206b0a40f3ebcf0250d604109705800000000000000000000000daeba702f03406901c0f80b796de0cf0da0d70a70f300000000000000000000000beffbe00d0ff0c30ff07005d7d750f005202808500fa00000003000000000000c0⟩
def t48_353 : Rule := ⟨353, 22, 0, 352, 0x20800020a8, 0x0, 17, 0x10000000000000000000000000000000000000000000000000000000000000000000000f00000000000e0000000000000d000000000000000000000c0000000000000000000b00000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000600000000000000000005000000000000000000000400000000000003000000000002000000000000000000000000000000000000000000000000000000000000000000000100, 0x8f1ff7febfdff4f20fe2dcef69fb378bf014eeaeffffbabb145fbe8f637dc9f2bef0facff5ffff5ff3af07ee63ffd7ffc9bbd0fff5ff6aa9ff5fff0e6f7fbc7d3efdf9b0d9fbf7cbe3dfef670fffaff9556ffafff0bdd93ffebffc677e0f5cffaffffaff35f0f7d4f93bec6f17df028dd5dffff757728afd1ecdf96f73b47f04f2ffbfd7feff8f100030000000000c000⟩
def t48_401 : Rule := ⟨401, 25, 0, 400, 0x20808a2008, 0x0, 36, 0x0, 0xb0b0007f00ffff00fd000e0e0000fd7f0000000000000000000000000000000000000000b0b000f500bbee005f000e0e0000affaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0f0009f00fd7f00f6000f0b0000ffff0000f0c000ff00dff700ff00030f0000bbee0000000000000000000000000000000000000000000000000000000000000000000000000000f0b000fd00dd77007f000e0f0000eebb0000f0b000df00dbe700f7000e0f0000ffff0000f07000ef00e7db00fb000d0f0000ffff0000f07000fe00eebb00bf000d0f0000dd770000000000000000000000000000000000000000000000000000000000000000000000000000f0c000ff00effb00ff00030f000077dd0000d0f0006f00febf00f9000f070000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000707000fa0077dd00af000d0d00005ff55000000000000000000000000000000000000000707000bf00ffff00fe000d0d0000febf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f03000fb007ffd00ef000c0f0000ffff0000d0f000fb007ffd00ef000f070000f69f0000e0f000f700bffe00df000f0b0000f96f0000f03000f700bffe00df000c0f0000ffff0000003000000000000000000c00000000000⟩
def t48_449 : Rule := ⟨449, 28, 0, 448, 0x20a00a2008, 0x0, 36, 0x0, 0x7070f00700d00f0d0d0f075d00000075d0fa00000000000000000000000000000000000070f0f00f00f00f0f0d0f05f7000000df50f0000000000000000000000000000000000000f0f0e00a00a00b0f0f0f0eff000000ffb0f000000000000000000000000000000000000000000000000000000000000000000000000070f0c00e00b0030f0d090fff000000fff060000000000000000000000000000000000000000000000000000000000000000000000000b0f0c00d0070030f0e060fff000000fff090000000000000000000000000000000000000000000000000000000000000000000000000f0f0d0050050070f0f0f0dff000000ff70f0000000000000000000000000000000000000b0f0f00f00f00f0f0e0f0afb000000efa0f0000000000000000000000000000000000000b0b0f00b00e00f0e0e0f0bae000000bae0f5000000000000000000000000000000000000f0f0f00900600f0f0f070fbf000000fef0d00000000000000000000000000000000000007030e00f00f00b0c0d0f0fff000000fff0f030f0f00f00f00f0f0c0d0fef000000fbf070b070f00f00f00f0d0e0f0ff60000009ff0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070b0f00f00f00f0e0d0f0ff90000006ff0f030f0f00f00f00f0f0c0e0fdf000000f7f0b0b030d00f00f0070c0e0f0fff000000fff0f0000000000000000000000000000000000000f0f0f00600900f0f0f0b0f7f000000fdf0e0c00000000000000003000000000000000000⟩

def stage48 : List Rule := [t48_64, t48_17, t48_97, t48_193, t48_241, t48_337, t48_433, t48_577, t48_673, t48_769, t48_1009, t48_113, t48_1153, t48_1201, t48_257, t48_353, t48_401, t48_449]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_64 : Rule.Good data 24 2 t48_64 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_17 : Rule.Good data 24 2 t48_17 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_97 : Rule.Good data 24 2 t48_97 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_193 : Rule.Good data 24 2 t48_193 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_241 : Rule.Good data 24 2 t48_241 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_337 : Rule.Good data 24 2 t48_337 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_433 : Rule.Good data 24 2 t48_433 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_577 : Rule.Good data 24 2 t48_577 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_673 : Rule.Good data 24 2 t48_673 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_769 : Rule.Good data 24 2 t48_769 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_1009 : Rule.Good data 24 2 t48_1009 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_113 : Rule.Good data 24 2 t48_113 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_1153 : Rule.Good data 24 2 t48_1153 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_1201 : Rule.Good data 24 2 t48_1201 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_257 : Rule.Good data 24 2 t48_257 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_353 : Rule.Good data 24 2 t48_353 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_401 : Rule.Good data 24 2 t48_401 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem good_t48_449 : Rule.Good data 24 2 t48_449 := by
  unfold Rule.Good Rule.Rotates Ordinary Exceptional
  decide +kernel

theorem pass48 : ∀ r ∈ stage48, Rule.Good data 24 2 r := by
  unfold stage48
  simp only [List.forall_mem_cons]
  exact ⟨good_t48_64, good_t48_17, good_t48_97, good_t48_193, good_t48_241, good_t48_337, good_t48_433, good_t48_577, good_t48_673, good_t48_769, good_t48_1009, good_t48_113, good_t48_1153, good_t48_1201, good_t48_257, good_t48_353, good_t48_401, good_t48_449, by simp⟩

def gate48 (us vs : List Nat) (a b : Nat) : Nat :=
  let n := width 2 us vs
  let z := full n
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs (stopMask t48_64)) (rightSide 2 us vs t48_64.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_64.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 64) 64) (Nat.mod b 64)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_17.mark) (rightSide 2 us vs t48_17.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_17.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod a 17) 17) (Nat.mod b 17)))) 16)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_97.mark) (rightSide 2 us vs t48_97.mark)) (Nat.mul n (shortCode t48_97 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_193.mark) (rightSide 2 us vs t48_193.mark)) (Nat.mul n (shortCode t48_193 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_241.mark) (rightSide 2 us vs t48_241.mark)) (Nat.mul n (shortCode t48_241 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_337.mark) (rightSide 2 us vs t48_337.mark)) (Nat.mul n (shortCode t48_337 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_433.mark) (rightSide 2 us vs t48_433.mark)) (Nat.mul n (shortCode t48_433 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_577.mark) (rightSide 2 us vs t48_577.mark)) (Nat.mul n (shortCode t48_577 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_673.mark) (rightSide 2 us vs t48_673.mark)) (Nat.mul n (shortCode t48_673 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_769.mark) (rightSide 2 us vs t48_769.mark)) (Nat.mul n (shortCode t48_769 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1009.mark) (rightSide 2 us vs t48_1009.mark)) (Nat.mul n (shortCode t48_1009 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_113.mark) (rightSide 2 us vs t48_113.mark)) (Nat.mul n (shortCode t48_113 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1153.mark) (rightSide 2 us vs t48_1153.mark)) (Nat.mul n (shortCode t48_1153 a b)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_1201.mark) (rightSide 2 us vs t48_1201.mark)) (Nat.mul n (shortCode t48_1201 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_257.mark) (rightSide 2 us vs t48_257.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_257.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 257) 16) 257) 22) 22) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 257) 16) 257) 22)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_353.mark) (rightSide 2 us vs t48_353.mark)) (Nat.mul n (shortCode t48_353 a b)))
  bif Nat.beq z 0 then 0 else
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_401.mark) (rightSide 2 us vs t48_401.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_401.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 401) 25) 401) 36) 36) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 401) 25) 401) 36)))) 16)))
  let z := Nat.land z (Nat.shiftRight (tape n (leftSide 2 us vs t48_449.mark) (rightSide 2 us vs t48_449.mark)) (Nat.mul n (Nat.mod (Nat.shiftRight t48_449.bits (Nat.mul 4 (Nat.add (Nat.mul (Nat.mod (Nat.mod (Nat.pow (Nat.mod a 449) 28) 449) 36) 36) (Nat.mod (Nat.mod (Nat.pow (Nat.mod b 449) 28) 449) 36)))) 16)))
  bif Nat.beq z 0 then 0 else
  z

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem numeric48 : Keeps data 24 2 gate48 := by
  have e : gate48 = fun us vs a b => sweep 2 us vs a b (full (width 2 us vs)) stage48 := by rfl
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc
  exact full_gate evenData (.inl rfl) pass48 he hu hv hx hy hc

def go48 (us vs : List Nat) (a b : Nat) : Bool :=
  Nat.beq (gate48 us vs a b) 0

theorem safe48 : Solves data 24 go48 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.stop numeric48 he hu hv hx hy hc h

def go24 (us vs : List Nat) (a b : Nat) : Bool :=
  check 2 12 us vs a b (gate24 us vs a b) (go48 us vs)

theorem safe24 : Solves data 12 go24 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.lift (.inl rfl) numeric24 safe48 he hu hv hx hy hc h

def go12 (us vs : List Nat) (a b : Nat) : Bool :=
  check 2 6 us vs a b (gate12 us vs a b) (go24 us vs)

theorem safe12 : Solves data 6 go12 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact Solves.lift (.inl rfl) numeric12 safe24 he hu hv hx hy hc h

def go6 (us vs : List Nat) (a b : Nat) : Bool :=
  check 3 2 us.reverse vs a b (gate6 us vs a b) (go12 us vs)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem safe6 : Solves data 2 go6 := by
  have e : gate6 = fun us vs a b => sift3 us vs a b (full (width 3 us vs)) stage6 := by rfl
  unfold go6
  rw [e]
  intro us vs a b x y f g he hu hv hx hy hc h
  exact ternary_step pass6 safe12 he hu hv hx hy hc h

def step4 (us vs : List Nat) (a b : Nat) : Bool :=
  Nat.beq (gate4 us vs a b) 0 || go6 us vs a b

def go4 (us vs : List Nat) (a b : Nat) : Bool :=
  bif Nat.beq (Nat.mod (Nat.add b data.gap) 8) 0 then step4 us vs a b
  else step4 (us.erase 2) vs a b

theorem verified : Safe data go4 := by
  intro us vs a b x y f g he hu hv hx hy hc h
  exact pinTwo (go := step4) evenData (Solves.precheck numeric4 safe6) he hu hv hx hy hc h

end TwelvePos

namespace TwelvePos
open LiftGrid12p

def startSet := first seed (seed.oct.two::odds)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case100 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [] (Nat.land (Nat.land startSet (Nat.xor seed.all r3.col)) (Nat.xor seed.all r5.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case101 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · refine branch ?_ ?_ ?_
            · as_aux_lemma => decide +kernel
            · refine branch ?_ ?_ ?_
              · as_aux_lemma => decide +kernel
              · refine branch ?_ ?_ ?_
                · as_aux_lemma => decide +kernel
                · refine branch ?_ ?_ ?_
                  · as_aux_lemma => decide +kernel
                  · as_aux_lemma => decide +kernel
                  · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case102 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r5] (Nat.land startSet (Nat.xor seed.all r3.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

theorem case10 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [] (Nat.land startSet (Nat.xor seed.all r3.col)) = true :=
  branch case100 case101 case102

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case110 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1110 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1111 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r5, r3, r2] [] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1112 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [r7] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

theorem case111 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r5, r3, r2] [] startSet = true :=
  branch case1110 case1111 case1112

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1120 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r5] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · refine branch ?_ ?_ ?_
            · as_aux_lemma => decide +kernel
            · refine branch ?_ ?_ ?_
              · as_aux_lemma => decide +kernel
              · refine branch ?_ ?_ ?_
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
                · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1121 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r3, r2] [r5] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11220 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r7, r5] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by
  refine branch ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case11221 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r3, r2] [r7, r5] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112220 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r3, r2] [r11, r7, r5] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112221 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r3, r2] [r11, r7, r5] startSet = true := by
  refine branch ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case112222 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r3, r2] [r13, r11, r7, r5] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · refine branch ?_ ?_ ?_
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

theorem case11222 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r11, r7, r5] startSet = true :=
  branch case112220 case112221 case112222

theorem case1122 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r7, r5] startSet = true :=
  branch case11220 case11221 case11222

theorem case112 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [r5] startSet = true :=
  branch case1120 case1121 case1122

theorem case11 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31, r37] [r3, r2] [] startSet = true :=
  branch case110 case111 case112

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1200 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r3] (Nat.land (Nat.land startSet (Nat.xor seed.all r5.col)) (Nat.xor seed.all r7.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1201 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1202 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

theorem case120 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r3] (Nat.land startSet (Nat.xor seed.all r5.col)) = true :=
  branch case1200 case1201 case1202

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1210 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12110 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r5, r2] [r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by
  refine branch ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12111 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r7, r5, r2] [r3] startSet = true := by
  refine branch ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · refine branch ?_ ?_ ?_
            · refine branch ?_ ?_ ?_
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · refine branch ?_ ?_ ?_
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12112 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r5, r2] [r11, r3] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

theorem case1211 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r5, r2] [r3] startSet = true :=
  branch case12110 case12111 case12112

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12120 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r7, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12121 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r5, r2] [r7, r3] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · refine branch ?_ ?_ ?_
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12122 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r11, r7, r3] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · refine branch ?_ ?_ ?_
            · as_aux_lemma => decide +kernel
            · refine branch ?_ ?_ ?_
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

theorem case1212 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r7, r3] startSet = true :=
  branch case12120 case12121 case12122

theorem case121 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r5, r2] [r3] startSet = true :=
  branch case1210 case1211 case1212

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1220 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r7.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12210 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r5, r3] (Nat.land startSet (Nat.xor seed.all r11.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case12211 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r11, r7, r2] [r5, r3] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122120 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r7, r2] [r11, r5, r3] (Nat.land startSet (Nat.xor seed.all r13.col)) = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122121 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r13, r7, r2] [r11, r5, r3] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · refine branch ?_ ?_ ?_
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · refine branch ?_ ?_ ?_
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case122122 :
    visit data seed go4 [r17, r19, r23, r29, r31, r37] [r7, r2] [r13, r11, r5, r3] startSet = true := by
  refine branch ?_ ?_ ?_
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

theorem case12212 :
    visit data seed go4 [r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r11, r5, r3] startSet = true :=
  branch case122120 case122121 case122122

theorem case1221 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r7, r2] [r5, r3] startSet = true :=
  branch case12210 case12211 case12212

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem case1222 :
    visit data seed go4 [r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r7, r5, r3] startSet = true := by
  refine branch ?_ ?_ ?_
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine branch ?_ ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
  · refine branch ?_ ?_ ?_
    · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · refine branch ?_ ?_ ?_
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel

theorem case122 :
    visit data seed go4 [r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r5, r3] startSet = true :=
  branch case1220 case1221 case1222

theorem case12 :
    visit data seed go4 [r5, r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [r3] startSet = true :=
  branch case120 case121 case122

theorem case1 :
    visit data seed go4 [r3, r5, r7, r11, r13, r17, r19, r23, r29, r31, r37] [r2] [] startSet = true :=
  branch case10 case11 case12

end TwelvePos

namespace TwelvePos
open LiftGrid12p

theorem excluded {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 38)
    (hy : y ∈ Nat.smoothNumbers 38) (ht : 2 ∣ x) :
    ¬ x ≡ y + data.gap [MOD data.base] := by
  apply universal (s := seed) (go := go4) (rs := odds)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime_list prepared verified case1 hx hy ht

end TwelvePos

theorem OMA.solution : OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  refine ⟨TwelvePos.data.base,by decide +kernel,by decide +kernel,?_⟩
  intro x hx y hy _ _ ht h
  exact TwelvePos.excluded hx hy ht h
