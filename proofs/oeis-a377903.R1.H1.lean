import OMAReductions.R_oeis_a377903_R1
import Mathlib

/-!
Following the pending-suffix formulation of @AllInStride (#1024698),
we bound the greedy choice uniformly without zero padding.
For a pending word of length L ≥ 2 and value s, the s-digit
repunit is fresh. A smaller term has digit sum ≤ 9s < 10s,
so its sum cannot extend the pending word. If the chosen term
has at least 10^(L-1) digits then the queue strictly grows.
-/
namespace DecimalQueue
open OMA.S_oeis_a377903

private def ds (x : ℕ) := (decimal x).sum

private lemma valid (x : ℕ) : ∀ d ∈ decimal x, d < 10 := by
  intro d hd
  exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hd)

private lemma head (x : ℕ) (hx : 0 < x) : (decimal x).head? ≠ some 0 := by
  unfold decimal
  rw [List.head?_reverse,List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne')]
  exact fun e => Nat.getLast_digit_ne_zero 10 hx.ne' (Option.some.inj e)

private lemma digitsBound (x : ℕ) : ds x ≤ 9*(decimal x).length := by
  have aux (l : List ℕ) (h : ∀ d ∈ l, d < 10) : l.sum ≤ 9*l.length := by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.forall_mem_cons,List.sum_cons,List.length_cons] at *
      specialize ih h.2
      omega
  exact aux _ (valid x)

private lemma decode {p : List ℕ} (h : p.head? ≠ some 0) (v : ∀ d ∈ p, d < 10) :
    decimal (Nat.ofDigits 10 p.reverse) = p := by
  unfold decimal
  rw [Nat.digits_ofDigits _ (by decide : 1 < 10) _ (fun d hd => v d (List.mem_reverse.mp hd)),
    List.reverse_reverse]
  intro ne e
  apply h
  have a := List.head?_reverse (l:=p.reverse)
  rw [List.reverse_reverse,List.getLast?_eq_some_getLast ne,e] at a
  exact a

private lemma nonzero {x : ℕ} (h : 0 < x) : 0 < (decimal x).length := by
  simpa [decimal,List.length_pos_iff,Nat.digits_ne_nil_iff_ne_zero] using h.ne'

private lemma small (x : ℕ) {n : ℕ} (hx : x < 10^n) : (decimal x).length ≤ n := by
  simpa [decimal] using (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx

private lemma below (x : ℕ) : x < 10^(decimal x).length := by
  simpa [decimal] using Nat.lt_base_pow_length_digits (b:=10) (m:=x) (by decide)

private lemma growth {x : ℕ} (hx : 0 < x) :
    (decimal (ds x)).length ≤ (decimal x).length ∧
    (3 ≤ (decimal x).length → (decimal (ds x)).length < (decimal x).length) := by
  have a (k : ℕ) (hk : 1 ≤ k) : 9*k < 10^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  have b (k : ℕ) (hk : 2 ≤ k) : 9*(k+1) < 10^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  refine ⟨small _ ((digitsBound x).trans_lt (a _ (nonzero hx))),fun h => ?_⟩
  have t := b ((decimal x).length-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at t
  have := small _ ((digitsBound x).trans_lt t)
  omega

private lemma repunit {s : ℕ} (hs : 0 < s) :
    ∃ x, 0 < x ∧ ds x = s ∧ (decimal x).length = s := by
  let l := List.replicate s 1
  let x := Nat.ofDigits 10 l.reverse
  have e : decimal x = l := by
    apply decode
    · cases s with
      | zero => omega
      | succ => simp [l,List.replicate_succ]
    · intro d hd
      have := List.eq_of_mem_replicate hd
      omega
  have len : (decimal x).length = s := by simp [e,l]
  refine ⟨x,?_,by simp [ds,e,l],len⟩
  by_contra! h
  rw [show x = 0 by omega] at len
  simp [decimal] at len
  omega

private lemma passes {xs p : List ℕ}
    (eq : xs.flatMap decimal = xs.flatMap (fun x => decimal (ds x)) ++ p)
    (x : ℕ) : canAppend xs x = true ↔
    0 < x ∧ x ∉ xs ∧ ∃ r, p ++ decimal x = decimal (ds x) ++ r ∧ r.head? ≠ some 0 := by
  unfold ds at *
  simp only [canAppend, List.flatMap_append,List.flatMap_singleton,eq,List.append_assoc,
    Bool.and_eq_true, decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,Ne,List.contains_iff_mem,
    List.isPrefixOf_iff_prefix,bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨hx,hn⟩,⟨r,er⟩⟩,hr⟩
    rw [List.append_assoc] at er
    refine ⟨hx,hn,r,List.append_cancel_left er.symm,?_⟩
    rw [← er,← List.append_assoc,List.drop_left] at hr
    exact hr
  · rintro ⟨hx,hn,r,er,hr⟩
    rw [er,← List.append_assoc,List.drop_left]
    exact ⟨⟨⟨hx,hn⟩,List.prefix_append _ _⟩,hr⟩

private lemma appendable {xs p : List ℕ}
    (eq : xs.flatMap decimal = xs.flatMap (fun x => decimal (ds x)) ++ p)
    {x : ℕ} (hx : 0 < x) (fresh : x ∉ xs)
    (prefixOK : ∃ r, p = decimal (ds x) ++ r ∧ r.head? ≠ some 0) : canAppend xs x = true := by
  obtain ⟨r,e,h⟩ := prefixOK
  refine (passes eq x).mpr ⟨hx,fresh,r ++ decimal x,by rw [e,List.append_assoc],?_⟩
  cases r with
  | nil => exact head x hx
  | cons => exact h

private lemma noLookahead {p r : List ℕ} {x : ℕ}
    (e : p ++ decimal x = decimal (ds x) ++ r) (hr : r.head? ≠ some 0)
    (bound : ds x < 10 * Nat.ofDigits 10 p.reverse) :
    ∃ t, p = decimal (ds x) ++ t ∧ t.head? ≠ some 0 := by
  have a : decimal (ds x) <+: p ++ decimal x := ⟨r,e.symm⟩
  have b : decimal (ds x) <+: p := by
    rcases List.prefix_or_prefix_of_prefix a (List.prefix_append p (decimal x)) with h|⟨t,ht⟩
    · exact h
    · by_cases z : t = []
      · rw [z,List.append_nil] at ht
        rw [ht]
      have ht' := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) ht
      simp only [decimal,List.reverse_reverse,Nat.ofDigits_digits,List.reverse_append,
        Nat.ofDigits_append,List.length_reverse] at ht'
      have q : 10 ≤ 10^t.length :=
        Nat.pow_le_pow_right (by decide : 0 < 10) (List.length_pos_iff.mpr z)
      have := Nat.mul_le_mul_right (Nat.ofDigits 10 p.reverse) q
      omega
  obtain ⟨t,ht⟩ := b
  refine ⟨t,ht.symm,?_⟩
  rw [← ht,List.append_assoc] at e
  rw [← List.append_cancel_left e] at hr
  cases t with
  | nil => simp
  | cons => exact hr

private theorem greedy : OMA.R_oeis_a377903_R1.H1 := by
  intro xs p h
  obtain ⟨eq,hl,hh,hv,prior⟩ := h
  let s := Nat.ofDigits 10 p.reverse
  have d : decimal s = p := decode hh hv
  have lo : 10^(p.length-1) ≤ s := by
    by_contra! h
    have := small _ h
    rw [d] at this
    omega
  have hi : s < 10^p.length := by simpa only [d] using below s
  obtain ⟨u,hu,du,lu⟩ := repunit (show 0 < s from lt_of_lt_of_le (by positivity) lo)
  have fresh : u ∉ xs := by
    intro mem
    have := prior u mem
    omega
  have ok := appendable eq hu fresh ⟨[],by rw [du,d,List.append_nil],by simp⟩
  set x := sInf {y | canAppend xs y = true}
  have best (y : ℕ) (hy : canAppend xs y = true) : x ≤ y :=
    Nat.sInf_le (s:={y | canAppend xs y = true}) hy
  have cx : canAppend xs x = true := Nat.sInf_mem (s:={y | canAppend xs y = true}) ⟨u,ok⟩
  have len : (decimal x).length ≤ s := by
    have := below u
    rw [lu] at this
    exact small x ((best u ok).trans_lt this)
  obtain ⟨pos,unused,r,er,hr⟩ := (passes eq x).mp cx
  have cut := noLookahead er hr (show ds x < 10*s by have := digitsBound x;have := nonzero pos; omega)
  refine ⟨⟨⟨pos,unused,cut,?_⟩,?_⟩,len,?_⟩
  · intro y hy lt same
    by_contra out
    have := best y (appendable eq hy out (by rw [show ds y = ds x from same];exact cut))
    omega
  · intro y hy
    exact best y (appendable eq hy.1 hy.2.1 hy.2.2.1)
  · obtain ⟨t,et,ht⟩ := cut
    have le : p.length = (decimal (ds x)).length + t.length := by rw [et,List.length_append]
    have drop : p.drop (decimal (ds x)).length = t := by rw [et,List.drop_left]
    have g := growth pos
    have inc : p.length ≤ (t ++ decimal x).length := by rw [List.length_append];omega
    have drop' : p.drop (decimal (decimal x).sum).length = t := drop
    simp only [drop']
    refine ⟨?_,hl.trans inc,?_,?_,?_⟩
    · simp only [List.flatMap_append,List.flatMap_singleton,eq,et,List.append_assoc,ds]
    · cases t with
      | nil => exact head x pos
      | cons => exact ht
    · intro a ha
      rcases List.mem_append.mp ha with m|m
      · exact hv _ (by rw [et];exact List.mem_append_right _ m)
      · exact valid _ _ m
    · intro y hy
      have pow := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.sub_le_sub_right inc 1)
      rcases List.mem_append.mp hy with m|m
      · exact lt_of_lt_of_le (prior _ m) pow
      obtain rfl : y = x := List.mem_singleton.mp m
      by_cases sh : (decimal x).length < 10^(p.length-1)
      · exact sh.trans_le pow
      have lb : 10 ≤ 10^(p.length-1) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ p.length-1)
      have := g.2 (by omega)
      exact lt_of_lt_of_le (len.trans_lt hi) (Nat.pow_le_pow_right (by decide : 0 < 10)
        (by rw [List.length_append];omega))

end DecimalQueue

theorem OMA.solution : OMA.R_oeis_a377903_R1.H1 := DecimalQueue.greedy
