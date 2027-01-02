import Left
import Signed

namespace LongPath

open OMA.S_oeis_a304174 Finset CRecord

/-- A high prefix of a Collatz orbit. The list records only odd departures,
in forward order, with the ending value stored separately. -/
inductive Piece : ℕ → ℕ → ℕ → List ℕ → Prop where
  | stop (x : ℕ) : Piece x x 0 []
  | half {x y h a} (e : x%2=0) (tail : Piece (x/2) y h a) : Piece x y (h+1) a
  | triple {x y h a} (hi : K ≤ x) (tail : Piece (3*x+1) y h a) : Piece x y h (x::a)

abbrev B : ℚ := 12582912
def bill (a : List ℕ) : ℚ := (a.map fun (x : ℕ) => (1:ℚ)/(3*x)).sum

@[simp] theorem bill_nil : bill [] = 0 := rfl
@[simp] theorem bill_cons (x : ℕ) (a : List ℕ) :
    bill (x::a) = 1/(3*x) + bill a := by simp [bill]

theorem bill_pos (a : List ℕ) : 0 ≤ bill a := by
  induction a with
  | nil => simp
  | cons x a ih => rw [bill_cons]; exact add_nonneg (by positivity) ih

theorem Piece.high {x y h a} (p : Piece x y h a) :
    ∀ z ∈ a, K ≤ z := by
  induction p with
  | stop => simp
  | half e p ih => exact ih
  | triple hi p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|b
    · exact hi
    · exact ih z b

theorem Piece.cap {x y h a} (p : Piece x y h a) : bill a ≤ a.length/B := by
  induction p with
  | stop => simp
  | half e p ih => exact ih
  | @triple x y h a hi p ih =>
    have kk : (4194304:ℚ) ≤ x := by exact_mod_cast hi
    have d : 1/(3*(x:ℚ)) ≤ 1/B := one_div_le_one_div_of_le (by norm_num [B])
      (by unfold B; linarith)
    rw [bill_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm, add_div]
    exact add_le_add ih d

/-- The two inequalities follow by inserting one step in front.
The inverse estimate is a form of @Rahpaka's loss lemma. -/
theorem Piece.estimate {x y h a} (p : Piece x y h a) :
    ((2:ℚ)^h*y ≥ 3^a.length*x) ∧
    (a ≠ [] → (3:ℚ)^a.length*x < 2^h*y) ∧
    ((1-bill a)*2^h*y ≤ 3^a.length*x) := by
  induction p with
  | stop x => simp
  | @half x y h a e p ih =>
    have v : (x:ℚ) = 2*((x/2:ℕ):ℚ) := by exact_mod_cast (show x=2*(x/2) by omega)
    rw [v, pow_succ]
    refine ⟨?_, fun ha => ?_, ?_⟩
    · linarith only [ih.1]
    · linarith only [ih.2.1 ha]
    · linarith only [ih.2.2]
  | @triple x y h a hi p ih =>
    have v : ((3*x+1:ℕ):ℚ) = 3*x+1 := by push_cast; rfl
    rw [v] at ih
    rw [List.length_cons, pow_succ, bill_cons]
    have b : 0 < (3:ℚ)^a.length := by positivity
    have s : 3^a.length ≤ 1/(3*(x:ℚ)) * 2^h*y := by
      have xp : (0:ℚ) < x := by exact_mod_cast (show 0<x by unfold K at hi; omega)
      rw [mul_assoc, one_div, le_inv_mul_iff₀ (by positivity)]
      linarith only [ih.1,b]
    refine ⟨?_, fun _ => ?_, ?_⟩
    · linarith only [ih.1,b]
    · linarith only [ih.1,b]
    · linarith only [ih.2.2,s]

theorem Piece.link {x y h a} (p : Piece x y h a) (pos : a ≠ []) (len : a.length ≤ 2091) :
    Link a.length h x y := by
  refine ⟨p.estimate.2.1 pos, ?_⟩
  have sm : bill a ≤ 1/5001 := p.cap.trans (by
    have e : (a.length:ℚ) ≤ 2091 := by exact_mod_cast len
    unfold B
    linarith)
  have e := mul_le_mul_of_nonneg_right sm (show 0 ≤ (2:ℚ)^h*y by positivity)
  linarith only [p.estimate.2.2,e]

/-- Odd departures can be used as endpoints of a shorter piece. -/
theorem Piece.slice {x y h a} (p : Piece x y h a) (i j : ℕ) (u : i < j) (v : j < a.length) :
    ∃ k c, Piece (a[i]'(by omega)) (a[j]) k c ∧ c.length = j-i := by
  induction p generalizing i j with
  | stop => simp at v
  | half e p ih => exact ih i j u v
  | @triple x y h a hi p ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have seg : ∀ {x y h a}, Piece x y h a → ∀ (i : ℕ) (hi : i < a.length),
            ∃ k c, Piece x (a[i]) k c ∧ c.length = i := by
          intro w t m l z
          induction z with
          | stop => simp
          | half e s ih =>
            intro i h
            obtain ⟨k,c,r,l⟩ := ih i h
            exact ⟨k+1,c,.half e r,l⟩
          | @triple w t m l b s ih =>
            intro i h
            cases i with
            | zero => exact ⟨0,[],.stop _,rfl⟩
            | succ i =>
              obtain ⟨k,c,r,l⟩ := ih i (by simpa using h)
              exact ⟨k,w::c,.triple b r,by simp [l]⟩
        obtain ⟨k,c,r,l⟩ := seg p j (by simpa using v)
        exact ⟨k,x::c,.triple hi r,by simp [l]⟩
      | succ i =>
        obtain ⟨k,c,r,l⟩ := ih i j (by omega) (by simpa using v)
        exact ⟨k,c,r,by omega⟩

theorem Piece.spread {x y h a} (p : Piece x y h a) (len : a.length ≤ 2091) :
    bill a * B ≤ 15101/10 := by
  let f (i : ℕ) := a[i]?.getD 0
  have at_i (i : ℕ) (h : i < a.length) : f i = a[i] := by simp [f,h]
  have hi (i : ℕ) (h : i < a.length) : K ≤ f i := by
    rw [at_i i h]
    exact p.high _ (List.getElem_mem _)
  have link (i j : ℕ) (u : i < j) (v : j < a.length) : ∃ b, Link (j-i) b (f i) (f j) := by
    obtain ⟨k,c,r,l⟩ := p.slice i j u v
    rw [at_i i (by omega), at_i j v, ← l]
    refine ⟨k,r.link ?_ (by omega)⟩
    rintro rfl
    simp at l
    omega
  apply le_trans _ (total_cost len hi link)
  unfold bill Cost
  have el : a = (List.range a.length).map f := by
    apply List.ext_getElem
    · simp
    · intro i h _
      simp [at_i i h]
  conv_lhs => lhs; arg 1; arg 2; rw [el]
  rw [List.map_map, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range, Finset.sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro i h
  have v := mem_range.mp h
  simp [at_i i v, B]
  ring

end LongPath
