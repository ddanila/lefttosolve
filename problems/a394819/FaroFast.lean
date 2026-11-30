import FaroPermutation

namespace A394819

open OMA.S_oeis_a394819

def weaveSequential (ratio : ℕ) (shortFirst : Bool) :
    List ℕ → List ℕ → List ℕ
  | [], _ => []
  | card :: tail, long =>
    let chunk := long.take ratio
    let rest := weaveSequential ratio shortFirst tail (long.drop ratio)
    if shortFirst then card :: (chunk ++ rest) else chunk ++ card :: rest

private theorem weaveSequential_eq (ratio : ℕ) (shortFirst : Bool)
    (short long : List ℕ) (start : ℕ) :
    weaveSequential ratio shortFirst short (long.drop (start * ratio)) =
      (short.zipIdx start).flatMap (fun (card, i) =>
        let chunk := (long.drop (i * ratio)).take ratio
        if shortFirst then card :: chunk else chunk ++ [card]) := by
  induction short generalizing start with
  | nil => rfl
  | cons card tail ih =>
    simp only [weaveSequential, List.zipIdx_cons, List.flatMap_cons]
    rw [List.drop_drop, show start * ratio + ratio = (start + 1) * ratio by
      rw [Nat.add_mul, Nat.one_mul]]
    rw [ih (start+1)]
    cases shortFirst <;> simp [List.append_assoc]

def faroSequential (left right : List ℕ) : List ℕ :=
  if left.length ≤ right.length then
    weaveSequential (right.length / left.length) true left right
  else
    weaveSequential (left.length / right.length) false right left

theorem faroSequential_eq (left right : List ℕ) :
    faroSequential left right = faro left right := by
  simp only [faroSequential, faro]
  split
  · simpa [List.drop_zero] using
      weaveSequential_eq (right.length / left.length) true left right 0
  · simpa [List.drop_zero] using
      weaveSequential_eq (left.length / right.length) false right left 0

private theorem weave_append_last (ratio pieces short : ℕ) (inner last : List ℕ)
    (hlen : inner.length = pieces * ratio) :
    weaveSequential ratio true (List.replicate (pieces + 1) short) (inner ++ last) =
      short :: (weaveSequential ratio false (List.replicate pieces short) inner ++ last.take ratio) := by
  induction pieces generalizing inner with
  | zero =>
    have hi : inner = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst inner
    simp [List.replicate_succ, weaveSequential]
  | succ pieces ih =>
    have hle : ratio ≤ inner.length := by
      rw [hlen, Nat.succ_mul]
      omega
    have hrest : (inner.drop ratio).length = pieces * ratio := by
      rw [List.length_drop, hlen, Nat.succ_mul]
      omega
    conv_lhs =>
      rw [List.replicate_succ, weaveSequential]
    conv_rhs =>
      rw [List.replicate_succ, weaveSequential]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle, ih _ hrest]
    simp [List.append_assoc]

private theorem drop_final_of_append (width : ℕ) (first last : List ℕ) (h : width ≤ last.length) :
    (first ++ last).drop ((first ++ last).length-width) = last.drop (last.length-width) := by
  have he : first.length + last.length - width = first.length + (last.length-width) := by omega
  rw [List.length_append, he, List.drop_append]
  simp

/-- A long-first singleton shuffle leaves the first block-width entries
unchanged when its long chunk is at least that wide. -/
theorem faro_singleton_first {width ratio short : ℕ} (hw : 0 < width)
    (hr : 1 < ratio) (hle : width ≤ ratio) {long : List ℕ}
    (hlen : long.length = width*ratio) :
    (faro long (List.replicate width short)).take width = long.take width := by
  have hlt : width < long.length := by
    rw [hlen]
    simpa only [Nat.mul_one] using (Nat.mul_lt_mul_of_pos_left hr hw)
  have hdiv : long.length / width = ratio := by rw [hlen, Nat.mul_comm, Nat.mul_div_cancel _ hw]
  have htake : width ≤ (long.take ratio).length := by
    rw [List.length_take_of_le]
    · exact hle
    · rw [hlen]
      exact Nat.le_mul_of_pos_left _ hw
  rw [← faroSequential_eq]
  simp only [faroSequential, List.length_replicate, if_neg (Nat.not_le_of_lt hlt), hdiv]
  obtain ⟨pieces, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [List.replicate_succ, weaveSequential]
  simp only [Bool.false_eq_true, if_false]
  rw [List.take_append_of_le_length htake, List.take_take, min_eq_left hle]

/-- A short-first singleton shuffle leaves the final block-width entries
unchanged when its long chunk is at least that wide. -/
theorem faro_singleton_last {width ratio short : ℕ} (hw : 0 < width)
    (hr : 1 < ratio) (hle : width ≤ ratio) {long : List ℕ}
    (hlen : long.length = width*ratio) :
    (faro (List.replicate width short) long).drop
        ((faro (List.replicate width short) long).length-width) =
      long.drop (long.length-width) := by
  let start := long.take (long.length-ratio)
  let tail := long.drop (long.length-ratio)
  have hratio : ratio ≤ long.length := by
    rw [hlen]
    exact Nat.le_mul_of_pos_left _ hw
  have hprefix : start.length = (width-1)*ratio := by
    rw [List.length_take_of_le (by omega), hlen]
    have e : width = (width-1)+1 := by omega
    conv_lhs => rw [e, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
  have htail : tail.length = ratio := by rw [List.length_drop]; omega
  have hcut : start ++ tail = long := List.take_append_drop _ _
  have hsucc : width-1+1 = width := by omega
  have hweave := weave_append_last ratio (width-1) short start tail hprefix
  rw [hsucc, hcut, List.take_of_length_le (by omega : tail.length ≤ ratio)] at hweave
  have hdiv : long.length / width = ratio := by rw [hlen, Nat.mul_comm, Nat.mul_div_cancel _ hw]
  have hlt : width < long.length := by
    rw [hlen]
    simpa only [Nat.mul_one] using (Nat.mul_lt_mul_of_pos_left hr hw)
  have hresult : faro (List.replicate width short) long =
      (short :: weaveSequential ratio false (List.replicate (width-1) short) start) ++ tail := by
    rw [← faroSequential_eq]
    simpa only [faroSequential, List.length_replicate, if_pos hlt.le, hdiv,
      List.cons_append] using hweave
  rw [hresult, drop_final_of_append _ _ _ (htail.symm ▸ hle)]
  conv_rhs => rw [← hcut, drop_final_of_append _ _ _ (htail.symm ▸ hle)]

/-- If each long-input chunk is a whole block wide, moving the first
constant block inside the shuffle moves the last one outside it. -/
theorem faro_rotate_constant_blocks (pieces first short last : ℕ) (hp : 0 < pieces)
    (inner : List ℕ) (hlen : inner.length = pieces * (pieces+1)) :
    List.replicate (pieces+1) first ++
        faro (List.replicate (pieces+1) short) (inner ++ List.replicate (pieces+1) last) =
      faro (List.replicate (pieces+1) first ++ inner) (List.replicate (pieces+1) short) ++
        List.replicate (pieces+1) last := by
  let width := pieces+1
  have hw : 0 < width := by omega
  have hs : inner.length + width = width * width := by
    rw [hlen]
    exact (Nat.succ_mul pieces width).symm
  have hle : width ≤ width * width :=
    Nat.le_mul_of_pos_left _ hw
  have hlt : width < width * width := by
    rw [show width * width = pieces * width + width from Nat.succ_mul pieces width]
    have := Nat.mul_pos hp hw
    omega
  have hd : width * width / width = width := Nat.mul_div_cancel _ hw
  change List.replicate width first ++
      faro (List.replicate width short) (inner ++ List.replicate width last) =
    faro (List.replicate width first ++ inner) (List.replicate width short) ++
      List.replicate width last
  rw [← faroSequential_eq, ← faroSequential_eq]
  simp only [faroSequential, List.length_append, List.length_replicate, hs,
    show width + inner.length = width * width by omega, if_pos hle,
    if_neg (Nat.not_le_of_lt hlt), hd]
  rw [show width = pieces + 1 from rfl]
  rw [weave_append_last _ _ _ inner _ hlen]
  conv_rhs =>
    rw [List.replicate_succ, weaveSequential]
  have hfirst : (List.replicate (pieces + 1) first).length = pieces + 1 := by simp
  simp only [hfirst ▸ @List.take_append_length _ (List.replicate (pieces+1) first) inner,
    hfirst ▸ @List.drop_append_length _ (List.replicate (pieces+1) first) inner,
    Bool.false_eq_true, if_false, List.take_replicate, min_self, List.append_assoc, List.cons_append]

/-- Deleting the three distinguished labels recovers the inner word of a rotation. -/
theorem faro_rotation_filter (width pieces first short last : ℕ) (hw : 0 < width)
    (inner : List ℕ) (hlen : inner.length = pieces * width)
    (hlabels : ∀ a ∈ inner, a ≠ first ∧ a ≠ short ∧ a ≠ last) :
    ((List.replicate width first) ++
      faro (List.replicate width short) (inner ++ List.replicate width last)).filter
        (fun a => a != first && a != short && a != last) = inner := by
  let keep (a : ℕ) := a != first && a != short && a != last
  let s := List.replicate width short
  let l := inner ++ List.replicate width last
  have hs : s.length = width := List.length_replicate
  have hl : l.length = (pieces+1)*width := by
    simp [l, hlen, Nat.succ_mul]
  have hd : s.length ∣ l.length := by
    rw [hs, hl]
    exact dvd_mul_left _ _
  have hshort : s.filter keep = [] := by simp [s, keep]
  have hinner : inner.filter keep = inner := by
    apply List.filter_eq_self.mpr
    intro a ha
    rcases hlabels a ha with ⟨hf, hs, hl⟩
    simp [keep, hf, hs, hl]
  change (List.replicate width first ++ faro s l).filter keep = inner
  have h := (faro_filter s l (by rw [hs]; exact hw) (by rw [hl]; exact Nat.mul_pos (by omega) hw) (Or.inl hd) keep).2 hshort
  rw [List.filter_append, h]
  simp [keep, l, List.filter_append, hinner]

private theorem weave_prefix (ratio : ℕ) (shortFirst : Bool) (card : ℕ)
    (short piece long : List ℕ) (hp : piece.length = ratio) :
    weaveSequential ratio shortFirst (card :: short) (piece ++ long) =
      (if shortFirst then card :: piece else piece ++ [card]) ++
        weaveSequential ratio shortFirst short long := by
  rw [weaveSequential]
  rw [← hp, List.take_append_length, List.drop_append_length, hp]
  cases shortFirst <;> simp [List.append_assoc]

private theorem weaveSequential_append_aligned (ratio : ℕ) (shortFirst : Bool)
    (short₁ short₂ long₁ long₂ : List ℕ) (h : long₁.length = short₁.length * ratio) :
    weaveSequential ratio shortFirst (short₁ ++ short₂) (long₁ ++ long₂) =
      weaveSequential ratio shortFirst short₁ long₁ ++
        weaveSequential ratio shortFirst short₂ long₂ := by
  induction short₁ generalizing long₁ with
  | nil =>
    have he : long₁ = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst long₁
    rfl
  | cons a short₁ ih =>
    have hlen : long₁.length = short₁.length * ratio + ratio := by
      simpa only [List.length_cons, Nat.succ_mul] using h
    let chunk := long₁.take ratio
    let rest := long₁.drop ratio
    have hc : chunk.length = ratio := List.length_take_of_le (by omega)
    have hr : rest.length = short₁.length * ratio := by
      rw [List.length_drop, hlen]
      omega
    have hs : chunk ++ rest = long₁ := List.take_append_drop _ _
    rw [← hs]
    simp only [List.cons_append, List.append_assoc]
    rw [weave_prefix _ _ _ _ _ _ hc, weave_prefix _ _ _ _ _ _ hc, ih _ hr, List.append_assoc]

private theorem faro_short_first_of_ratio {short long : List ℕ} {ratio : ℕ}
    (hs : 0 < short.length) (hr : 0 < ratio)
    (hlen : long.length = short.length * ratio) :
    faro short long = weaveSequential ratio true short long := by
  have hle : short.length ≤ long.length := by
    rw [hlen]
    exact Nat.le_mul_of_pos_right _ hr
  have hd : long.length / short.length = ratio := by
    rw [hlen, Nat.mul_comm, Nat.mul_div_cancel _ hs]
  simp only [← faroSequential_eq, faroSequential, if_pos hle, hd]

private theorem faro_long_first_of_ratio {short long : List ℕ} {ratio : ℕ}
    (hs : 0 < short.length) (hr : 1 < ratio)
    (hlen : long.length = short.length * ratio) :
    faro long short = weaveSequential ratio false short long := by
  have hlt : short.length < long.length := by
    rw [hlen]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hr hs
  have hd : long.length / short.length = ratio := by
    rw [hlen, Nat.mul_comm, Nat.mul_div_cancel _ hs]
  simp only [← faroSequential_eq, faroSequential, if_neg (Nat.not_le_of_lt hlt), hd]

/-- A cut between complete shuffle groups distributes over concatenation
when the two pieces retain the same ratio and operand order. -/
theorem faro_append_aligned {ratio : ℕ} (hr : 0 < ratio)
    {short₁ short₂ long₁ long₂ : List ℕ}
    (hs₁ : 0 < short₁.length) (hs₂ : 0 < short₂.length)
    (h₁ : long₁.length = short₁.length * ratio)
    (h₂ : long₂.length = short₂.length * ratio) :
    faro (short₁ ++ short₂) (long₁ ++ long₂) = faro short₁ long₁ ++ faro short₂ long₂ ∧
      (1 < ratio →
        faro (long₁ ++ long₂) (short₁ ++ short₂) = faro long₁ short₁ ++ faro long₂ short₂) := by
  have hshort : 0 < (short₁ ++ short₂).length := by
    rw [List.length_append]
    omega
  have hsum : (long₁ ++ long₂).length = (short₁ ++ short₂).length * ratio := by
    simp only [List.length_append, h₁, h₂, Nat.add_mul]
  constructor
  · rw [faro_short_first_of_ratio hshort hr hsum, faro_short_first_of_ratio hs₁ hr h₁,
      faro_short_first_of_ratio hs₂ hr h₂]
    exact weaveSequential_append_aligned ratio true _ _ _ _ h₁
  · intro hr'
    rw [faro_long_first_of_ratio hshort hr' hsum, faro_long_first_of_ratio hs₁ hr' h₁,
      faro_long_first_of_ratio hs₂ hr' h₂]
    exact weaveSequential_append_aligned ratio false _ _ _ _ h₁

/-- Each slice at an aligned cut is the shuffle of its input slices,
and contains exactly their labels with multiplicity. -/
theorem faro_aligned_cut_slices {ratio k : ℕ} (hr : 0 < ratio)
    (shortFirst : Bool) (horder : shortFirst = false → 1 < ratio)
    {short long : List ℕ} (hk : 0 < k) (hk' : k < short.length)
    (hlen : long.length = short.length * ratio) :
    let join (s l : List ℕ) := if shortFirst then faro s l else faro l s
    let output := join short long
    output.take (k*(ratio+1)) = join (short.take k) (long.take (k*ratio)) ∧
      output.drop (k*(ratio+1)) = join (short.drop k) (long.drop (k*ratio)) ∧
      (output.take (k*(ratio+1))).Perm (short.take k ++ long.take (k*ratio)) ∧
      (output.drop (k*(ratio+1))).Perm (short.drop k ++ long.drop (k*ratio)) := by
  let join (s l : List ℕ) := if shortFirst then faro s l else faro l s
  let s₁ := short.take k
  let s₂ := short.drop k
  let l₁ := long.take (k*ratio)
  let l₂ := long.drop (k*ratio)
  have hs₁ : s₁.length = k := List.length_take_of_le hk'.le
  have hs₂ : s₂.length = short.length-k := List.length_drop
  have hbound : k*ratio ≤ long.length := by
    rw [hlen]
    exact Nat.mul_le_mul_right ratio hk'.le
  have hl₁ : l₁.length = s₁.length*ratio := by
    rw [List.length_take_of_le hbound, hs₁]
  have hl₂ : l₂.length = s₂.length*ratio := by
    rw [List.length_drop, hlen, hs₂, Nat.sub_mul]
  have hfirst : 0 < s₁.length := hs₁ ▸ hk
  have hsecond : 0 < s₂.length := by omega
  have perm (s l : List ℕ) (hp : 0 < s.length) (hlen : l.length = s.length*ratio) :
      (join s l).Perm (s ++ l) := by
    have hl : 0 < l.length := hlen ▸ Nat.mul_pos hp hr
    have hd : s.length ∣ l.length := hlen ▸ dvd_mul_right s.length ratio
    cases shortFirst
    · exact (faro_perm l s hl hp (Or.inr hd)).trans List.perm_append_comm
    · exact faro_perm s l hp hl (Or.inl hd)
  have hp₁ := perm s₁ l₁ hfirst hl₁
  have hp₂ := perm s₂ l₂ hsecond hl₂
  have happ : join short long = join s₁ l₁ ++ join s₂ l₂ := by
    have h : join (s₁ ++ s₂) (l₁ ++ l₂) = join s₁ l₁ ++ join s₂ l₂ := by
      have he := faro_append_aligned hr hfirst hsecond hl₁ hl₂
      cases shortFirst
      · exact he.2 (horder rfl)
      · exact he.1
    simpa only [s₁, s₂, l₁, l₂, List.take_append_drop] using h
  have hcut : (join s₁ l₁).length = k*(ratio+1) := by
    rw [hp₁.length_eq, List.length_append, hl₁, hs₁, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  change (join short long).take (k*(ratio+1)) = join s₁ l₁ ∧
    (join short long).drop (k*(ratio+1)) = join s₂ l₂ ∧
    ((join short long).take (k*(ratio+1))).Perm (s₁ ++ l₁) ∧
    ((join short long).drop (k*(ratio+1))).Perm (s₂ ++ l₂)
  rw [happ, ← hcut, List.take_append_length, List.drop_append_length]
  exact ⟨rfl, rfl, hp₁, hp₂⟩

theorem faro_aligned_cut_disjoint {ratio k : ℕ} (hr : 0 < ratio)
    (shortFirst : Bool) (horder : shortFirst = false → 1 < ratio)
    {short long : List ℕ} (hk : 0 < k) (hk' : k < short.length)
    (hlen : long.length = short.length * ratio) :
    let output := if shortFirst then faro short long else faro long short
    (output.take (k*(ratio+1))).Disjoint (output.drop (k*(ratio+1))) ↔
      (short.take k ++ long.take (k*ratio)).Disjoint
        (short.drop k ++ long.drop (k*ratio)) := by
  obtain ⟨_, _, hp₁, hp₂⟩ := faro_aligned_cut_slices hr shortFirst horder hk hk' hlen
  dsimp only
  rw [hp₁.disjoint_left, hp₂.disjoint_right]

private theorem weaveSequential_inputs (ratio : ℕ) (shortFirst : Bool)
    {short long short' long' : List ℕ} (hs : short.length = short'.length)
    (hl : long.length = short.length * ratio) (hl' : long'.length = short'.length * ratio)
    (he : weaveSequential ratio shortFirst short long =
      weaveSequential ratio shortFirst short' long') :
    short = short' ∧ long = long' := by
  induction short generalizing short' long long' with
  | nil =>
    have hs' : short' = [] := List.length_eq_zero_iff.mp (by simpa using hs.symm)
    subst short'
    exact ⟨rfl, (List.length_eq_zero_iff.mp (by simpa using hl)).trans
      (List.length_eq_zero_iff.mp (by simpa using hl')).symm⟩
  | cons a short ih =>
    cases short' with
    | nil => simp at hs
    | cons a' short' =>
      have ht : short.length = short'.length := by simpa using hs
      have hlen : long.length = short.length * ratio + ratio := by
        simpa only [List.length_cons, Nat.succ_mul] using hl
      have hlen' : long'.length = short'.length * ratio + ratio := by
        simpa only [List.length_cons, Nat.succ_mul] using hl'
      have htake : (long.take ratio).length = ratio := List.length_take_of_le (by omega)
      have htake' : (long'.take ratio).length = ratio := List.length_take_of_le (by omega)
      have hdrop : (long.drop ratio).length = short.length * ratio := by
        rw [List.length_drop, hlen]
        omega
      have hdrop' : (long'.drop ratio).length = short'.length * ratio := by
        rw [List.length_drop, hlen']
        omega
      have hsplit := List.take_append_drop ratio long
      have hsplit' := List.take_append_drop ratio long'
      rw [← hsplit, ← hsplit', weave_prefix _ _ _ _ _ _ htake,
        weave_prefix _ _ _ _ _ _ htake'] at he
      have hprefixLen :
          (if shortFirst then a :: long.take ratio else long.take ratio ++ [a]).length =
            (if shortFirst then a' :: long'.take ratio else long'.take ratio ++ [a']).length := by
        cases shortFirst <;> simp [htake, htake']
      obtain ⟨hprefix, htail⟩ := List.append_inj he hprefixLen
      obtain ⟨hc, hchunk⟩ : a = a' ∧ long.take ratio = long'.take ratio := by
        cases shortFirst with
        | false =>
          simp only [Bool.false_eq_true, if_false] at hprefix
          obtain ⟨hchunk, hcard⟩ := List.append_inj hprefix (htake.trans htake'.symm)
          exact ⟨List.singleton_inj.mp hcard, hchunk⟩
        | true => exact List.cons.inj hprefix
      obtain ⟨hst, hlt⟩ := ih ht hdrop hdrop' htail
      exact ⟨by rw [hc, hst], hsplit.symm.trans ((congrArg₂ (· ++ ·) hchunk hlt).trans hsplit')⟩

/-- At fixed positive divisible lengths, the shuffle determines both inputs. -/
theorem faro_eq_inputs {left right left' right' : List ℕ}
    (hl : 0 < left.length) (hr : 0 < right.length)
    (hle : left.length = left'.length) (hre : right.length = right'.length)
    (hd : left.length ∣ right.length ∨ right.length ∣ left.length)
    (he : faro left right = faro left' right') : left = left' ∧ right = right' := by
  rw [← faroSequential_eq, ← faroSequential_eq] at he
  by_cases h : left.length ≤ right.length
  · have hd' : left.length ∣ right.length := by
      rcases hd with hd | hd
      · exact hd
      · rw [le_antisymm h (Nat.le_of_dvd hl hd)]
    have hlen := (Nat.mul_div_cancel' hd').symm
    have hlen' : right'.length = left'.length * (right.length / left.length) := by
      rwa [← hle, ← hre]
    simp only [faroSequential, if_pos h, ← hle, ← hre] at he
    exact weaveSequential_inputs _ true hle hlen hlen' he
  · have hd' : right.length ∣ left.length := hd.resolve_left (fun hd => h (Nat.le_of_dvd hr hd))
    have hlen := (Nat.mul_div_cancel' hd').symm
    have hlen' : left'.length = right'.length * (left.length / right.length) := by
      rwa [← hle, ← hre]
    simp only [faroSequential, if_neg h, ← hle, ← hre] at he
    exact (weaveSequential_inputs _ false hre hlen hlen' he).symm

private theorem weave_twice_prefix (ratio : ℕ) (shortFirst : Bool) (a b : ℕ)
    (outer inner piece long : List ℕ) (hp : piece.length = ratio) :
    weaveSequential (ratio+1) shortFirst (a :: outer)
        (weaveSequential ratio shortFirst (b :: inner) (piece ++ long)) =
      (if shortFirst then a :: b :: piece else piece ++ [b, a]) ++
        weaveSequential (ratio+1) shortFirst outer
          (weaveSequential ratio shortFirst inner long) := by
  rw [weave_prefix _ _ _ _ _ _ hp]
  rw [weave_prefix _ _ _ _ _ _ (by cases shortFirst <;> simp [hp])]
  cases shortFirst <;> simp [List.append_assoc]

private theorem weave_rotate_twice (ratio pieces a b : ℕ)
    (first inner last : List ℕ) (hf : first.length = ratio)
    (hi : inner.length = pieces * ratio) (hl : last.length = ratio) :
    first ++ weaveSequential (ratio+1) true (List.replicate (pieces+1) a)
        (weaveSequential ratio true (List.replicate (pieces+1) b) (inner ++ last)) =
      weaveSequential (ratio+1) false (List.replicate (pieces+1) b)
        (weaveSequential ratio false (List.replicate (pieces+1) a) (first ++ inner)) ++ last := by
  induction pieces generalizing first inner with
  | zero =>
    have he : inner = [] := List.length_eq_zero_iff.mp (by simpa using hi)
    subst inner
    simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.append_nil]
    have he_last : last = last ++ [] := (List.append_nil last).symm
    have he_first : first = first ++ [] := (List.append_nil first).symm
    conv_lhs => rw [he_last, weave_twice_prefix _ _ _ _ _ _ _ _ hl]
    conv_rhs => rw [he_first, weave_twice_prefix _ _ _ _ _ _ _ _ hf]
    simp [weaveSequential, List.append_assoc]
  | succ pieces ih =>
    let chunk := inner.take ratio
    let rest := inner.drop ratio
    have hle : ratio ≤ inner.length := by
      rw [hi, Nat.succ_mul]
      omega
    have hc : chunk.length = ratio := List.length_take_of_le hle
    have hr : rest.length = pieces * ratio := by
      rw [List.length_drop, hi, Nat.succ_mul]
      omega
    have hsplit : chunk ++ rest = inner := List.take_append_drop _ _
    have htail := ih chunk rest hc hr
    rw [hsplit] at htail
    have hinput : inner ++ last = chunk ++ (rest ++ last) := by
      rw [← List.append_assoc, hsplit]
    simp only [List.replicate_succ (n := pieces+1)]
    rw [hinput, weave_twice_prefix _ _ _ _ _ _ _ _ hc,
      weave_twice_prefix _ _ _ _ _ _ _ _ hf]
    simpa only [if_true, Bool.false_eq_true, if_false, List.cons_append, List.append_assoc, List.nil_append]
      using congrArg (fun tail => first ++ a :: b :: tail) htail

/-- Rotating through two nested shuffles also exchanges their singleton inputs. -/
theorem faro_rotate_nested (pieces first a b last : ℕ) (hp : 0 < pieces)
    (inner : List ℕ) (hlen : inner.length = pieces * (pieces+1)) :
    List.replicate (pieces+1) first ++
      faro (List.replicate (pieces+1) a)
        (faro (List.replicate (pieces+1) b) (inner ++ List.replicate (pieces+1) last)) =
      faro (faro (List.replicate (pieces+1) first ++ inner) (List.replicate (pieces+1) a))
        (List.replicate (pieces+1) b) ++ List.replicate (pieces+1) last := by
  let width := pieces+1
  let fst := List.replicate width first
  let sa := List.replicate width a
  let sb := List.replicate width b
  let lst := List.replicate width last
  have hw : 0 < width := by omega
  have hf : fst.length = width := List.length_replicate
  have ha : sa.length = width := List.length_replicate
  have hb : sb.length = width := List.length_replicate
  have hl : lst.length = width := List.length_replicate
  have hi : inner.length + width = width * width := by
    rw [hlen]
    exact (Nat.succ_mul pieces width).symm
  have hL : (inner ++ lst).length = width * width := by
    rw [List.length_append, hl, hi]
  have hR : (fst ++ inner).length = width * width := by
    rw [List.length_append, hf, Nat.add_comm, hi]
  have hshort : width < width * width := by
    rw [← hi, hlen]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos hp hw)
  have hinnerL : (faro sb (inner ++ lst)).length = (width+1)*width := by
    have h := (faro_perm sb (inner ++ lst) (by omega) (by omega)
      (Or.inl (by rw [hb, hL]; exact dvd_mul_left _ _))).length_eq
    simpa only [List.length_append, hb, hL, Nat.add_mul, Nat.one_mul, Nat.add_comm] using h
  have hinnerR : (faro (fst ++ inner) sa).length = (width+1)*width := by
    have h := (faro_perm (fst ++ inner) sa (by omega) (by omega)
      (Or.inr (by rw [ha, hR]; exact dvd_mul_left _ _))).length_eq
    simpa only [List.length_append, ha, hR, Nat.add_mul, Nat.one_mul] using h
  have houter : width < (width+1)*width := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hd : width * width / width = width := Nat.mul_div_cancel _ hw
  have hd' : (width+1)*width / width = width+1 := Nat.mul_div_cancel _ hw
  change fst ++ faro sa (faro sb (inner ++ lst)) =
    faro (faro (fst ++ inner) sa) sb ++ lst
  rw [← faroSequential_eq sa _, ← faroSequential_eq _ sb]
  simp only [faroSequential, ha, hb, hinnerL, hinnerR, if_pos houter.le,
    if_neg (Nat.not_le_of_lt houter), hd']
  rw [← faroSequential_eq sb (inner ++ lst), ← faroSequential_eq (fst ++ inner) sa]
  simp only [faroSequential, ha, hb, hL, hR, if_pos hshort.le,
    if_neg (Nat.not_le_of_lt hshort), hd]
  exact weave_rotate_twice width pieces a b fst inner lst hf hlen hl

def canonicalFrom (seen : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: rest =>
    let i := seen.idxOf a
    let next := if i = seen.length then seen ++ [a] else seen
    i :: canonicalFrom next rest

private def finalLabels (seen word : List ℕ) : List ℕ :=
  List.eraseDupsBy.loop (· == ·) word seen.reverse

private theorem finalLabels_cons (seen rest : List ℕ) (a : ℕ) :
    finalLabels seen (a :: rest) =
      finalLabels (if a ∈ seen then seen else seen ++ [a]) rest := by
  by_cases h : a ∈ seen <;>
    simp [finalLabels, List.eraseDupsBy.loop, List.any_beq, List.reverse_append, h]

private theorem seen_prefix_finalLabels (seen word : List ℕ) :
    seen <+: finalLabels seen word := by
  induction word generalizing seen with
  | nil => simp [finalLabels, List.eraseDupsBy.loop]
  | cons a rest ih =>
    rw [finalLabels_cons]
    by_cases h : a ∈ seen
    · simpa only [if_pos h] using ih seen
    · rw [if_neg h]
      exact (show seen <+: seen ++ [a] from ⟨[a], rfl⟩).trans (ih (seen ++ [a]))

private theorem canonicalFrom_eq (seen word : List ℕ) :
    canonicalFrom seen word = word.map (finalLabels seen word).idxOf := by
  induction word generalizing seen with
  | nil => rfl
  | cons a rest ih =>
    rw [finalLabels_cons]
    simp only [canonicalFrom, List.map_cons, List.idxOf_eq_length_iff]
    by_cases h : a ∈ seen
    · simp only [h, not_true_eq_false, if_true, if_false, ih]
      obtain ⟨extra, he⟩ := seen_prefix_finalLabels seen rest
      rw [← he, List.idxOf_append_of_mem h]
    · simp only [h, not_false_eq_true, if_true, if_false, ih]
      obtain ⟨extra, he⟩ := seen_prefix_finalLabels (seen ++ [a]) rest
      rw [← he, List.idxOf_append_of_mem (show a ∈ seen ++ [a] by simp),
        List.idxOf_append_of_notMem h, List.idxOf_eq_length h]
      simp

def canonicalSequential (word : List ℕ) : List ℕ := canonicalFrom [] word

theorem canonicalSequential_eq (word : List ℕ) :
    canonicalSequential word = canonical word :=
  canonicalFrom_eq [] word

private theorem canonicalFrom_append (seen pre suffix : List ℕ) :
    canonicalFrom seen (pre ++ suffix) =
      canonicalFrom seen pre ++ canonicalFrom (finalLabels seen pre) suffix := by
  induction pre generalizing seen with
  | nil => simp [canonicalFrom, finalLabels, List.eraseDupsBy.loop]
  | cons a tail ih =>
    rw [List.cons_append, canonicalFrom, canonicalFrom, List.cons_append, finalLabels_cons]
    simp only [List.idxOf_eq_length_iff, ite_not, ih]

/-- Normalizing two words with a common prefix compares the next labels
by their ranks among the labels already seen in that prefix. -/
theorem canonicalSequential_lex_at_difference (pre suffix nextSuffix : List ℕ)
    {a b : ℕ} (ordered : pre.eraseDups.idxOf a < pre.eraseDups.idxOf b) :
    List.Lex (· < ·) (canonicalSequential (pre ++ a :: suffix))
      (canonicalSequential (pre ++ b :: nextSuffix)) := by
  simp only [canonicalSequential, canonicalFrom_append]
  apply List.Lex.append_left
  exact List.Lex.rel ordered

/-- In an already canonical word, a label equals its first-appearance
index relative to the preceding word, with the next index for a fresh label. -/
theorem canonical_next_eq_prefix_idxOf (pre suffix : List ℕ) (a : ℕ)
    (fixed : canonical (pre ++ a :: suffix) = pre ++ a :: suffix) :
    pre.eraseDups.idxOf a = a := by
  rw [← canonicalSequential_eq, canonicalSequential, canonicalFrom_append] at fixed
  have lengths : (canonicalFrom [] pre).length = pre.length := by
    rw [canonicalFrom_eq, List.length_map]
  have tails := List.append_inj_right fixed lengths
  change pre.eraseDups.idxOf a :: _ = a :: suffix at tails
  exact (List.cons.inj tails).1

private theorem finalLabels_filter (keep : ℕ → Bool) (seen word : List ℕ) :
    (finalLabels seen word).filter keep = finalLabels (seen.filter keep) (word.filter keep) := by
  induction word generalizing seen with
  | nil => simp [finalLabels, List.eraseDupsBy.loop]
  | cons a rest ih =>
    rw [finalLabels_cons, ih]
    by_cases hk : keep a = true
    · simp only [List.filter_cons, hk, if_true, finalLabels_cons]
      simp only [List.mem_filter, hk, and_true]
      split <;> simp [List.filter_append, hk]
    · rw [List.filter_cons, if_neg hk]
      congr 1
      split <;> simp [List.filter_append, hk]

theorem eraseDups_filter_labels (keep : ℕ → Bool) (word : List ℕ) :
    word.eraseDups.filter keep = (word.filter keep).eraseDups :=
  finalLabels_filter keep [] word

def joinPatternsSequential (leftCount rightCount : ℕ) (left right : List ℕ) : List (List ℕ) :=
  let shifted := right.map (· + leftCount)
  if leftCount ∣ rightCount ∨ rightCount ∣ leftCount then
    [left ++ shifted, canonicalSequential (faroSequential left shifted)]
  else [left ++ shifted]

theorem joinPatternsSequential_eq (i j : ℕ) (left right : List ℕ) :
    joinPatternsSequential i j left right = joinPatterns i j left right := by
  simp only [joinPatternsSequential, joinPatterns, faroSequential_eq, canonicalSequential_eq]

end A394819
