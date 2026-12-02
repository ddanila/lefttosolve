import CertificateReset
import PackedPrefix

namespace StreamReset

open DiagramPreimage DiagramPreimage.Replay LocalDigits PackedPrefix

private theorem zeroFields_ofFn (n : ℕ) :
    zeroFields n = Fields.ofFn n (fun i => ⟨if i.val = 0 then 1 else 0, by
      unfold digitWidth
      split <;> omega⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun tail : Fields digitWidth n => ((⟨if n = 0 then 1 else 0, by
      unfold digitWidth
      split <;> omega⟩ : Fin (digitWidth n)), tail)) ih

/-- Ten trailing zeros force the reset context, independently of
the earlier prefix. -/
theorem context_eq_zero (digits : ℕ → ℕ) (n : ℕ) (room : 10 ≤ n)
    (zeros : ∀ i < 10, digits (n - (i + 1)) = 0) :
    context digits n = zeroFields 10 := by
  rw [zeroFields_ofFn]
  unfold context
  congr 1
  funext i
  apply Fin.ext
  by_cases zero : i.val = 0
  · have last : digits (n - 1) = 0 := zeros 0 (by decide)
    have one := recentAge_append_chosen digits (n - 1) 0 last
    rw [show n - 1 + 1 = n by omega] at one
    have paired : HasLeftPartner digits n 0 (recentAge digits n 0) := by
      rw [one]
      refine ⟨by omega, ?_⟩
      rw [show n - 1 - (0 + 1) = n - (1 + 1) by omega]
      exact zeros 1 (by decide)
    have clear := (pending_false_iff digits n 0 (by omega)).mpr paired
    simp [field, packDigit, zero, one, clear]
  · have absent : recentAge digits n i.val = 0 := by
      rcases recentAge_spec digits n i.val with ⟨absent, _⟩ | ⟨copy, _⟩
      · exact absent
      · obtain ⟨positive, bounded, _, same⟩ := copy
        have within : recentAge digits n i.val - 1 < 10 := by
          have := i.isLt
          omega
        have atZero := zeros _ within
        rw [show recentAge digits n i.val - 1 + 1 = recentAge digits n i.val by omega] at atZero
        exact (zero (same.symm.trans atZero)).elim
    simp [field, packDigit, zero, absent, pending_absent digits n i.val absent]

theorem reset_word_of_stream (bytes : ByteArray) (accepted : check bytes = true)
    (digits : ℕ → ℕ) (legal : LeastCopy digits) (start : ℕ) (room : 10 ≤ start)
    (zeros : ∀ i < 10, digits (start - (i + 1)) = 0) (offset : ℕ) :
    ∃ word, word.length ≤ 25 ∧
      CertificateReset.follow word (context digits (start + offset)) = some (zeroFields 10) := by
  have checks := (leastCopy_iff_checksAt digits).mp legal
  exact CertificateReset.reset_word_of_check bytes accepted (fun i => context digits (start + i))
    (by simpa using context_eq_zero digits start room zeros)
    (fun i => ⟨⟨digits (start + i), (checks _).1⟩,
      move_eq_next digits (start + i) (fun j _ => checks j) (checks _)⟩) offset

end StreamReset
