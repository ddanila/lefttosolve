import OMAReductions.R_oeis_a350072_R1

/-!
Prime-factor closure certificate for the squarefree case of A350072.
The first chain 5 → 29 → 61 is due to Donald Frederick (@neurofoo),
https://github.com/lefttosolve2/open-math-agents/pull/262672/files.
Each edge uses a prime divisor of p²+p+1 and its immediate predecessor.
-/
namespace SupportFloor
open Finset OMA.S_oeis_a350072 OMA.R_oeis_a350072_R1

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private lemma edge86137 : nextPrime 86137 = 86143 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge293 : nextPrime 293 = 307 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge17 : nextPrime 17 = 19 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge11 : nextPrime 11 = 13 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge29 : nextPrime 29 = 31 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge5 : nextPrime 5 = 7 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge1721 : nextPrime 1721 = 1723 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge31 : nextPrime 31 = 37 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge3539 : nextPrime 3539 = 3541 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge5107 : nextPrime 5107 = 5113 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge6659 : nextPrime 6659 = 6661 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge8009 : nextPrime 8009 = 8011 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge10301 : nextPrime 10301 = 10303 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge113 : nextPrime 113 = 127 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge17291 : nextPrime 17291 = 17293 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge28051 : nextPrime 28051 = 28057 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge30097 : nextPrime 30097 = 30103 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge71 : nextPrime 71 = 73 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge41 : nextPrime 41 = 43 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge59 : nextPrime 59 = 61 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge107 : nextPrime 107 = 109 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge69857 : nextPrime 69857 = 69859 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge147047 : nextPrime 147047 = 147073 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge89 : nextPrime 89 = 97 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge367 : nextPrime 367 = 373 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge541 : nextPrime 541 = 547 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge157 : nextPrime 157 = 163 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge199 : nextPrime 199 = 211 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge2753 : nextPrime 2753 = 2767 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge458993 : nextPrime 458993 = 459007 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge492083 : nextPrime 492083 = 492103 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge479 : nextPrime 479 = 487 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge552791 : nextPrime 552791 = 552793 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge579881 : nextPrime 579881 = 579883 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x
  norm_num

private lemma edge598261 : nextPrime 598261 = 598303 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge151 : nextPrime 151 = 157 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

private lemma edge684751 : nextPrime 684751 = 684757 := by
  refine next_value (by decide) (by norm_num) ?_
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  interval_cases x <;> norm_num

section
variable {S : Finset ℕ}
    (facts : ∀ p ∈ S, p.Prime ∧ p%6=5)
    (closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q)
include facts closed

private lemma ban {p u q : ℕ} (d : q ∣ p^2+p+1) (hu : u.Prime)
      (hq : q.Prime) (huq : nextPrime u = q) (absent : u ∉ S) : p ∉ S := by
    intro hp
    obtain ⟨v,hv,eq⟩ := closed p hp q hq d
    have h := successor_injective hu (facts v hv).1 (huq.trans eq.symm)
    exact absent (h.symm ▸ hv)
omit closed in
private lemma wrong {u : ℕ} (h : u%6 ≠ 5) : u ∉ S := fun hu => h (facts u hu).2
private lemma no293 : 293 ∉ S :=
    ban facts closed (u := 86137) (q := 86143) (by decide) (by norm_num) (by norm_num)
      edge86137 (wrong facts (by decide))

private lemma no17 : 17 ∉ S :=
    ban facts closed (u := 293) (q := 307) (by decide) (by norm_num) (by norm_num)
      edge293 (no293 facts closed)

private lemma no11 : 11 ∉ S :=
    ban facts closed (u := 17) (q := 19) (by decide) (by norm_num) (by norm_num)
      edge17 (no17 facts closed)

private lemma no29 : 29 ∉ S :=
    ban facts closed (u := 11) (q := 13) (by decide) (by norm_num) (by norm_num)
      edge11 (no11 facts closed)

private lemma no5 : 5 ∉ S :=
    ban facts closed (u := 29) (q := 31) (by decide) (by norm_num) (by norm_num)
      edge29 (no29 facts closed)

private lemma no23 : 23 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no1721 : 1721 ∉ S :=
    ban facts closed (u := 17) (q := 19) (by decide) (by norm_num) (by norm_num)
      edge17 (no17 facts closed)

private lemma no41 : 41 ∉ S :=
    ban facts closed (u := 1721) (q := 1723) (by decide) (by norm_num) (by norm_num)
      edge1721 (no1721 facts closed)

private lemma no47 : 47 ∉ S :=
    ban facts closed (u := 31) (q := 37) (by decide) (by norm_num) (by norm_num)
      edge31 (wrong facts (by decide))

private lemma no53 : 53 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no3539 : 3539 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no59 : 59 ∉ S :=
    ban facts closed (u := 3539) (q := 3541) (by decide) (by norm_num) (by norm_num)
      edge3539 (no3539 facts closed)

private lemma no71 : 71 ∉ S :=
    ban facts closed (u := 5107) (q := 5113) (by decide) (by norm_num) (by norm_num)
      edge5107 (wrong facts (by decide))

private lemma no83 : 83 ∉ S :=
    ban facts closed (u := 17) (q := 19) (by decide) (by norm_num) (by norm_num)
      edge17 (no17 facts closed)

private lemma no6659 : 6659 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no8009 : 8009 ∉ S :=
    ban facts closed (u := 6659) (q := 6661) (by decide) (by norm_num) (by norm_num)
      edge6659 (no6659 facts closed)

private lemma no89 : 89 ∉ S :=
    ban facts closed (u := 8009) (q := 8011) (by decide) (by norm_num) (by norm_num)
      edge8009 (no8009 facts closed)

private lemma no10301 : 10301 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no101 : 101 ∉ S :=
    ban facts closed (u := 10301) (q := 10303) (by decide) (by norm_num) (by norm_num)
      edge10301 (no10301 facts closed)

private lemma no107 : 107 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no113 : 113 ∉ S :=
    ban facts closed (u := 11) (q := 13) (by decide) (by norm_num) (by norm_num)
      edge11 (no11 facts closed)

private lemma no17291 : 17291 ∉ S :=
    ban facts closed (u := 113) (q := 127) (by decide) (by norm_num) (by norm_num)
      edge113 (no113 facts closed)

private lemma no131 : 131 ∉ S :=
    ban facts closed (u := 17291) (q := 17293) (by decide) (by norm_num) (by norm_num)
      edge17291 (no17291 facts closed)

private lemma no137 : 137 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no149 : 149 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no167 : 167 ∉ S :=
    ban facts closed (u := 28051) (q := 28057) (by decide) (by norm_num) (by norm_num)
      edge28051 (wrong facts (by decide))

private lemma no173 : 173 ∉ S :=
    ban facts closed (u := 30097) (q := 30103) (by decide) (by norm_num) (by norm_num)
      edge30097 (wrong facts (by decide))

private lemma no179 : 179 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no191 : 191 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no197 : 197 ∉ S :=
    ban facts closed (u := 17) (q := 19) (by decide) (by norm_num) (by norm_num)
      edge17 (no17 facts closed)

private lemma no227 : 227 ∉ S :=
    ban facts closed (u := 71) (q := 73) (by decide) (by norm_num) (by norm_num)
      edge71 (no71 facts closed)

private lemma no233 : 233 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no239 : 239 ∉ S :=
    ban facts closed (u := 17) (q := 19) (by decide) (by norm_num) (by norm_num)
      edge17 (no17 facts closed)

private lemma no251 : 251 ∉ S :=
    ban facts closed (u := 41) (q := 43) (by decide) (by norm_num) (by norm_num)
      edge41 (no41 facts closed)

private lemma no257 : 257 ∉ S :=
    ban facts closed (u := 59) (q := 61) (by decide) (by norm_num) (by norm_num)
      edge59 (no59 facts closed)

private lemma no263 : 263 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no269 : 269 ∉ S :=
    ban facts closed (u := 11) (q := 13) (by decide) (by norm_num) (by norm_num)
      edge11 (no11 facts closed)

private lemma no281 : 281 ∉ S :=
    ban facts closed (u := 107) (q := 109) (by decide) (by norm_num) (by norm_num)
      edge107 (no107 facts closed)

private lemma no311 : 311 ∉ S :=
    ban facts closed (u := 17) (q := 19) (by decide) (by norm_num) (by norm_num)
      edge17 (no17 facts closed)

private lemma no317 : 317 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no347 : 347 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no353 : 353 ∉ S :=
    ban facts closed (u := 17) (q := 19) (by decide) (by norm_num) (by norm_num)
      edge17 (no17 facts closed)

private lemma no359 : 359 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no69857 : 69857 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no147047 : 147047 ∉ S :=
    ban facts closed (u := 69857) (q := 69859) (by decide) (by norm_num) (by norm_num)
      edge69857 (no69857 facts closed)

private lemma no383 : 383 ∉ S :=
    ban facts closed (u := 147047) (q := 147073) (by decide) (by norm_num) (by norm_num)
      edge147047 (no147047 facts closed)

private lemma no389 : 389 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no401 : 401 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no419 : 419 ∉ S :=
    ban facts closed (u := 11) (q := 13) (by decide) (by norm_num) (by norm_num)
      edge11 (no11 facts closed)

private lemma no431 : 431 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no443 : 443 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no449 : 449 ∉ S :=
    ban facts closed (u := 89) (q := 97) (by decide) (by norm_num) (by norm_num)
      edge89 (no89 facts closed)

private lemma no461 : 461 ∉ S :=
    ban facts closed (u := 367) (q := 373) (by decide) (by norm_num) (by norm_num)
      edge367 (wrong facts (by decide))

private lemma no467 : 467 ∉ S :=
    ban facts closed (u := 17) (q := 19) (by decide) (by norm_num) (by norm_num)
      edge17 (no17 facts closed)

private lemma no479 : 479 ∉ S :=
    ban facts closed (u := 41) (q := 43) (by decide) (by norm_num) (by norm_num)
      edge41 (no41 facts closed)

private lemma no491 : 491 ∉ S :=
    ban facts closed (u := 31) (q := 37) (by decide) (by norm_num) (by norm_num)
      edge31 (wrong facts (by decide))

private lemma no503 : 503 ∉ S :=
    ban facts closed (u := 11) (q := 13) (by decide) (by norm_num) (by norm_num)
      edge11 (no11 facts closed)

private lemma no509 : 509 ∉ S :=
    ban facts closed (u := 41) (q := 43) (by decide) (by norm_num) (by norm_num)
      edge41 (no41 facts closed)

private lemma no521 : 521 ∉ S :=
    ban facts closed (u := 29) (q := 31) (by decide) (by norm_num) (by norm_num)
      edge29 (no29 facts closed)

private lemma no557 : 557 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no563 : 563 ∉ S :=
    ban facts closed (u := 29) (q := 31) (by decide) (by norm_num) (by norm_num)
      edge29 (no29 facts closed)

private lemma no569 : 569 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no587 : 587 ∉ S :=
    ban facts closed (u := 541) (q := 547) (by decide) (by norm_num) (by norm_num)
      edge541 (wrong facts (by decide))

private lemma no593 : 593 ∉ S :=
    ban facts closed (u := 157) (q := 163) (by decide) (by norm_num) (by norm_num)
      edge157 (wrong facts (by decide))

private lemma no599 : 599 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no617 : 617 ∉ S :=
    ban facts closed (u := 89) (q := 97) (by decide) (by norm_num) (by norm_num)
      edge89 (no89 facts closed)

private lemma no641 : 641 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no647 : 647 ∉ S :=
    ban facts closed (u := 199) (q := 211) (by decide) (by norm_num) (by norm_num)
      edge199 (wrong facts (by decide))

private lemma no653 : 653 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no659 : 659 ∉ S :=
    ban facts closed (u := 11) (q := 13) (by decide) (by norm_num) (by norm_num)
      edge11 (no11 facts closed)

private lemma no2753 : 2753 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no458993 : 458993 ∉ S :=
    ban facts closed (u := 2753) (q := 2767) (by decide) (by norm_num) (by norm_num)
      edge2753 (no2753 facts closed)

private lemma no677 : 677 ∉ S :=
    ban facts closed (u := 458993) (q := 459007) (by decide) (by norm_num) (by norm_num)
      edge458993 (no458993 facts closed)

private lemma no683 : 683 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no492083 : 492083 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no701 : 701 ∉ S :=
    ban facts closed (u := 492083) (q := 492103) (by decide) (by norm_num) (by norm_num)
      edge492083 (no492083 facts closed)

private lemma no719 : 719 ∉ S :=
    ban facts closed (u := 479) (q := 487) (by decide) (by norm_num) (by norm_num)
      edge479 (no479 facts closed)

private lemma no552791 : 552791 ∉ S :=
    ban facts closed (u := 157) (q := 163) (by decide) (by norm_num) (by norm_num)
      edge157 (wrong facts (by decide))

private lemma no743 : 743 ∉ S :=
    ban facts closed (u := 552791) (q := 552793) (by decide) (by norm_num) (by norm_num)
      edge552791 (no552791 facts closed)

private lemma no579881 : 579881 ∉ S :=
    ban facts closed (u := 11) (q := 13) (by decide) (by norm_num) (by norm_num)
      edge11 (no11 facts closed)

private lemma no761 : 761 ∉ S :=
    ban facts closed (u := 579881) (q := 579883) (by decide) (by norm_num) (by norm_num)
      edge579881 (no579881 facts closed)

private lemma no773 : 773 ∉ S :=
    ban facts closed (u := 598261) (q := 598303) (by decide) (by norm_num) (by norm_num)
      edge598261 (wrong facts (by decide))

private lemma no797 : 797 ∉ S :=
    ban facts closed (u := 151) (q := 157) (by decide) (by norm_num) (by norm_num)
      edge151 (wrong facts (by decide))

private lemma no809 : 809 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no821 : 821 ∉ S :=
    ban facts closed (u := 5) (q := 7) (by decide) (by norm_num) (by norm_num)
      edge5 (no5 facts closed)

private lemma no827 : 827 ∉ S :=
    ban facts closed (u := 684751) (q := 684757) (by decide) (by norm_num) (by norm_num)
      edge684751 (wrong facts (by decide))

end

theorem floor839 (S : Finset ℕ)
    (facts : ∀ p ∈ S, p.Prime ∧ p%6=5)
    (closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q) :
    ∀ p ∈ S, 839 ≤ p := by
  intro p hp
  by_contra! h
  obtain ⟨pr,mod⟩ := facts p hp
  obtain ⟨t, ht, he⟩ : ∃ t : ℕ, t ≤ 138 ∧ p = 6*t+5 := ⟨p/6, by omega, by omega⟩
  subst p
  interval_cases t
  · exact no5 facts closed hp
  · exact no11 facts closed hp
  · exact no17 facts closed hp
  · exact no23 facts closed hp
  · exact no29 facts closed hp
  · norm_num at pr
  · exact no41 facts closed hp
  · exact no47 facts closed hp
  · exact no53 facts closed hp
  · exact no59 facts closed hp
  · norm_num at pr
  · exact no71 facts closed hp
  · norm_num at pr
  · exact no83 facts closed hp
  · exact no89 facts closed hp
  · norm_num at pr
  · exact no101 facts closed hp
  · exact no107 facts closed hp
  · exact no113 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no131 facts closed hp
  · exact no137 facts closed hp
  · norm_num at pr
  · exact no149 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no167 facts closed hp
  · exact no173 facts closed hp
  · exact no179 facts closed hp
  · norm_num at pr
  · exact no191 facts closed hp
  · exact no197 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · exact no227 facts closed hp
  · exact no233 facts closed hp
  · exact no239 facts closed hp
  · norm_num at pr
  · exact no251 facts closed hp
  · exact no257 facts closed hp
  · exact no263 facts closed hp
  · exact no269 facts closed hp
  · norm_num at pr
  · exact no281 facts closed hp
  · norm_num at pr
  · exact no293 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no311 facts closed hp
  · exact no317 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · exact no347 facts closed hp
  · exact no353 facts closed hp
  · exact no359 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · exact no383 facts closed hp
  · exact no389 facts closed hp
  · norm_num at pr
  · exact no401 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no419 facts closed hp
  · norm_num at pr
  · exact no431 facts closed hp
  · norm_num at pr
  · exact no443 facts closed hp
  · exact no449 facts closed hp
  · norm_num at pr
  · exact no461 facts closed hp
  · exact no467 facts closed hp
  · norm_num at pr
  · exact no479 facts closed hp
  · norm_num at pr
  · exact no491 facts closed hp
  · norm_num at pr
  · exact no503 facts closed hp
  · exact no509 facts closed hp
  · norm_num at pr
  · exact no521 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · exact no557 facts closed hp
  · exact no563 facts closed hp
  · exact no569 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no587 facts closed hp
  · exact no593 facts closed hp
  · exact no599 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no617 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · exact no641 facts closed hp
  · exact no647 facts closed hp
  · exact no653 facts closed hp
  · exact no659 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no677 facts closed hp
  · exact no683 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no701 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no719 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · exact no743 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · exact no761 facts closed hp
  · norm_num at pr
  · exact no773 facts closed hp
  · norm_num at pr
  · norm_num at pr
  · norm_num at pr
  · exact no797 facts closed hp
  · norm_num at pr
  · exact no809 facts closed hp
  · norm_num at pr
  · exact no821 facts closed hp
  · exact no827 facts closed hp
  · norm_num at pr

theorem minimum (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (div : (∏ p ∈ S, (p^2+p+1)) ∣ (∏ p ∈ S, nextPrime p ^ 2)) :
    ∀ p ∈ S, 839 ≤ p := by
  have res := squarefree_residues S pr div
  refine floor839 S (fun p hp => ⟨pr p hp,res p hp⟩) ?_
  intro p hp r hr hd
  have h := (hd.trans (dvd_prod_of_mem (fun v => v^2+v+1) hp)).trans div
  obtain ⟨v,hv,dv⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
  exact ⟨v,hv,((Nat.prime_dvd_prime_iff_eq hr (next_spec v).2).mp
    (hr.dvd_of_dvd_pow dv)).symm⟩

end SupportFloor

#print axioms SupportFloor.minimum
