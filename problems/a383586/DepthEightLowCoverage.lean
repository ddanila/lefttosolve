namespace OMA.S_oeis_a383586

def eightLowResidual : BitVec 22688 := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000020000000000200000000000000000000000000000000000000000200000000000000000008000000200000000000800000000000000200000000000000000000020000000000000000000020000200000000000000200000000000000000020000000000000008000008000000000000800000000000000000000000200000000000000000800000000000800000000000000200000200000000000000000000000000000000000000000800000000000000000020000200820020200000800000000020000000020000200800000000000800000000028020000000000000000000820000000000000808008000000200200000000000000000000200000000000000000008000000000008820000000000000000800000000000000000000020800000000008000000000200000000000000008000008000000008008000808800000800008800000000000000000200020220808008820800800000208000000020000028000008020008020008000000008200000000000208000000a00000000800008000000000020200800008020800020200000000800020000200000000200808008000020000000220200200800828000000008000000028000200000820800200000000200000200208a00200008000000008200000800000028000028808800000a08820028800828008800008000820808028008a00000800000200808800820800808200020a00020000000008228000a0802080000800020000022802800000800080082000080802000082000820080082800a002022000a20200082000888a200222aa2a200800a00000a028088a0000a20022800800a080880aa0a88a88a082280aaa080888a2800288a880a088a80022088aa22aa2022a202a88aa282a202a822aaa08aa2202082aa8888a2aaa008a888022228a88282a08aa0208a800a220a8a2282000080a2a2820280228000aaa802080aa2a8a08888a08a080a208a0820022822800880a222aa80a2aaa828a2aaa82828a02a8a228aa820828a8aa828a0a8a0a88a008aa20a0282a222a2a0222a8aaa80a0a2a200888a028a8aa28aaaa820aa80228aaaaa8aa8a88aaaa8a28aaaaa22aaaaaaa08aa82aa2a8a8aa08aa80a82a828aaaaa888aaaaaa88aaa2aaaaaaaaaaaa8a20a28aa8aaaaa82aaaaa000802aa0aaaa8aaaa8aaaa888aa0aaaa2aaaaaa2a8aaaaaaaaaaaaaaaaa8a0aaa20a82aaaaaaaaaaaaaaa8a202aaaaaaa2a2aaa0888a88a2aaaaaa8aaa802aaa8aaaaaaaaa2aaaaaaaaaaa2a2aaaaaa8aaaaaaaaaaaaaaaaaaabffff77ffffdfeffffffbfffffffffffffdfffff7fffefffffffffffffffffd7ffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffd77ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def eightLowCovered (n : ℕ) : Bool :=
  eightLowTarget0.getLsbD n || eightLowTarget1.getLsbD n || eightLowTarget2.getLsbD n ||
    eightLowResidual.getLsbD n ||
    (List.range' 2 6).any (fun k => decide (n % k = 0 ∧ 2876 < n / k))

theorem eightLowCovered_sound
    (first : ∀ n : ℕ, eightLowTarget0.getLsbD n = true → ¬ diameterAtMost n 8)
    (second : ∀ n : ℕ, eightLowTarget1.getLsbD n = true → ¬ diameterAtMost n 8)
    (third : ∀ n : ℕ, eightLowTarget2.getLsbD n = true → ¬ diameterAtMost n 8)
    (residual : ∀ n : ℕ, eightLowResidual.getLsbD n = true → ¬ diameterAtMost n 8)
    (n : ℕ) (base : ¬ ∃ k q : ℕ, 2 ≤ k ∧ 2876 < q ∧ k * q = n)
    (checked : eightLowCovered n = true) : ¬ diameterAtMost n 8 := by
  simp only [eightLowCovered, Bool.or_eq_true] at checked
  rcases checked with (((hit | hit) | hit) | hit) | scaled
  · exact first n hit
  · exact second n hit
  · exact third n hit
  · exact residual n hit
  · obtain ⟨k, member, test⟩ := List.any_eq_true.mp scaled
    obtain ⟨divisible, large⟩ := of_decide_eq_true test
    have exactTotal := Nat.mod_add_div n k
    rw [divisible, Nat.zero_add] at exactTotal
    exact (base ⟨k, n / k, (List.mem_range'_1.mp member).1, large, exactTotal⟩).elim

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCoverageSample : (List.range' 2877 256).all eightLowCovered = true := by
  decide +kernel

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered2877 : (List.range' 2877 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered3133 : (List.range' 3133 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered3389 : (List.range' 3389 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered3645 : (List.range' 3645 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered3901 : (List.range' 3901 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered4157 : (List.range' 4157 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered4413 : (List.range' 4413 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered4669 : (List.range' 4669 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered4925 : (List.range' 4925 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered5181 : (List.range' 5181 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered5437 : (List.range' 5437 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered5693 : (List.range' 5693 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered5949 : (List.range' 5949 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered6205 : (List.range' 6205 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered6461 : (List.range' 6461 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered6717 : (List.range' 6717 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered6973 : (List.range' 6973 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered7229 : (List.range' 7229 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered7485 : (List.range' 7485 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered7741 : (List.range' 7741 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered7997 : (List.range' 7997 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered8253 : (List.range' 8253 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered8509 : (List.range' 8509 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered8765 : (List.range' 8765 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered9021 : (List.range' 9021 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered9277 : (List.range' 9277 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered9533 : (List.range' 9533 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered9789 : (List.range' 9789 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered10045 : (List.range' 10045 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered10301 : (List.range' 10301 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered10557 : (List.range' 10557 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered10813 : (List.range' 10813 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered11069 : (List.range' 11069 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered11325 : (List.range' 11325 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered11581 : (List.range' 11581 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered11837 : (List.range' 11837 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered12093 : (List.range' 12093 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered12349 : (List.range' 12349 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered12605 : (List.range' 12605 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered12861 : (List.range' 12861 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered13117 : (List.range' 13117 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered13373 : (List.range' 13373 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered13629 : (List.range' 13629 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered13885 : (List.range' 13885 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered14141 : (List.range' 14141 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered14397 : (List.range' 14397 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered14653 : (List.range' 14653 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered14909 : (List.range' 14909 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered15165 : (List.range' 15165 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered15421 : (List.range' 15421 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered15677 : (List.range' 15677 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered15933 : (List.range' 15933 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered16189 : (List.range' 16189 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered16445 : (List.range' 16445 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered16701 : (List.range' 16701 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered16957 : (List.range' 16957 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered17213 : (List.range' 17213 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered17469 : (List.range' 17469 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered17725 : (List.range' 17725 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered17981 : (List.range' 17981 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered18237 : (List.range' 18237 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered18493 : (List.range' 18493 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered18749 : (List.range' 18749 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered19005 : (List.range' 19005 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered19261 : (List.range' 19261 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered19517 : (List.range' 19517 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered19773 : (List.range' 19773 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered20029 : (List.range' 20029 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered20285 : (List.range' 20285 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered20541 : (List.range' 20541 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered20797 : (List.range' 20797 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered21053 : (List.range' 21053 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered21309 : (List.range' 21309 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered21565 : (List.range' 21565 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered21821 : (List.range' 21821 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered22077 : (List.range' 22077 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered22333 : (List.range' 22333 256).all eightLowCovered = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCovered22589 : (List.range' 22589 99).all eightLowCovered = true := by
  decide +kernel

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private theorem appendCoverage (start left right : ℕ)
    (first : (List.range' start left).all eightLowCovered = true)
    (second : (List.range' (start + left) right).all eightLowCovered = true) :
    (List.range' start (left + right)).all eightLowCovered = true := by
  rw [← List.range'_append_1, List.all_append, first, second]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightLowCoverageAll : (List.range' 2877 19811).all eightLowCovered = true :=
  appendCoverage 2877 9728 10083 (appendCoverage 2877 4864 4864 (appendCoverage 2877 2304 2560 (appendCoverage 2877 1024 1280 (appendCoverage 2877 512 512 (appendCoverage 2877 256 256 (eightLowCovered2877) (eightLowCovered3133)) (appendCoverage 3389 256 256 (eightLowCovered3389) (eightLowCovered3645))) (appendCoverage 3901 512 768 (appendCoverage 3901 256 256 (eightLowCovered3901) (eightLowCovered4157)) (appendCoverage 4413 256 512 (eightLowCovered4413) (appendCoverage 4669 256 256 (eightLowCovered4669) (eightLowCovered4925))))) (appendCoverage 5181 1280 1280 (appendCoverage 5181 512 768 (appendCoverage 5181 256 256 (eightLowCovered5181) (eightLowCovered5437)) (appendCoverage 5693 256 512 (eightLowCovered5693) (appendCoverage 5949 256 256 (eightLowCovered5949) (eightLowCovered6205)))) (appendCoverage 6461 512 768 (appendCoverage 6461 256 256 (eightLowCovered6461) (eightLowCovered6717)) (appendCoverage 6973 256 512 (eightLowCovered6973) (appendCoverage 7229 256 256 (eightLowCovered7229) (eightLowCovered7485)))))) (appendCoverage 7741 2304 2560 (appendCoverage 7741 1024 1280 (appendCoverage 7741 512 512 (appendCoverage 7741 256 256 (eightLowCovered7741) (eightLowCovered7997)) (appendCoverage 8253 256 256 (eightLowCovered8253) (eightLowCovered8509))) (appendCoverage 8765 512 768 (appendCoverage 8765 256 256 (eightLowCovered8765) (eightLowCovered9021)) (appendCoverage 9277 256 512 (eightLowCovered9277) (appendCoverage 9533 256 256 (eightLowCovered9533) (eightLowCovered9789))))) (appendCoverage 10045 1280 1280 (appendCoverage 10045 512 768 (appendCoverage 10045 256 256 (eightLowCovered10045) (eightLowCovered10301)) (appendCoverage 10557 256 512 (eightLowCovered10557) (appendCoverage 10813 256 256 (eightLowCovered10813) (eightLowCovered11069)))) (appendCoverage 11325 512 768 (appendCoverage 11325 256 256 (eightLowCovered11325) (eightLowCovered11581)) (appendCoverage 11837 256 512 (eightLowCovered11837) (appendCoverage 12093 256 256 (eightLowCovered12093) (eightLowCovered12349))))))) (appendCoverage 12605 4864 5219 (appendCoverage 12605 2304 2560 (appendCoverage 12605 1024 1280 (appendCoverage 12605 512 512 (appendCoverage 12605 256 256 (eightLowCovered12605) (eightLowCovered12861)) (appendCoverage 13117 256 256 (eightLowCovered13117) (eightLowCovered13373))) (appendCoverage 13629 512 768 (appendCoverage 13629 256 256 (eightLowCovered13629) (eightLowCovered13885)) (appendCoverage 14141 256 512 (eightLowCovered14141) (appendCoverage 14397 256 256 (eightLowCovered14397) (eightLowCovered14653))))) (appendCoverage 14909 1280 1280 (appendCoverage 14909 512 768 (appendCoverage 14909 256 256 (eightLowCovered14909) (eightLowCovered15165)) (appendCoverage 15421 256 512 (eightLowCovered15421) (appendCoverage 15677 256 256 (eightLowCovered15677) (eightLowCovered15933)))) (appendCoverage 16189 512 768 (appendCoverage 16189 256 256 (eightLowCovered16189) (eightLowCovered16445)) (appendCoverage 16701 256 512 (eightLowCovered16701) (appendCoverage 16957 256 256 (eightLowCovered16957) (eightLowCovered17213)))))) (appendCoverage 17469 2560 2659 (appendCoverage 17469 1280 1280 (appendCoverage 17469 512 768 (appendCoverage 17469 256 256 (eightLowCovered17469) (eightLowCovered17725)) (appendCoverage 17981 256 512 (eightLowCovered17981) (appendCoverage 18237 256 256 (eightLowCovered18237) (eightLowCovered18493)))) (appendCoverage 18749 512 768 (appendCoverage 18749 256 256 (eightLowCovered18749) (eightLowCovered19005)) (appendCoverage 19261 256 512 (eightLowCovered19261) (appendCoverage 19517 256 256 (eightLowCovered19517) (eightLowCovered19773))))) (appendCoverage 20029 1280 1379 (appendCoverage 20029 512 768 (appendCoverage 20029 256 256 (eightLowCovered20029) (eightLowCovered20285)) (appendCoverage 20541 256 512 (eightLowCovered20541) (appendCoverage 20797 256 256 (eightLowCovered20797) (eightLowCovered21053)))) (appendCoverage 21309 512 867 (appendCoverage 21309 256 256 (eightLowCovered21309) (eightLowCovered21565)) (appendCoverage 21821 256 611 (eightLowCovered21821) (appendCoverage 22077 256 355 (eightLowCovered22077) (appendCoverage 22333 256 99 (eightLowCovered22333) (eightLowCovered22589))))))))

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem depthEightLow_of_families
    (first : ∀ n : ℕ, eightLowTarget0.getLsbD n = true → ¬ diameterAtMost n 8)
    (second : ∀ n : ℕ, eightLowTarget1.getLsbD n = true → ¬ diameterAtMost n 8)
    (third : ∀ n : ℕ, eightLowTarget2.getLsbD n = true → ¬ diameterAtMost n 8)
    (residual : ∀ n : ℕ, eightLowResidual.getLsbD n = true → ¬ diameterAtMost n 8)
    (n : ℕ) (lo : 2876 < n) (hi : n < 22688)
    (base : ¬ ∃ k q : ℕ, 2 ≤ k ∧ 2876 < q ∧ k * q = n) :
    ¬ diameterAtMost n 8 :=
  eightLowCovered_sound first second third residual n base
    (List.all_eq_true.mp eightLowCoverageAll n (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

#print axioms depthEightLow_of_families

end OMA.S_oeis_a383586
