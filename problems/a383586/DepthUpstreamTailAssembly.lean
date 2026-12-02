namespace OMA.S_oeis_a383586

theorem upstreamTailWitnesses_of_depth10
    (depth10 : ¬ canEmptyWithin 10 (![1458, 1504, 5005, 8150242] : State)) :
    ∀ p ∈ ([(4,5,13,19), (5,13,23,27), (6,27,46,53), (7,16,62,291),
      (8,32,132,485), (9,236,752,1775), (10,1458,1504,5005)] :
      List (ℕ × ℕ × ℕ × ℕ)),
      let x := p.2.1
      let y := p.2.2.1
      let z := p.2.2.2
      ¬ canEmptyWithin p.1 (![x, y, z, 2^p.1 * (x+y+z) + 1 - (x+y+z)] : State) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact depth4UpstreamTailWitness
  · exact depth5UpstreamTailWitness
  · exact depth6UpstreamTailWitness
  · exact depth7UpstreamTailWitness
  · exact depthEightUpstreamTailSplit
  · exact depth9UpstreamTailTriple
  · exact depth10

end OMA.S_oeis_a383586
