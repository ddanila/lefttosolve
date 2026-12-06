import Factor6263Triples

namespace OMA.A284760

/-- Smaller primes left by the checked congruence and divisor screen. -/
def primePairSmallerCandidates142324395 : List ℕ :=
  [9257, 9433, 9437, 9463, 9467, 9479, 9587, 9661, 9769, 9817, 9833, 9851, 9883, 9907, 9949, 9967, 10007, 10061, 10139, 10151, 10159, 10247, 10321, 10337, 10477, 10487, 10607, 10729, 10733, 10973, 11243, 11279, 11299]

private def pairWitnessValid (q d : ℕ) : Prop :=
  let r := partnerAbove9203 q
  (1 < d ∧ d < q ∧ d ∣ q) ∨ (1 < d ∧ d < r ∧ d ∣ r) ∨ r < q ∨
    142324395 ≤ q * r ∨ q ∈ primePairSmallerCandidates142324395

private instance (q d : ℕ) : Decidable (pairWitnessValid q d) := by
  unfold pairWitnessValid
  infer_instance

private theorem candidate_of_pairWitness (q d : ℕ)
    (hq : q.Prime) (hr : (partnerAbove9203 q).Prime) (hqr : q ≤ partnerAbove9203 q)
    (hlt : q * partnerAbove9203 q < 142324395) (hw : pairWitnessValid q d) :
    q ∈ primePairSmallerCandidates142324395 := by
  rcases hw with h | h | h | h | h
  · rcases (Nat.dvd_prime hq).mp h.2.2 with he | he <;> omega
  · rcases (Nat.dvd_prime hr).mp h.2.2 with he | he <;> omega
  · omega
  · omega
  · exact h

private def divisors0 : List ℕ :=
  [5, 5, 3, 3, 61, 3, 5, 13, 3, 3, 23, 3, 3, 11, 3, 7, 5, 3, 3, 5, 3, 5, 7, 3, 11, 19, 3, 0, 47, 3,
   59, 5, 3, 13, 73, 3, 5, 7, 3, 3, 13, 3, 37, 7, 3, 5, 5, 3, 17, 71, 3, 5, 41, 3, 23, 67, 3, 7, 0,
   3, 3, 5, 3, 19]

private theorem window0 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (0 + i.val)) (divisors0[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors64 : List ℕ :=
  [7, 3, 5, 3, 3, 59, 13, 3, 13, 3, 3, 47, 5, 3, 7, 11, 3, 5, 17, 3, 3, 7, 3, 29, 83, 3, 11, 5, 3,
   41, 5, 3, 5, 71, 3, 7, 3, 3, 23, 97, 3, 5, 5, 3, 3, 0, 3, 5, 11, 3, 11, 0, 3, 0, 7, 3, 7, 5, 3,
   11, 13, 3, 5, 7]

private theorem window64 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (64 + i.val)) (divisors64[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors128 : List ℕ :=
  [3, 3, 0, 3, 0, 17, 3, 11, 5, 3, 0, 19, 3, 5, 53, 3, 3, 11, 3, 11, 7, 3, 13, 5, 3, 37, 0, 3, 5,
   31, 3, 7, 89, 3, 7, 13, 3, 83, 5, 3, 3, 7, 3, 5, 113, 3, 3, 41, 3, 19, 11, 3, 73, 5, 3, 7, 17, 3,
   5, 61, 3, 11, 7, 3]

private theorem window128 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (128 + i.val)) (divisors128[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors192 : List ℕ :=
  [0, 43, 3, 53, 5, 3, 29, 3, 3, 5, 13, 3, 7, 13, 3, 59, 0, 3, 7, 5, 3, 0, 0, 3, 5, 23, 3, 31, 3, 3,
   11, 0, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 19, 17, 3, 3, 59, 3, 23, 5, 3, 0, 11, 3, 5, 7, 3, 89, 31,
   3, 17, 7, 3, 11]

private theorem window192 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (192 + i.val)) (divisors192[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors256 : List ℕ :=
  [5, 3, 3, 3, 3, 5, 71, 3, 37, 0, 3, 7, 0, 3, 13, 5, 3, 7, 7, 3, 5, 11, 3, 43, 13, 3, 0, 0, 3, 29,
   5, 3, 7, 11, 3, 5, 0, 3, 0, 7, 3, 97, 41, 3, 0, 5, 3, 17, 61, 3, 5, 0, 3, 7, 11, 3, 31, 0, 3, 0,
   5, 3, 11, 13]

private theorem window256 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (256 + i.val)) (divisors256[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors320 : List ℕ :=
  [3, 5, 43, 3, 0, 59, 3, 5, 3, 3, 7, 5, 3, 71, 0, 3, 5, 7, 3, 41, 0, 3, 3, 11, 3, 13, 5, 3, 19, 3,
   3, 5, 0, 3, 11, 23, 3, 47, 7, 3, 3, 5, 3, 11, 0, 3, 5, 19, 3, 3, 61, 3, 7, 0, 3, 37, 5, 3, 23, 7,
   3, 5, 0, 3]

private theorem window320 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (320 + i.val)) (divisors320[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors384 : List ℕ :=
  [13, 41, 3, 11, 17, 3, 67, 5, 3, 7, 97, 3, 5, 13, 3, 73, 7, 3, 0, 29, 3, 17, 5, 3, 43, 11, 3, 5,
   37, 3, 7, 79, 3, 0, 0, 3, 11, 5, 3, 13, 19, 3, 5, 89, 3, 0, 29, 3, 3, 0, 3, 7, 5, 3, 3, 17, 3, 5,
   7, 3, 0, 3, 3, 23]

private theorem window384 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (384 + i.val)) (divisors384[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors448 : List ℕ :=
  [3, 3, 3, 5, 3, 11, 0, 3, 5, 67, 3, 29, 53, 3, 13, 7, 3, 3, 5, 3, 0, 0, 3, 5, 73, 3, 0, 11, 3, 7,
   0, 3, 3, 5, 3, 5, 7, 3, 5, 0, 3, 3, 17, 3, 61, 23, 3, 11, 5, 3, 7, 101, 3, 5, 59, 3, 3, 7, 3, 17,
   11, 3, 5, 5]

private theorem window448 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (448 + i.val)) (divisors448[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors512 : List ℕ :=
  [3, 53, 13, 3, 5, 29, 3, 7, 83, 3, 0, 37, 3, 0, 5, 3, 0, 31, 3, 5, 17, 3, 37, 7, 3, 43, 19, 3, 7,
   5, 3, 0, 41, 3, 5, 7, 3, 3, 0, 3, 11, 13, 3, 0, 5, 3, 17, 0, 3, 5, 23, 3, 3, 3, 3, 0, 7, 3, 0, 5,
   3, 79, 11, 3]

private theorem window512 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (512 + i.val)) (divisors512[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors576 : List ℕ :=
  [5, 0, 3, 13, 43, 3, 7, 0, 3, 11, 5, 3, 97, 7, 3, 5, 13, 3, 0, 19, 3, 37, 3, 3, 101, 5, 3, 7, 29,
   3, 5, 11, 3, 17, 7, 3, 0, 5, 3, 7, 5, 3, 11, 53, 3, 5, 31, 3, 7, 3, 3, 13, 0, 3, 0, 5, 3, 19, 37,
   3, 5, 0, 3, 47]

private theorem window576 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (576 + i.val)) (divisors576[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors640 : List ℕ :=
  [11, 3, 0, 17, 3, 7, 5, 3, 5, 0, 3, 5, 7, 3, 23, 0, 3, 13, 67, 3, 17, 5, 3, 13, 0, 3, 5, 41, 3,
   83, 13, 3, 53, 7, 3, 61, 5, 3, 3, 59, 3, 5, 0, 3, 11, 97, 3, 7, 71, 3, 19, 5, 3, 0, 7, 3, 5, 13,
   3, 17, 23, 3, 0, 103]

private theorem window640 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (640 + i.val)) (divisors640[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors704 : List ℕ :=
  [3, 0, 5, 3, 7, 13, 3, 5, 0, 3, 0, 7, 3, 11, 5, 3, 29, 5, 3, 23, 0, 3, 5, 0, 3, 7, 0, 3, 0, 47, 3,
   13, 5, 3, 59, 11, 3, 5, 0, 3, 0, 17, 3, 19, 13, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 71, 0, 3, 17, 0, 3,
   0, 5, 3]

private theorem window704 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (704 + i.val)) (divisors704[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors768 : List ℕ :=
  [0, 23, 3, 5, 11, 3, 13, 0, 3, 31, 7, 3, 47, 5, 3, 11, 3, 3, 5, 13, 3, 0, 41, 3, 7, 79, 3, 43, 5,
   3, 0, 7, 3, 5, 101, 3, 19, 11, 3, 29, 31, 3, 79, 5, 3, 7, 0, 3, 5, 0, 3, 37, 7, 3, 0, 19, 3, 0,
   5, 3, 0, 3, 3, 5]

private theorem window768 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (768 + i.val)) (divisors768[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors832 : List ℕ :=
  [0, 3, 7, 83, 3, 73, 11, 3, 3, 5, 3, 97, 3, 3, 5, 17, 3, 11, 3, 3, 13, 0, 3, 7, 5, 3, 61, 67, 3,
   5, 7, 3, 17, 13, 3, 0, 0, 3, 31, 5, 3, 41, 47, 3, 5, 5, 3, 97, 19, 3, 11, 7, 3, 0, 5, 3, 0, 79,
   3, 5, 0, 3, 29, 0]

private theorem window832 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (832 + i.val)) (divisors832[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors896 : List ℕ :=
  [3, 7, 17, 3, 0, 5, 3, 101, 7, 3, 5, 23, 3, 103, 73, 3, 5, 41, 3, 11, 5, 3, 7, 61, 3, 5, 0, 3, 43,
   7, 3, 0, 0, 3, 13, 5, 3, 0, 0, 3, 5, 11, 3, 7, 0, 3, 7, 13, 3, 0, 5, 3, 11, 17, 3, 5, 29, 3, 41,
   0, 3, 0, 0, 3]

private theorem window896 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (896 + i.val)) (divisors896[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors960 : List ℕ :=
  [7, 5, 3, 31, 0, 3, 5, 7, 3, 13, 11, 3, 71, 0, 3, 19, 5, 3, 0, 0, 3, 5, 13, 3, 23, 0, 3, 0, 7, 3,
   53, 5, 3, 67, 19, 3, 5, 0, 3, 23, 17, 3, 7, 11, 3, 0, 5, 3, 13, 7, 3, 5, 103, 3, 11, 47, 3, 17,
   0, 3, 0, 5, 3, 7]

private theorem window960 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (960 + i.val)) (divisors960[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors1024 : List ℕ :=
  [0, 3, 5, 0, 3, 0, 7, 3, 19, 59, 3, 3, 5, 3, 0, 29, 3, 5, 13, 3, 7, 23, 3, 11, 0, 3, 89, 5, 3, 43,
   0, 3, 5, 19, 3, 3, 13, 3, 47, 0, 3, 7, 5, 3, 17, 11, 3, 5, 7, 3, 0, 0, 3, 41, 37, 3, 11, 5, 3, 0,
   83, 3, 5, 31]

private theorem window1024 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (1024 + i.val)) (divisors1024[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors1088 : List ℕ :=
  [3, 19, 0, 3, 59, 7, 3, 0, 5, 3, 0, 13, 3, 5, 11, 3, 0, 101, 3, 7, 19, 3, 0, 5, 3, 11, 7, 3, 5, 3,
   3, 17, 0, 3, 0, 107, 3, 13, 5, 3, 7, 73, 3, 5, 0, 3, 0, 7, 3, 23, 13, 3, 0, 5, 3, 0, 0, 3, 5, 71,
   3, 7, 0, 3]

private theorem window1088 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (1088 + i.val)) (divisors1088[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors1152 : List ℕ :=
  [37, 17, 3, 29, 5, 3, 0, 41, 3, 5, 7, 3, 13, 19, 3, 83, 11, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 11, 31,
   3, 43, 23, 3, 71, 5, 3, 0, 37, 3, 5, 0, 3, 67, 0, 3, 0, 7, 3, 41, 5, 3, 13, 17, 3, 5, 0, 3, 0,
   59, 3, 7, 29, 3, 0]

private theorem window1152 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (1152 + i.val)) (divisors1152[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors1216 : List ℕ :=
  [5, 3, 103, 7, 3, 5, 19, 3, 61, 43, 3, 0, 89, 3, 107, 5, 3, 7, 11, 3, 5, 0, 3, 0, 7, 3, 13, 0, 3,
   11, 5, 3, 0, 5, 3, 5, 23, 3, 7, 13, 3, 0, 0, 3, 19, 5, 3, 37, 0, 3, 5, 11, 3, 59, 0, 3, 17, 31,
   3, 7, 5, 3, 11, 19]

private theorem window1216 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (1216 + i.val)) (divisors1216[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors1280 : List ℕ :=
  [3, 5, 7, 3, 79, 61, 3, 0, 0, 3, 0, 5, 3, 0, 13, 3, 5, 47, 3, 0, 11, 3, 0, 7, 3, 0, 5, 3, 53, 0,
   3, 5, 0, 3, 0, 0, 3, 7, 0, 3, 13, 5, 3, 17, 7, 3, 5, 71, 3, 29, 0, 3, 0, 11, 3, 31, 5, 3, 7, 109,
   3, 5, 0, 3]

private theorem window1280 (i : Fin 64) :
    pairWitnessValid (9203 + 2 * (1280 + i.val)) (divisors1280[i.val]?.getD 0) := by
  revert i
  decide +kernel

private def divisors1344 : List ℕ :=
  [11, 7, 3, 0, 73, 3, 0, 5, 3, 0, 43, 3, 5, 17, 3, 7, 0, 3, 0, 79]

private theorem window1344 (i : Fin 20) :
    pairWitnessValid (9203 + 2 * (1344 + i.val)) (divisors1344[i.val]?.getD 0) := by
  revert i
  decide +kernel

/-- The survivor class leaves only the listed smaller prime factors
below the point where a second congruent partner can occur. -/
theorem smaller_prime_mem_of_6263_pair_below_142324395 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hlo : 9203 ≤ q) (hqr : q ≤ r)
    (hlt : q * r < 142324395) (hmod : q * r ≡ 3289 [MOD 6262]) :
    q ∈ primePairSmallerCandidates142324395 := by
  have hqhi : q < 11930 := by
    by_contra! h
    have := (by decide : 142324395 ≤ 11930 * 11930).trans
      (Nat.mul_le_mul h (h.trans hqr))
    omega
  have hrhi : r < 15465 := by
    by_contra! h
    have := Nat.mul_le_mul hlo h
    omega
  have he := eq_partnerAbove9203 q r (hlo.trans hqr) hrhi hmod
  rw [he] at hr hqr hlt
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
  let k := (q - 9203) / 2
  have hqk : 9203 + 2 * k = q := by dsimp [k]; omega
  have hk : k < 1364 := by omega
  let j := k / 64
  have hjk : k / 64 = j := rfl
  have hj : j ≤ 21 := by omega
  have hw : ∃ d, pairWitnessValid q d := by
    interval_cases j
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 0 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window0 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 64 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window64 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 128 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window128 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 192 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window192 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 256 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window256 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 320 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window320 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 384 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window384 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 448 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window448 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 512 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window512 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 576 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window576 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 640 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window640 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 704 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window704 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 768 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window768 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 832 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window832 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 896 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window896 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 960 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window960 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 1024 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window1024 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 1088 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window1088 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 1152 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window1152 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 1216 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window1216 i⟩
    · let i : Fin 64 := ⟨k % 64, by omega⟩
      have hi : 1280 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window1280 i⟩
    · let i : Fin 20 := ⟨k % 64, by omega⟩
      have hi : 1344 + i.val = k := by dsimp [i]; omega
      exact ⟨_, hqk ▸ hi ▸ window1344 i⟩
  obtain ⟨d, hd⟩ := hw
  exact candidate_of_pairWitness q d hq hr hqr hlt hd

/-- Certificates at the smaller primes convert the finite pair screen
into a lower bound for three-prime quartic zeros. -/
theorem quartic_zero_three_prime_product_ge_142324395_of_candidates_excluded
    (hcert : ∀ q ∈ primePairSmallerCandidates142324395,
      let r := partnerAbove9203 q
      let n := 6263 * (q * r)
      q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Finset.Ico 1 n, i ^ (n - 2))
    (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r)
    (hqne : q ≠ 6263) (_hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Finset.Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    142324395 ≤ q * r := by
  by_contra! hlt
  have hqlo : 9203 ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_9203_of_quartic_zero _ q hn ho hq h
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  have hc := quartic_zero_6263_class (6263 * (q * r)) hn ho (dvd_mul_right _ _) hz
  have hleft : 6263 * (q * r) ≡ q * r [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right (q * r)
  have hmod := hleft.symm.trans hc
  have hrhi : r < 15465 := by
    by_contra! h
    have := Nat.mul_le_mul hqlo h
    omega
  have he := eq_partnerAbove9203 q r (hqlo.trans hqr) hrhi hmod
  have hqmem := smaller_prime_mem_of_6263_pair_below_142324395 q r hq hr hqlo hqr hlt hmod
  exact hcert q hqmem hq (he ▸ hr) (he ▸ hz)

end OMA.A284760
