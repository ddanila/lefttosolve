import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H2_R1_H2_R1
import OMAReductions.R_Erdos1159_erdos_1159_R1_H2_R1_H1_R1_H2_R1
import OMAReductions.R_Erdos1159_erdos_1159_R4_H2_R1
import OMAReductions.R_Erdos273_erdos_273_R2_H2_R1_H2_R1_H2_R1
import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2_H1_R1_H2_R1_H2_R1
import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1_H1_R1_H2_R1_H2_R1
import OMAReductions.R_Erdos855_erdos_855_R1_H2_R1_H2_R1
import OMAReductions.R_Erdos855_erdos_855_R2_H2_R2_H3_R1_H2_R1
import OMAReductions.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2_H2_R1

/-!
# An inconsistent parity split in nine step pairs

Each parent already requires an odd witness. Check each pair directly
against its imported parent. The argument does not use a root theorem.
-/

namespace ParityReview

private theorem repeated {P : ℕ → Prop} :
    (¬ ∃ x : ℕ, x % 2 = 0 ∧ x % 2 ≠ 0 ∧ P x) ∧
    ((∃ x : ℕ, x % 2 ≠ 0 ∧ x % 2 ≠ 0 ∧ P x) ↔
      ∃ x : ℕ, x % 2 ≠ 0 ∧ P x) := by
  constructor
  · rintro ⟨_, he, ho, _⟩
    exact ho he
  · constructor
    · rintro ⟨x, _, ho, hx⟩
      exact ⟨x, ho, hx⟩
    · rintro ⟨x, ho, hx⟩
      exact ⟨x, ho, ho, hx⟩

-- https://github.com/lefttosolve2/open-math-agents/pull/408293
theorem pr408293 :
    ¬ OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 ∧
    (OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 ↔
      OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H2_R1.H2) := by
  apply repeated

#print axioms pr408293

-- https://github.com/lefttosolve2/open-math-agents/pull/408306
theorem pr408306 :
    ¬ OMA.R_Erdos1159_erdos_1159_R1_H2_R1_H1_R1_H2_R1.H1 ∧
    (OMA.R_Erdos1159_erdos_1159_R1_H2_R1_H1_R1_H2_R1.H2 ↔
      OMA.R_Erdos1159_erdos_1159_R1_H2_R1_H1_R1.H2) := by
  apply repeated

#print axioms pr408306

-- https://github.com/lefttosolve2/open-math-agents/pull/408223
theorem pr408223 :
    ¬ OMA.R_Erdos1159_erdos_1159_R4_H2_R1.H1 ∧
    (OMA.R_Erdos1159_erdos_1159_R4_H2_R1.H2 ↔
      OMA.R_Erdos1159_erdos_1159_R4.H2) := by
  apply repeated

#print axioms pr408223

-- https://github.com/lefttosolve2/open-math-agents/pull/408238
theorem pr408238 :
    ¬ OMA.R_Erdos273_erdos_273_R2_H2_R1_H2_R1_H2_R1.H1 ∧
    (OMA.R_Erdos273_erdos_273_R2_H2_R1_H2_R1_H2_R1.H2 ↔
      OMA.R_Erdos273_erdos_273_R2_H2_R1_H2_R1.H2) := by
  apply repeated

#print axioms pr408238

-- https://github.com/lefttosolve2/open-math-agents/pull/408302
theorem pr408302 :
    ¬ OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 ∧
    (OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 ↔
      OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1_H2_R1.H2) := by
  apply repeated

#print axioms pr408302

-- https://github.com/lefttosolve2/open-math-agents/pull/408310
theorem pr408310 :
    ¬ OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 ∧
    (OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 ↔
      OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1_H2_R1.H2) := by
  apply repeated

#print axioms pr408310

-- https://github.com/lefttosolve2/open-math-agents/pull/408134
theorem pr408134 :
    ¬ OMA.R_Erdos855_erdos_855_R1_H2_R1_H2_R1.H1 ∧
    (OMA.R_Erdos855_erdos_855_R1_H2_R1_H2_R1.H2 ↔
      OMA.R_Erdos855_erdos_855_R1_H2_R1.H2) := by
  apply repeated

#print axioms pr408134

-- https://github.com/lefttosolve2/open-math-agents/pull/408229
theorem pr408229 :
    ¬ OMA.R_Erdos855_erdos_855_R2_H2_R2_H3_R1_H2_R1.H1 ∧
    (OMA.R_Erdos855_erdos_855_R2_H2_R2_H3_R1_H2_R1.H2 ↔
      OMA.R_Erdos855_erdos_855_R2_H2_R2_H3_R1.H2) := by
  apply repeated

#print axioms pr408229

-- https://github.com/lefttosolve2/open-math-agents/pull/408199
theorem pr408199 :
    ¬ OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2_H2_R1.H1 ∧
    (OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2_H2_R1.H2 ↔
      OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2.H2) := by
  apply repeated

#print axioms pr408199

end ParityReview
