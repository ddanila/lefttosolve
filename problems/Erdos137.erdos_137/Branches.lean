import Implication
import Proofs.Erdos137_erdos_137_R1_H1_R1_H2
import Proofs.Erdos137_erdos_137_R1_H2_R1_H2
import Proofs.Erdos137_erdos_137_R1_H1_R2_H2
import Proofs.Erdos137_erdos_137_R1_H2_R2_H2
import Proofs.Erdos137_erdos_137_R1_H1_R1_H1_R1_H2
import Proofs.Erdos137_erdos_137_R1_H2_R1_H1_R1_H2
import Proofs.Erdos137_erdos_137_R1_H2_R2_H1_R1_H2

/-!
Theorems on the exact step types, conditional only on the restricted triple
classification in Implication.lean. Each sibling proof keeps its body
and has a different declaration name to allow these imports together.
-/

namespace Block137

open OMA

theorem three (h : Classification) : ¬ R_Erdos137_erdos_137_R1.H1 := by
  rintro ⟨n, hn⟩
  exact short h n 3 (Or.inl rfl) hn

theorem four (h : Classification) : ¬ R_Erdos137_erdos_137_R1.H2 := by
  rintro ⟨n, hn⟩
  exact short h n 4 (Or.inr rfl) hn

theorem no_R1_H1_R1_H1 (h : Classification) : ¬ R_Erdos137_erdos_137_R1_H1_R1.H1 :=
  fun hx => three h
    (R_Erdos137_erdos_137_R1_H1_R1.main hx proved_Erdos137_erdos_137_R1_H1_R1_H2)

theorem no_R1_H2_R1_H1 (h : Classification) : ¬ R_Erdos137_erdos_137_R1_H2_R1.H1 :=
  fun hx => four h
    (R_Erdos137_erdos_137_R1_H2_R1.main hx proved_Erdos137_erdos_137_R1_H2_R1_H2)

theorem no_R1_H1_R2_H1 (h : Classification) : ¬ R_Erdos137_erdos_137_R1_H1_R2.H1 :=
  fun hx => three h
    (R_Erdos137_erdos_137_R1_H1_R2.main hx proved_Erdos137_erdos_137_R1_H1_R2_H2)

theorem no_R1_H2_R2_H1 (h : Classification) : ¬ R_Erdos137_erdos_137_R1_H2_R2.H1 :=
  fun hx => four h
    (R_Erdos137_erdos_137_R1_H2_R2.main hx proved_Erdos137_erdos_137_R1_H2_R2_H2)

theorem no_R1_H1_R1_H1_R1_H1 (h : Classification) : ¬ R_Erdos137_erdos_137_R1_H1_R1_H1_R1.H1 :=
  fun hx => no_R1_H1_R1_H1 h
    (R_Erdos137_erdos_137_R1_H1_R1_H1_R1.main hx proved_Erdos137_erdos_137_R1_H1_R1_H1_R1_H2)

theorem no_R1_H2_R1_H1_R1_H1 (h : Classification) : ¬ R_Erdos137_erdos_137_R1_H2_R1_H1_R1.H1 :=
  fun hx => no_R1_H2_R1_H1 h
    (R_Erdos137_erdos_137_R1_H2_R1_H1_R1.main hx proved_Erdos137_erdos_137_R1_H2_R1_H1_R1_H2)

theorem no_R1_H2_R2_H1_R1_H1 (h : Classification) : ¬ R_Erdos137_erdos_137_R1_H2_R2_H1_R1.H1 :=
  fun hx => no_R1_H2_R2_H1 h
    (R_Erdos137_erdos_137_R1_H2_R2_H1_R1.main hx proved_Erdos137_erdos_137_R1_H2_R2_H1_R1_H2)

#print axioms three
#print axioms four
#print axioms no_R1_H1_R1_H1
#print axioms no_R1_H2_R1_H1
#print axioms no_R1_H1_R2_H1
#print axioms no_R1_H2_R2_H1
#print axioms no_R1_H1_R1_H1_R1_H1
#print axioms no_R1_H2_R1_H1_R1_H1
#print axioms no_R1_H2_R2_H1_R1_H1

end Block137
