import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TernaryLifts

namespace A072340

/-- Starting residues whose first j numerator iterates avoid zero modulo three. -/
def Survivors (j : ℕ) := {n : Fin (3 ^ j) // ∀ i < j, (g^[i] n.val) % 3 ≠ 0}

noncomputable instance (j : ℕ) : Fintype (Survivors j) := by
  classical
  unfold Survivors
  infer_instance

private theorem residue_decompose (j : ℕ) (n : Fin (3 ^ (j + 1))) :
    n.val = n.val % (3 ^ j) + 3 ^ j * (n.val / (3 ^ j)) :=
  (Nat.mod_add_div n.val (3 ^ j)).symm

private theorem quotient_lt_three (j : ℕ) (n : Fin (3 ^ (j + 1))) :
    n.val / (3 ^ j) < 3 := by
  refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
  simpa [pow_succ, Nat.mul_comm] using n.isLt

private def splitSurvivor (j : ℕ) (n : Survivors (j + 1)) : Survivors j × Fin 2 := by
  let a := n.val.val % (3 ^ j)
  let r := (g^[j] n.val.val) % 3
  have hr : r ≠ 0 := n.property j (Nat.lt_succ_self j)
  have hrlt : r < 3 := Nat.mod_lt _ (by decide)
  refine ⟨⟨⟨a, Nat.mod_lt _ (by positivity)⟩, ?_⟩, ⟨r - 1, by omega⟩⟩
  intro i hi
  have hm := lift_preserves_earlier_residue j a (n.val.val / (3 ^ j)) i hi
  change (g^[i] (a + 3 ^ j * (n.val.val / (3 ^ j)))) % 3 = (g^[i] a) % 3 at hm
  rw [← residue_decompose j n.val] at hm
  exact hm ▸ n.property i (by omega)

private theorem splitSurvivor_bijective (j : ℕ) : Function.Bijective (splitSurvivor j) := by
  constructor
  · intro a b hab
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hbase := congrArg (fun p : Survivors j × Fin 2 => p.1.val.val) hab
    have hres := congrArg (fun p : Survivors j × Fin 2 => p.2.val) hab
    change a.val % (3 ^ j) = b.val % (3 ^ j) at hbase
    change (g^[j] a.val) % 3 - 1 = (g^[j] b.val) % 3 - 1 at hres
    have hza := ha j (Nat.lt_succ_self j)
    have hzb := hb j (Nat.lt_succ_self j)
    have hre : (g^[j] a.val) % 3 = (g^[j] b.val) % 3 := by omega
    let r : Fin 3 := ⟨(g^[j] a.val) % 3, Nat.mod_lt _ (by decide)⟩
    obtain ⟨k, _, hk⟩ := unique_lift_for_residue j (a.val % (3 ^ j))
      (splitSurvivor j ⟨a, ha⟩).1.property r
    let ka : Fin 3 := ⟨a.val / (3 ^ j), quotient_lt_three j a⟩
    let kb : Fin 3 := ⟨b.val / (3 ^ j), quotient_lt_three j b⟩
    have hka : ka = k := hk ka (by
      change (g^[j] (a.val % (3 ^ j) + 3 ^ j * (a.val / (3 ^ j)))) % 3 = _
      rw [← residue_decompose j a])
    have hkb : kb = k := hk kb (by
      change (g^[j] (a.val % (3 ^ j) + 3 ^ j * (b.val / (3 ^ j)))) % 3 = _
      rw [hbase, ← residue_decompose j b]
      exact hre.symm)
    have hq : a.val / (3 ^ j) = b.val / (3 ^ j) :=
      congrArg Fin.val (hka.trans hkb.symm)
    apply Subtype.ext
    apply Fin.ext
    exact (residue_decompose j a).trans (by rw [hbase, hq, ← residue_decompose j b])
  · rintro ⟨a, b⟩
    let r : Fin 3 := ⟨b.val + 1, by omega⟩
    obtain ⟨k, hk, _⟩ := unique_lift_for_residue j a.val.val a.property r
    let n := a.val.val + 3 ^ j * k.val
    have hpow : 0 < 3 ^ j := by positivity
    have hn : n < 3 ^ (j + 1) := by
      have ha := a.val.isLt
      have hklt := k.isLt
      unfold n
      rw [pow_succ]
      nlinarith
    have hp : ∀ i < j + 1, (g^[i] n) % 3 ≠ 0 := by
      intro i hi
      by_cases hij : i < j
      · exact (lift_preserves_earlier_residue j a.val.val k.val i hij) ▸ a.property i hij
      · have he : i = j := by omega
        subst i
        rw [hk]
        exact Nat.succ_ne_zero _
    refine ⟨⟨⟨n, hn⟩, hp⟩, Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      apply Fin.ext
      change n % (3 ^ j) = a.val.val
      simp [n, Nat.mod_eq_of_lt a.val.isLt]
    · apply Fin.ext
      change (g^[j] n) % 3 - 1 = b.val
      rw [hk]
      exact Nat.add_sub_cancel _ _

/-- Among the three-to-the-j starting classes, exactly two-to-the-j
survive the first j numerator iterates. -/
theorem card_survivors (j : ℕ) : Fintype.card (Survivors j) = 2 ^ j := by
  induction j with
  | zero =>
    let e : Survivors 0 ≃ Fin 1 :=
      { toFun := Subtype.val
        invFun := fun n => ⟨n, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa using Fintype.card_congr e
  | succ j ih =>
    rw [Fintype.card_congr (Equiv.ofBijective _ (splitSurvivor_bijective j)),
      Fintype.card_prod, ih, Fintype.card_fin, pow_succ]

end A072340
