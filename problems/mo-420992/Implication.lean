/-
Definitions from @romechenko's mo-420992 statement and @bigdegenenergy's
reduction R1, open-math-agents, Apache License 2.0. See README for the pin.
The group classification and the multiplicative closure of the published
Suzuki normal forms are explicit premises of this comparison.
-/
import Mathlib

namespace OMA.S_mo_420992

def MinimalNonsolvable (G : Type) [Group G] : Prop :=
  ¬ Group.IsSolvable G ∧ ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H

def suzukiGenerators (F : Type) [Field F] (m : ℕ) : Set (Matrix (Fin 4) (Fin 4) F) :=
  let θ := fun x : F => x ^ (2 ^ (m + 1) : ℕ)
  {M |
    (∃ a b : F, M =
      !![1, 0, 0, 0;
        a, 1, 0, 0;
        a * θ a + b, θ a, 1, 0;
        a ^ 2 * θ a + a * b + θ b, b, a, 1]) ∨
    (∃ c : F, c ≠ 0 ∧ M = Matrix.diagonal ![θ c * c, c, c⁻¹, (θ c * c)⁻¹]) ∨
    M = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]}

def IsSuzukiType (G : Type) [Group G] : Prop :=
  ∃ (F : Type) (field : Field F) (finite : Fintype F),
    letI := field
    letI := finite
    ∃ m : ℕ, 0 < m ∧ (2 * m + 1).Prime ∧ Fintype.card F = 2 ^ (2 * m + 1) ∧
      ∃ f : G →* Matrix (Fin 4) (Fin 4) F, Function.Injective f ∧
        Set.range f = (Submonoid.closure (suzukiGenerators F m) : Set _)

def IsThompsonType (G : Type) [Group G] : Prop :=
  (∃ (F : Type) (field : Field F) (finite : Fintype F),
    letI := field
    letI := finite
    let q := Fintype.card F
    ((∃ p : ℕ, p.Prime ∧ q = 2 ^ p) ∨
     (∃ p : ℕ, p.Prime ∧ 2 < p ∧ q = 3 ^ p) ∨
     (q.Prime ∧ 3 < q ∧ (q % 5 = 2 ∨ q % 5 = 3))) ∧
      Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) ∨
  Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) ∨
  IsSuzukiType G

end OMA.S_mo_420992

namespace OMA.R_mo_420992_R1
def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q],
    (IsSimpleGroup Q ∧ OMA.S_mo_420992.MinimalNonsolvable Q) ↔ OMA.S_mo_420992.IsThompsonType Q

end OMA.R_mo_420992_R1

namespace ThompsonCheck
open OMA.S_mo_420992 OMA.R_mo_420992_R1

abbrev Mat (F : Type) := Matrix (Fin 4) (Fin 4) F

variable {F : Type} [Field F]

def U (m : ℕ) (a b : F) : Mat F :=
  let θ := fun x : F => x ^ (2 ^ (m+1) : ℕ)
  !![1, 0, 0, 0;
     a, 1, 0, 0;
     a * θ a + b, θ a, 1, 0;
     a ^ 2 * θ a + a * b + θ b, b, a, 1]

def D (m : ℕ) (c : F) : Mat F :=
  let θ := fun x : F => x ^ (2 ^ (m+1) : ℕ)
  Matrix.diagonal ![θ c * c, c, c⁻¹, (θ c * c)⁻¹]

def T (F : Type) [Field F] : Mat F :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

/-- Breuillard, Green and Tao, Definition 3.1, in their two normal forms. -/
def forms (F : Type) [Field F] (m : ℕ) : Set (Mat F) :=
  {X | ∃ a b c : F, c ≠ 0 ∧
    (X = U m a b * D m c ∨ ∃ e f, X = U m a b * D m c * T F * U m e f)}

lemma U_zero (m : ℕ) : U m (0 : F) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U]

lemma D_one (m : ℕ) : D m (1 : F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

lemma one_form (m : ℕ) : (1 : Mat F) ∈ forms F m :=
  ⟨0, 0, 1, one_ne_zero, Or.inl (by rw [U_zero, D_one, one_mul])⟩

lemma closure_eq (m : ℕ) (closed : ∀ X ∈ forms F m, ∀ Y ∈ forms F m, X * Y ∈ forms F m) :
    (Submonoid.closure (suzukiGenerators F m) : Set (Mat F)) = forms F m := by
  let S : Submonoid (Mat F) :=
    ⟨⟨forms F m, fun {X Y} hX hY => closed X hX Y hY⟩, one_form m⟩
  apply Set.Subset.antisymm
  · change Submonoid.closure (suzukiGenerators F m) ≤ S
    apply Submonoid.closure_le.mpr
    intro X hX
    change X ∈ forms F m
    rcases hX with (⟨a, b, rfl⟩ | ⟨c, hc, rfl⟩ | rfl)
    · exact ⟨a, b, 1, one_ne_zero, Or.inl (by rw [D_one, mul_one]; rfl)⟩
    · exact ⟨0, 0, c, hc, Or.inl (by rw [U_zero, one_mul]; rfl)⟩
    · exact ⟨0, 0, 1, one_ne_zero, Or.inr ⟨0, 0, by
        rw [U_zero, D_one, one_mul, one_mul, mul_one]; rfl⟩⟩
  · let S' := Submonoid.closure (suzukiGenerators F m)
    have hu (a b : F) : U m a b ∈ S' :=
      Submonoid.subset_closure (s := suzukiGenerators F m) (Or.inl ⟨a, b, rfl⟩)
    have ht : T F ∈ S' :=
      Submonoid.subset_closure (s := suzukiGenerators F m) (Or.inr (Or.inr rfl))
    rintro X ⟨a, b, c, hc, h⟩
    have hd : D m c ∈ S' :=
      Submonoid.subset_closure (s := suzukiGenerators F m) (Or.inr (Or.inl ⟨c, hc, rfl⟩))
    rcases h with rfl | ⟨e, f, rfl⟩
    · exact S'.mul_mem (hu a b) hd
    · exact S'.mul_mem (S'.mul_mem (S'.mul_mem (hu a b) hd) ht) (hu e f)

theorem residue (p : ℕ) : 5 ∣ p ^ 2 + 1 ↔ p % 5 = 2 ∨ p % 5 = 3 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, sq, Nat.mul_mod]
  have h := Nat.mod_lt p (by decide : 0 < 5)
  interval_cases p % 5 <;> decide

theorem odd_prime (p : ℕ) (hp : p.Prime) : Odd p ↔ 2 < p := by
  rcases hp.eq_two_or_odd' with rfl | h
  · norm_num
  · have := hp.two_le
    exact iff_of_true h (by obtain ⟨k, hk⟩ := h; omega)

theorem simple (Q : Type) [Group Q] :
    IsSimpleGroup Q ∧ MinimalNonsolvable Q ↔
      IsSimpleGroup Q ∧ (¬ ∀ a b : Q, a * b = b * a) ∧
        ∀ H : Subgroup Q, H ≠ ⊤ → Group.IsSolvable H := by
  unfold MinimalNonsolvable
  apply and_congr_right
  intro h
  rw [IsSimpleGroup.comm_iff_isSolvable]

/-- The arithmetic conditions on the projective linear groups of degree two. -/
def linearOrder (q : ℕ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ q = 2 ^ p) ∨
  (∃ p : ℕ, p.Prime ∧ Odd p ∧ q = 3 ^ p) ∨
  (q.Prime ∧ 3 < q ∧ 5 ∣ q ^ 2 + 1)

lemma linear_iff (q : ℕ) : linearOrder q ↔
    ((∃ p : ℕ, p.Prime ∧ q = 2 ^ p) ∨
    (∃ p : ℕ, p.Prime ∧ 2 < p ∧ q = 3 ^ p) ∨
    (q.Prime ∧ 3 < q ∧ (q % 5 = 2 ∨ q % 5 = 3))) := by
  unfold linearOrder
  rw [residue]
  apply or_congr_right
  apply or_congr_left
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  rw [odd_prime p hp]

def suzukiOrder (Q : Type) [Group Q] : Prop :=
  ∃ (F : Type) (field : Field F) (finite : Fintype F),
    letI := field
    letI := finite
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ Fintype.card F = 2 ^ p ∧
      ∃ f : Q →* Mat F, Function.Injective f ∧ Set.range f = forms F (p / 2)

def BGT : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m : ℕ), 0 < m → (2 * m + 1).Prime →
    Fintype.card F = 2 ^ (2 * m + 1) →
    ∀ X ∈ forms F m, ∀ Y ∈ forms F m, X * Y ∈ forms F m

lemma sz_iff (closed : BGT) (Q : Type) [Group Q] : suzukiOrder Q ↔ IsSuzukiType Q := by
  constructor
  · rintro ⟨F, field, finite, p, prime, ⟨m, hm⟩, card, f, inj, eq⟩
    have := prime.two_le
    subst p
    have hp : 0 < m := by omega
    refine ⟨F, field, finite, m, hp, prime, card, f, inj, ?_⟩
    rw [eq, closure_eq m (closed F m hp prime card), show (2*m+1)/2=m by omega]
  · rintro ⟨F, field, finite, m, hm, prime, card, f, inj, eq⟩
    refine ⟨F, field, finite, 2*m+1, prime, ⟨m, rfl⟩, card, f, inj, ?_⟩
    rw [eq, closure_eq m (closed F m hm prime card), show (2*m+1)/2=m by omega]

/-- Thompson's five families in the published conventions. -/
def listed (Q : Type) [Group Q] : Prop :=
  (∃ (F : Type) (field : Field F) (finite : Fintype F),
    letI := field
    letI := finite
    linearOrder (Fintype.card F) ∧ Nonempty (Q ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) ∨
  Nonempty (Q ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) ∨
  suzukiOrder Q

lemma listed_iff (closed : BGT) (Q : Type) [Group Q] : listed Q ↔ IsThompsonType Q := by
  unfold listed IsThompsonType
  simp only [linear_iff, sz_iff closed]

def classification : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q],
    (IsSimpleGroup Q ∧ (¬ ∀ a b : Q, a * b = b * a) ∧
       ∀ H : Subgroup Q, H ≠ ⊤ → Group.IsSolvable H) ↔ listed Q

theorem comparison (closed : BGT) : classification ↔ H2 := by
  unfold classification H2
  simp only [simple, listed_iff closed]

theorem boundary : linearOrder 4 ∧ ¬ linearOrder 9 ∧ linearOrder 27 := by
  refine ⟨Or.inl ⟨2, by norm_num, by decide⟩, ?_, Or.inr (Or.inl ⟨3, by norm_num, by decide, by decide⟩)⟩
  rw [linear_iff]
  rintro (⟨p, hp, eq⟩ | ⟨p, hp, h, eq⟩ | ⟨hp, _⟩)
  · have := hp.two_le
    have : Even (2 ^ p) := even_two.pow_of_ne_zero (by omega)
    rw [← eq] at this
    exact (by decide : ¬ Even (9 : ℕ)) this
  · have hx : (3 : ℕ) ^ 3 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) h
    omega
  · norm_num at hp

end ThompsonCheck
#print axioms ThompsonCheck.comparison
#print axioms ThompsonCheck.boundary
