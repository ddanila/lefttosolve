import RadicalWord

/-! An observation-based reformulation. The square test replaces
the edge equation under the other window conditions. -/
namespace RadicalPath263
open Radical263 RadicalGap263 ReducedSeries263 Seed263 Expansion263 Filter Topology

def test (b X : ℕ → ℕ) (i : ℕ) : Prop :=
  let x := (X i:ℤ)
  let y := (X (i+1):ℤ)
  let z := (X (i+2):ℤ)
  let q := (2*(b i:ℤ)*x-y)^2 + (2*x*z-y^2)
  R X i ^ 2 = 2*X i*R X (i+1) ∧
  ⌊R X i⌋ = 2*(b i:ℤ)*x-y ∧
  q ≤ ⌊R X i ^ 2⌋ ∧ ⌊R X i ^ 2⌋ < q+2*x

def viable (b X : ℕ → ℕ) (n : ℕ) : Prop :=
  X n ≤ 2^n ∧ X (n+1) ≤ 2^n ∧
  ∀ i ≥ n, band b i ∧ 0 < X i ∧ 2*X (i+1) < b i ∧ X (i+1) ≠ X i ∧
    7*X i ≤ 8*X (i+1) ∧ 8*X (i+1) ≤ 9*X i ∧ test b X i

theorem equivalent {b X : ℕ → ℕ} {n : ℕ} (late : 3 ≤ n) :
    path b X n ↔ viable b X n := by
  constructor
  · intro p
    refine ⟨(p 0).2.1,(p 0).2.2.1,?_⟩
    intro i ni
    have w := p (i+1)
    have h := w.1.2 i ni (by omega)
    have g := w.2.2.2 i ni (by omega)
    have link := equation p ni (by omega)
    refine ⟨w.1.1 i ni (by omega),h.1,h.2.2.1,g.1,g.2.1,g.2.2,link,
      recover p ni (by omega),?_⟩
    apply (squareTest (a := b i) (x := X i) (y := X (i+1)) (z := X (i+2))
      (c := b (i+1)) (r := R X i) (s := R X (i+1))
      (by exact_mod_cast h.1) (by simpa using link)
      (recover p (by omega) (by omega))).mpr
    exact_mod_cast h.2.2.2.2.2
  rintro ⟨u,v,f⟩ k
  refine ⟨⟨fun i ni _ => (f i ni).1,?_⟩,u,v,?_⟩
  · intro i ni _
    obtain ⟨_,x,big,_,_,_,link,_,t⟩ := f i ni
    obtain ⟨_,y,_,_,_,upper,_,next,_⟩ := f (i+1) (by omega)
    have z := (f (i+2) (by omega)).2.1
    have edge := (squareTest (a := b i) (x := X i) (y := X (i+1)) (z := X (i+2))
      (c := b (i+1)) (r := R X i) (s := R X (i+1))
      (by exact_mod_cast x) (by simpa using link) next).mp t
    change 8*X (i+2) ≤ 9*X (i+1) at upper
    exact ⟨x,y,big,z,by omega,by exact_mod_cast edge⟩
  intro i ni _
  obtain ⟨_,_,_,ne,l,h,_⟩ := f i ni
  exact ⟨ne,l,h⟩

theorem target :
    (∀ b : ℕ → ℕ, (∀ i, 0 < b i) → Tendsto (fun i => A i / b i) atTop (𝓝 1) →
      Irrational (∑' i, (1:ℝ) / b i)) ↔
    ∀ N : ℕ, ∃ n ≥ N, 3 ≤ n ∧ ∀ b X : ℕ → ℕ, (∀ i, 0 < b i) → viable b X n →
      ¬ Tendsto (fun i => A i / b i) atTop (𝓝 1) := by
  rw [Seed263.target]
  constructor
  · intro h N
    obtain ⟨n,l,g⟩ := h (max N 3)
    have late : 3 ≤ n := by omega
    exact ⟨n,by omega,late,fun b X hb v => g b X hb ((equivalent late).mpr v)⟩
  intro h N
  obtain ⟨n,l,late,g⟩ := h N
  exact ⟨n,l,fun b X hb v => g b X hb ((equivalent late).mp v)⟩

#print axioms equivalent
#print axioms target
end RadicalPath263
