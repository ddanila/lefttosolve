import OMAStatements.S_oeis_a299898

namespace A299898

open OMA.S_oeis_a299898

abbrev seed : Vertex := (3, 0, 0, 0)

abbrev Translation := ℤ × ℤ × ℤ

def translate (t : Translation) (v : Vertex) : Vertex :=
  (v.1, v.2.1 + t.1, v.2.2.1 + t.2.1, v.2.2.2 + t.2.2)

theorem mem_neighbors_translate (t : Translation) (u v : Vertex) :
    translate t v ∈ neighbors (translate t u) ↔ v ∈ neighbors u := by
  rcases t with ⟨tx, ty, tz⟩
  rcases u with ⟨ui, ux, uy, uz⟩
  rcases v with ⟨vi, vx, vy, vz⟩
  simp only [neighbors, List.mem_toFinset, List.mem_flatMap]
  apply exists_congr
  rintro ⟨i, j, dx, dy, dz⟩
  simp only [translate]
  by_cases hi : ui = i <;> by_cases hj : ui = j <;>
    simp [hi, hj, Prod.mk.injEq] <;> omega

/-- Conditions at a vertex expressed in terms of its incoming edges. -/
def BellmanAt (distance : Vertex → ℕ) (v : Vertex) : Prop :=
  (distance v = 0 ↔ v = seed) ∧
  (∀ u, v ∈ neighbors u → distance v ≤ distance u + 1) ∧
  (v ≠ seed → ∃ u, v ∈ neighbors u ∧ distance v = distance u + 1)

theorem bellman_of_translation (distance : Vertex → ℕ) {v w : Vertex}
    (notSeed : v ≠ seed) (reducedNotSeed : w ≠ seed)
    (shift : Vertex → Vertex) (offset : ℕ)
    (center : distance v = distance w + offset)
    (forward : ∀ u, v ∈ neighbors u →
      w ∈ neighbors (shift u) ∧ distance u = distance (shift u) + offset)
    (backward : ∀ q, w ∈ neighbors q →
      ∃ u, v ∈ neighbors u ∧ distance u = distance q + offset)
    (reduced : BellmanAt distance w) : BellmanAt distance v := by
  rcases reduced with ⟨hz, hstep, hdown⟩
  have nonzero : distance w ≠ 0 := fun h => reducedNotSeed (hz.mp h)
  refine ⟨⟨fun h => False.elim ?_, fun h => False.elim (notSeed h)⟩, ?_, ?_⟩
  · omega
  · intro u hu
    obtain ⟨edge, eq⟩ := forward u hu
    have bound := hstep (shift u) edge
    omega
  · intro _
    obtain ⟨q, edge, eq⟩ := hdown reducedNotSeed
    obtain ⟨u, hu, hdist⟩ := backward q edge
    exact ⟨u, hu, by omega⟩

/-- A finite check propagates if every other vertex reduces to a smaller one. -/
theorem bellman_of_reduction (distance : Vertex → ℕ) (rank : Vertex → ℕ)
    (base : Vertex → Prop)
    (checked : ∀ v, base v → BellmanAt distance v)
    (reduce : ∀ v, ¬ base v →
      ∃ w, rank w < rank v ∧ (BellmanAt distance w → BellmanAt distance v)) :
    ∀ v, BellmanAt distance v := by
  intro v
  induction v using WellFounded.induction (measure rank).wf with
  | h v ih =>
    by_cases hv : base v
    · exact checked v hv
    · obtain ⟨w, smaller, lift⟩ := reduce v hv
      exact lift (ih w smaller)

#print axioms bellman_of_translation
#print axioms bellman_of_reduction

end A299898
