import BimoduleExtDegrees

namespace MO300462

/-- At each endpoint other than zero, the only nonzero terms are an adjacent pair. -/
def rightEndpointDegree (j : Vertex) : ℕ := ![0, 0, 0, 1, 2, 2, 3] j

theorem right_resolution_endpoint_support (p : ResolutionIndex) (j : Vertex) :
    Allowed (rightResolutionVertex p) j ↔
      if j.val = 0 then p.val = 0 else
        p.val = rightEndpointDegree j ∨ p.val = rightEndpointDegree j + 1 :=
  (show ∀ p : ResolutionIndex, ∀ j : Vertex,
    Allowed (rightResolutionVertex p) j ↔
      if j.val = 0 then p.val = 0 else
        p.val = rightEndpointDegree j ∨ p.val = rightEndpointDegree j + 1 by decide) p j

def leftEndpointDegree (i : Vertex) : ℕ := rightEndpointDegree i.rev

theorem left_resolution_endpoint_support (q : ResolutionIndex) (i : Vertex) :
    Allowed i (leftResolutionVertex q) ↔
      if i.val = 6 then q.val = 0 else
        q.val = leftEndpointDegree i ∨ q.val = leftEndpointDegree i + 1 :=
  (show ∀ q : ResolutionIndex, ∀ i : Vertex,
    Allowed i (leftResolutionVertex q) ↔
      if i.val = 6 then q.val = 0 else
        q.val = leftEndpointDegree i ∨ q.val = leftEndpointDegree i + 1 by decide) q i

theorem right_resolution_adjacent (p q : ResolutionIndex) (hp : p.val + 1 = q.val) :
    Allowed (rightResolutionVertex p) (rightResolutionVertex q) :=
  (show ∀ p q : ResolutionIndex, p.val + 1 = q.val →
    Allowed (rightResolutionVertex p) (rightResolutionVertex q) by decide) p q hp

theorem left_resolution_adjacent (p q : ResolutionIndex) (hp : p.val + 1 = q.val) :
    Allowed (leftResolutionVertex q) (leftResolutionVertex p) :=
  (show ∀ p q : ResolutionIndex, p.val + 1 = q.val →
    Allowed (leftResolutionVertex q) (leftResolutionVertex p) by decide) p q hp

theorem right_resolution_two_steps (p q : ResolutionIndex) (hp : p.val + 2 = q.val) :
    ¬ Allowed (rightResolutionVertex p) (rightResolutionVertex q) :=
  (show ∀ p q : ResolutionIndex, p.val + 2 = q.val →
    ¬ Allowed (rightResolutionVertex p) (rightResolutionVertex q) by decide) p q hp

theorem left_resolution_two_steps (p q : ResolutionIndex) (hp : p.val + 2 = q.val) :
    ¬ Allowed (leftResolutionVertex q) (leftResolutionVertex p) :=
  (show ∀ p q : ResolutionIndex, p.val + 2 = q.val →
    ¬ Allowed (leftResolutionVertex q) (leftResolutionVertex p) by decide) p q hp

end MO300462
