import TraceRigidity

/-! Exact transport and continuation on finite windows. -/
namespace WindowGlue263
open Finset Frontier263 Seed263 ReducedSeries263 Expansion263

def reserve (b X : ℕ → ℕ) (i : ℕ) := b i * X i - X (i+1)

variable {b c X Y : ℕ → ℕ} {n k t : ℕ}

theorem transport (h : window b X n k) {j : ℕ} (nj : n ≤ j) (jk : j < n+k) :
    0 < reserve b X j ∧ reserve b X (j+1) = b j * reserve b X j := by
  obtain ⟨x,p,lt,_,_,e⟩ := h.1.2 j nj jk
  have big := Nat.le_mul_of_pos_right (b j) x
  have l : X (j+1) ≤ b j * X j := by omega
  have a : b j*X j = reserve b X j + X (j+1) := (Nat.sub_add_cancel l).symm
  have d : b (j+1)*X (j+1) = b j*reserve b X j + X (j+2) := by
    linear_combination (norm := ring) e + b j*a
  unfold reserve at *
  rw [d,Nat.add_sub_cancel]
  exact ⟨by omega,rfl⟩

theorem nested (h : window b X n k) {i j : ℕ} (ni : n ≤ i) (ij : i ≤ j) (jk : j ≤ n+k) :
    reserve b X j = reserve b X i * ∏ l ∈ Ico i j, b l := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    rw [(transport h (ni.trans ij) jk).2,prod_Ico_succ_top ij,← mul_assoc,← ih (by omega),mul_comm]

theorem compatible (h : window b X n k) {i j : ℕ} (ni : n ≤ i) (ij : i ≤ j) (jk : j < n+k) :
    b j * X j ≡ X (j+1) [MOD reserve b X i] := by
  have dv : reserve b X i ∣ reserve b X j := ⟨_,nested h ni ij jk.le⟩
  have l := (transport h (ni.trans ij) jk).1
  unfold reserve at l
  have e : b j * X j = reserve b X j + X (j+1) :=
    (Nat.sub_add_cancel (by omega : X (j+1) ≤ b j * X j)).symm
  rw [e]
  simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right (X (j+1))

def key (b X : ℕ → ℕ) (n : ℕ) := (b n,X n,X (n+1))
def seeds (n : ℕ) := range (2*(2^2^n)+1) ×ˢ (range (2^n+1) ×ˢ range (2^n+1))

lemma mem (h : window b X n k) : key b X n ∈ seeds n := by
  have a := (h.1.1 n le_rfl (by omega)).2
  unfold A at a
  have l : b n ≤ 2*(2^2^n) := by
    exact_mod_cast (show (b n:ℝ) ≤ 2*((2^2^n:ℕ):ℝ) by linarith)
  simp only [key,seeds,mem_product,mem_range]
  exact ⟨by omega,by have := h.2.1; omega,by have := h.2.2.1; omega⟩

theorem agree (h : window b X n k) (r : window c Y n t) (same : key b X n = key c Y n)
    {i : ℕ} (ni : n ≤ i) (ik : i ≤ n+k) (it : i ≤ n+t) :
    key b X i = key c Y i := by
  induction i,ni using Nat.le_induction with
  | base => exact same
  | succ i ni ih =>
    have prev := ih (by omega) (by omega)
    simp only [key,Prod.mk.injEq] at prev ⊢
    obtain ⟨e,f,g⟩ := prev
    have a := h.1.2 i ni ik
    have d := r.1.2 i ni it
    obtain ⟨_,l,s⟩ := h.2.2.2 (i+1) (by omega) ik
    obtain ⟨_,v,w⟩ := r.2.2.2 (i+1) (by omega) it
    rw [e,f,g] at a
    rw [g] at l s
    obtain ⟨z,p⟩ := Seed263.single a d l s v w
    exact ⟨z,g,p⟩

/-- A seed surviving every length has a single infinite realization. -/
theorem glue {a : ℕ × ℕ × ℕ}
    (live : ∀ k : ℕ, ∃ b X : ℕ → ℕ, (∀ i, 0 < b i) ∧ window b X n k ∧ key b X n = a) :
    ∃ b X : ℕ → ℕ, (∀ i, 0 < b i) ∧ path b X n ∧ key b X n = a := by
  choose B Z pos win seed using live
  let c (i : ℕ) := B i i
  let Y (i : ℕ) := Z i i
  have same (i j : ℕ) (ni : n ≤ i) (ij : i ≤ n+j) :
      c i = B j i ∧ Y i = Z j i := by
    have h := agree (win i) (win j) ((seed i).trans (seed j).symm) ni (by omega) ij
    simp only [key,Prod.mk.injEq] at h
    exact ⟨h.1,h.2.1⟩
  refine ⟨c,Y,fun i => pos i i,?_,?_⟩
  · intro l
    have h := win (l+2)
    obtain ⟨e,f⟩ := same n (l+2) le_rfl (by omega)
    have g := (same (n+1) (l+2) (by omega) (by omega)).2
    refine ⟨⟨?_,?_⟩,by rw [f]; exact h.2.1,by rw [g]; exact h.2.2.1,?_⟩
    · intro i ni hi
      unfold band
      rw [(same i (l+2) ni (by omega)).1]
      exact h.1.1 i ni (by omega)
    · intro i ni hi
      obtain ⟨a,d⟩ := same i (l+2) ni (by omega)
      obtain ⟨b,w⟩ := same (i+1) (l+2) (by omega) (by omega)
      rw [a,b,d,w,(same (i+2) (l+2) (by omega) (by omega)).2]
      exact h.1.2 i ni (by omega)
    intro i ni hi
    rw [(same i (l+2) ni (by omega)).2,(same (i+1) (l+2) (by omega) (by omega)).2]
    exact h.2.2.2 i ni (by omega)
  unfold key
  obtain ⟨e,f⟩ := same n 1 le_rfl (by omega)
  rw [e,f,(same (n+1) 1 (by omega) le_rfl).2]
  exact seed 1

#print axioms transport
#print axioms nested
#print axioms compatible
#print axioms agree
#print axioms glue
open Aggregate263 Filter Topology Joint263

lemma joined (v : ℕ → ℕ) {a b c d : ℕ} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    Nat.gcd (common v a c) (common v b d) = common v a d := by
  apply Nat.dvd_antisymm
  · apply dvd_gcd_iff.mpr
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    by_cases h : i ≤ c
    · exact (Nat.gcd_dvd_left _ _).trans (commonDvd l h)
    exact (Nat.gcd_dvd_right _ _).trans (commonDvd (by omega) r)
  apply Nat.dvd_gcd
  · exact dvd_gcd_iff.mpr fun i hi =>
      commonDvd (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans cd)
  exact dvd_gcd_iff.mpr fun i hi =>
    commonDvd (ab.trans (mem_Icc.mp hi).1) (mem_Icc.mp hi).2

theorem shared {u v g U : ℕ → ℕ} (h : Orbit b u v g U)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (K s : ℕ) :
    ∀ᶠ a in atTop, ∀ j c d : ℕ, a ≤ j → j ≤ c → c ≤ d → d-a ≤ K*2^a →
      ∀ i ∈ Icc a d, PolynomialGap263.top g u i ^ s <
        Nat.gcd (common v a c) (common v j d) := by
  filter_upwards [TraceRigidity263.scaleBound h lim K s] with a ha j c d l m r len
  rw [joined v l m r]
  exact ha d (by omega) len

#print axioms joined
#print axioms shared
end WindowGlue263
