import Mathlib
-- This fragment follows the merged statement.

namespace MO339464
open OMA.S_mo_339464

/-- Boolean masks use the edge ordering grouped by larger endpoint. -/
def decodeEdges (n mask : ℕ) : Finset (Fin n × Fin n) :=
  (possibleEdges n).filter
    (fun e => mask.testBit (e.2.val * (e.2.val - 1) / 2 + e.1.val))

theorem decode_valid (n mask : ℕ) : decodeEdges n mask ⊆ possibleEdges n :=
  Finset.filter_subset _ _

noncomputable def normalizedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact (possibleEdges n).filter (fun e => G.Adj e.1 e.2)

private theorem normalized_valid {n : ℕ} (G : SimpleGraph (Fin n)) :
    normalizedEdges G ⊆ possibleEdges n := by
  classical
  exact Finset.filter_subset _ _

theorem graph_normalized {n : ℕ} (G : SimpleGraph (Fin n)) : graph (normalizedEdges G) = G := by
  classical
  ext i j
  change (i ≠ j ∧ ((i, j) ∈ normalizedEdges G ∨ (j, i) ∈ normalizedEdges G)) ↔ G.Adj i j
  simp only [normalizedEdges, possibleEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨h.ne, ?_⟩
    rcases lt_or_gt_of_ne h.ne with hij | hji
    · exact Or.inl ⟨hij, h⟩
    · exact Or.inr ⟨hji, h.symm⟩

private def extendAdj {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Bool) :
    Fin (n + 1) → Fin (n + 1) → Prop :=
  Fin.lastCases (Fin.lastCases False fun j => s j)
    (fun i => Fin.lastCases (s i) fun j => G.Adj i j)

def extendGraph {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Bool) :
    SimpleGraph (Fin (n + 1)) where
  Adj := extendAdj G s
  symm.symm := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;>
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [extendAdj, SimpleGraph.adj_comm]
  loopless.irrefl := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [extendAdj]

private def extend_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H)
    (s : Fin n → Bool) :
    extendGraph G s ≃g extendGraph H (fun j => s (e.symm j)) := by
  let f : Fin (n + 1) ≃ Fin (n + 1) :=
    finSuccEquivLast.trans ((Equiv.optionCongr e.toEquiv).trans finSuccEquivLast.symm)
  have fLast : f (Fin.last n) = Fin.last n := by simp [f]
  have fCast (i : Fin n) : f i.castSucc = (e i).castSucc := by simp [f]
  refine { toEquiv := f, map_rel_iff' := ?_ }
  intro i j
  change extendAdj H (fun j => s (e.symm j)) (f i) (f j) ↔ extendAdj G s i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [fLast, fCast, extendAdj, e.map_adj_iff]

private theorem extend_induced {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    G = extendGraph (G.comap Fin.castSucc) (fun i => decide (G.Adj i.castSucc (Fin.last n))) := by
  classical
  ext i j
  change G.Adj i j ↔ extendAdj _ _ i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [extendAdj, SimpleGraph.adj_comm]

private theorem bit_codes_surjective (n : ℕ) (s : Fin n → Bool) :
    ∃ b : Fin (2 ^ n), ∀ i : Fin n, b.val.testBit i.val = s i := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih (fun i => s i.succ)
    refine ⟨⟨Nat.bit (s 0) b.val, ?_⟩, ?_⟩
    · have h := b.isLt
      cases h₀ : s 0 <;> simp [Nat.bit, pow_succ] <;> omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa only [Fin.val_succ, Nat.testBit_bit_succ] using hb j

/-- Coverage of one order follows from checked extensions of the previous order. -/
theorem cover_next {n a b : ℕ} (old : Fin a → ℕ) (next : Fin b → ℕ)
    (hold : ∀ G : SimpleGraph (Fin n), ∃ i, Nonempty (G ≃g graph (decodeEdges n (old i))))
    (hstep : ∀ (i : Fin a) (s : Fin (2 ^ n)), ∃ j,
      Nonempty (extendGraph (graph (decodeEdges n (old i))) (fun v => s.val.testBit v.val) ≃g
        graph (decodeEdges (n + 1) (next j)))) :
    ∀ G : SimpleGraph (Fin (n + 1)), ∃ j, Nonempty (G ≃g graph (decodeEdges (n + 1) (next j))) := by
  classical
  intro G
  obtain ⟨i, ⟨e⟩⟩ := hold (G.comap Fin.castSucc)
  let s (i : Fin n) := decide (G.Adj i.castSucc (Fin.last n))
  obtain ⟨bits, hbits⟩ := bit_codes_surjective n fun j => s (e.symm j)
  obtain ⟨j, ⟨w⟩⟩ := hstep i bits
  have he : G ≃g extendGraph (graph (decodeEdges n (old i))) (fun v => bits.val.testBit v.val) := by
    rw [extend_induced G]
    exact (funext hbits).symm ▸ extend_iso e s
  exact ⟨j, ⟨he.trans w⟩⟩

/-- Test adjacency without constructing a finset of edges. -/
def maskAdj {n : ℕ} (mask : ℕ) (i j : Fin n) : Bool :=
  if i < j then mask.testBit (j.val * (j.val - 1) / 2 + i.val)
  else if j < i then mask.testBit (i.val * (i.val - 1) / 2 + j.val)
  else false

theorem maskAdj_iff {n : ℕ} (mask : ℕ) (i j : Fin n) :
    maskAdj mask i j ↔ (graph (decodeEdges n mask)).Adj i j := by
  change _ ↔ i ≠ j ∧ ((i, j) ∈ decodeEdges n mask ∨ (j, i) ∈ decodeEdges n mask)
  simp only [decodeEdges, possibleEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [maskAdj, h, h.ne, not_lt_of_gt h]
  · simp [maskAdj]
  · simp [maskAdj, h, h.ne.symm, not_lt_of_gt h]

/-- Boolean adjacency after adjoining vertex n with neighbors given by a mask. -/
def extendBit {n : ℕ} (mask incident : ℕ) (i j : Fin (n + 1)) : Bool :=
  Fin.lastCases (Fin.lastCases false fun j => incident.testBit j.val)
    (fun i => Fin.lastCases (incident.testBit i.val) fun j => maskAdj mask i j) i j

theorem extendBit_iff {n : ℕ} (mask incident : ℕ) (i j : Fin (n + 1)) :
    extendBit mask incident i j ↔
      (extendGraph (graph (decodeEdges n mask)) (fun v => incident.testBit v.val)).Adj i j := by
  change _ ↔ extendAdj _ _ i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [extendBit, extendAdj, maskAdj_iff]

/-- A permutation certificate records each image in a three-bit field. -/
def permImage (n code : ℕ) (i : Fin n) : Fin n :=
  ⟨(code >>> (3 * i.val) &&& 7) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private noncomputable def isoOfCheck {n : ℕ} (G H : SimpleGraph (Fin n)) (code : ℕ)
    (hinj : Function.Injective (permImage n code))
    (hadj : ∀ i j, G.Adj (permImage n code i) (permImage n code j) ↔ H.Adj i j) :
    H ≃g G :=
  { toEquiv := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
    map_rel_iff' := fun {i j} => hadj i j }

theorem mask_iso_of_check {n : ℕ} (src target code : ℕ)
    (hinj : Function.Injective (permImage n code))
    (hadj : ∀ i j, maskAdj src (permImage n code i) (permImage n code j) = maskAdj target i j) :
    Nonempty (graph (decodeEdges n src) ≃g graph (decodeEdges n target)) := by
  refine ⟨(isoOfCheck _ _ code hinj (fun i j => ?_)).symm⟩
  rw [← maskAdj_iff, ← maskAdj_iff, hadj]

/-- Test the result of adding one edge. -/
def addBit {n : ℕ} (mask : ℕ) (u v i j : Fin n) : Bool :=
  maskAdj mask i j || decide ((i = u ∧ j = v) ∨ (i = v ∧ j = u))

theorem addBit_iff {n : ℕ} (mask : ℕ) {u v : Fin n} (huv : u < v) (i j : Fin n) :
    addBit mask u v i j ↔ (graph (insert (u, v) (decodeEdges n mask))).Adj i j := by
  change _ ↔ i ≠ j ∧ ((i, j) ∈ insert (u, v) (decodeEdges n mask) ∨
    (j, i) ∈ insert (u, v) (decodeEdges n mask))
  simp only [addBit, Bool.or_eq_true, decide_eq_true_eq, maskAdj_iff, Finset.mem_insert,
    Prod.mk.injEq]
  change ((i ≠ j ∧ ((i, j) ∈ decodeEdges n mask ∨ (j, i) ∈ decodeEdges n mask)) ∨
    (i = u ∧ j = v) ∨ (i = v ∧ j = u)) ↔ _
  have hn := huv.ne
  aesop

theorem addition_iso_of_check {n : ℕ} (src target code : ℕ) {u v : Fin n} (huv : u < v)
    (hinj : Function.Injective (permImage n code))
    (hadj : ∀ i j, addBit src u v (permImage n code i) (permImage n code j) = maskAdj target i j) :
    Nonempty (graph (insert (u, v) (decodeEdges n src)) ≃g graph (decodeEdges n target)) := by
  refine ⟨(isoOfCheck _ _ code hinj (fun i j => ?_)).symm⟩
  rw [← addBit_iff _ huv, ← maskAdj_iff, hadj]

/-- Images of original vertices in the contracted representative. -/
def quotientImage {n : ℕ} (m : ℕ) [NeZero m] (code : ℕ) (i : Fin n) : Fin m :=
  ⟨(code >>> (3 * i.val) &&& 7) % m, Nat.mod_lt _ (NeZero.pos m)⟩

theorem recurrence_of_check {n m : ℕ} [NeZero m] (src plus minus perm quot : ℕ)
    {u v : Fin n} (huv : u < v)
    (hinj : Function.Injective (permImage n perm))
    (hadd : ∀ i j, addBit src u v (permImage n perm i) (permImage n perm j) = maskAdj plus i j)
    (hsurj : ∀ x : Fin m, ∃ i : Fin n, quotientImage m quot i = x)
    (hcollapse : ∀ i j : Fin n, quotientImage m quot i = quotientImage m quot j →
      i = j ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (huveq : quotientImage m quot u = quotientImage m quot v)
    (hpush : ∀ i j : Fin n, maskAdj src i j →
      maskAdj minus (quotientImage m quot i) (quotientImage m quot j))
    (hpull : ∀ x y : Fin m, maskAdj minus x y →
      ∃ i j : Fin n, maskAdj src i j ∧ quotientImage m quot i = x ∧ quotientImage m quot j = y) :
    (chromaticPolynomial (decodeEdges n src)).coeff 1 =
      (chromaticPolynomial (decodeEdges n plus)).coeff 1 +
      (chromaticPolynomial (decodeEdges m minus)).coeff 1 := by
  obtain ⟨e⟩ := addition_iso_of_check src plus perm huv hinj hadd
  have hins := Finset.insert_subset_iff.mpr
    ⟨(by simp [possibleEdges, huv] : (u, v) ∈ possibleEdges n), decode_valid n src⟩
  rw [coefficient_add_contract _ _ u v (decode_valid n src) (decode_valid m minus) huv
    (quotientImage m quot) hsurj hcollapse huveq ?_ ?_,
    polynomial_eq_of_iso hins (decode_valid n plus) e]
  · simpa only [maskAdj_iff] using hpush
  · simpa only [maskAdj_iff] using hpull

/-- Verify a level from the previous level and its own rows. -/
theorem verify_level {n a b : ℕ} (prev : Fin a → ℕ) (next : Fin b → ℕ)
    (prevValue : Fin a → ℤ) (nextValue : Fin b → ℤ)
    (hprev : ∀ i, (chromaticPolynomial (decodeEdges n (prev i))).coeff 1 = prevValue i)
    (hrow : ∀ i,
      (decodeEdges (n + 1) (next i) = possibleEdges (n + 1) ∧ nextValue i = completeLinear (n + 1)) ∨
      ∃ (j : Fin b) (k : Fin a),
        (decodeEdges (n + 1) (next i)).card < (decodeEdges (n + 1) (next j)).card ∧
        (chromaticPolynomial (decodeEdges (n + 1) (next i))).coeff 1 =
          (chromaticPolynomial (decodeEdges (n + 1) (next j))).coeff 1 +
            (chromaticPolynomial (decodeEdges n (prev k))).coeff 1 ∧
        nextValue i = nextValue j + prevValue k) :
    ∀ i, (chromaticPolynomial (decodeEdges (n + 1) (next i))).coeff 1 = nextValue i := by
  intro i
  let bound := (possibleEdges (n + 1)).card
  obtain ⟨d, hd⟩ : ∃ d : ℕ, bound - (decodeEdges (n + 1) (next i)).card = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    rcases hrow i with ⟨hc, hv⟩ | ⟨j, k, hlt, he, hv⟩
    · rw [hv, hc, coefficient_complete]
    · have hbound : (decodeEdges (n + 1) (next j)).card ≤ bound :=
        Finset.card_le_card (decode_valid (n + 1) (next j))
      have hj : bound - (decodeEdges (n + 1) (next j)).card < d := by omega
      rw [he, ih _ hj j rfl, hprev k, hv]

theorem classCount_eq_table {n b : ℕ} (mask : Fin b → ℕ) (value : Fin b → ℤ)
    (hcover : ∀ G : SimpleGraph (Fin n), ∃ i, Nonempty (G ≃g graph (decodeEdges n (mask i))))
    (hval : ∀ i, (chromaticPolynomial (decodeEdges n (mask i))).coeff 1 = value i) :
    classCount n = (Finset.univ.image value).card := by
  classical
  rw [classCount_eq_of_cover n (Finset.univ.image (fun i => decodeEdges n (mask i))) ?_ ?_]
  · simp only [Finset.image_image, Function.comp_def, hval]
  · intro R hR
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
    exact decode_valid _ _
  · intro E _
    obtain ⟨i, hi⟩ := hcover (graph E)
    exact ⟨decodeEdges n (mask i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

def ExtensionCheck (n old incident target code : ℕ) : Prop :=
  (∀ i j : Fin (n + 1), i < j → permImage (n + 1) code i ≠ permImage (n + 1) code j) ∧
  ∀ i j : Fin (n + 1), i < j → extendBit old incident (permImage (n + 1) code i)
    (permImage (n + 1) code j) = maskAdj target i j

instance (n old incident target code : ℕ) : Decidable (ExtensionCheck n old incident target code) := by
  unfold ExtensionCheck
  infer_instance

theorem extension_of_certificate {n old incident target code : ℕ}
    (h : ExtensionCheck n old incident target code) :
    Nonempty (extendGraph (graph (decodeEdges n old)) (fun v => incident.testBit v.val) ≃g
      graph (decodeEdges (n + 1) target)) := by
  have inj : Function.Injective (permImage (n + 1) code) := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (h.1 _ _ hij he).elim
    · exact hij
    · exact (h.1 _ _ hij he.symm).elim
  refine ⟨(isoOfCheck _ _ code inj (fun i j => ?_)).symm⟩
  have forward (i j : Fin (n + 1)) (hij : i < j) :
      (extendGraph (graph (decodeEdges n old)) (fun v => incident.testBit v.val)).Adj
        (permImage (n + 1) code i) (permImage (n + 1) code j) ↔
      (graph (decodeEdges (n + 1) target)).Adj i j := by
    rw [← extendBit_iff, ← maskAdj_iff, h.2 _ _ hij]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact forward i j hij
  · simp
  · exact ⟨fun ha => ((forward j i hij).mp ha.symm).symm,
      fun ha => ((forward j i hij).mpr ha.symm).symm⟩

/-- A row of a coefficient certificate refers to two representatives. -/
structure CertificateRow where
  u : ℕ
  v : ℕ
  added : ℕ
  contracted : ℕ
  permutation : ℕ
  quotient : ℕ
  sectionCode : ℕ
  deriving Inhabited

def arrayAt {α : Type*} [Inhabited α] (block : Array (Array α)) (i : ℕ) : α :=
  ((block[i / 32]?.getD #[])[i % 32]?).getD default

def arrayAtLarge {α : Type*} [Inhabited α] (pages : Array (Array (Array α))) (i : ℕ) : α :=
  arrayAt (pages[i / 512]?.getD #[]) (i % 512)

def certificateIndex (m : ℕ) [NeZero m] (i : ℕ) : Fin m :=
  ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩

def certificateCheck {n a b : ℕ} [NeZero n] [NeZero a] [NeZero b]
    (prev : Fin a → ℕ) (next : Fin b → ℕ) (prevValue : Fin a → ℤ) (nextValue : Fin b → ℤ)
    (row : CertificateRow) (i : Fin b) : Prop :=
  let u := certificateIndex (n + 1) row.u
  let v := certificateIndex (n + 1) row.v
  let j := certificateIndex b row.added
  let k := certificateIndex a row.contracted
  let p := permImage (n + 1) row.permutation
  let q := quotientImage n row.quotient
  let lift := quotientImage (n + 1) row.sectionCode
  if u = v then
    decodeEdges (n + 1) (next i) = possibleEdges (n + 1) ∧ nextValue i = completeLinear (n + 1)
  else
    u < v ∧ (decodeEdges (n + 1) (next i)).card < (decodeEdges (n + 1) (next j)).card ∧
    nextValue i = nextValue j + prevValue k ∧
    (∀ x y, p x = p y → x = y) ∧
    (∀ x y, addBit (next i) u v (p x) (p y) = maskAdj (next j) x y) ∧
    (∀ x, q (lift x) = x) ∧
    (∀ x y, q x = q y → x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ q u = q v ∧
    (∀ x y, maskAdj (next i) x y → maskAdj (prev k) (q x) (q y)) ∧
    (∀ x y, maskAdj (prev k) x y →
      maskAdj (next i) (lift x) (lift y) ∨
      (q v = x ∧ maskAdj (next i) v (lift y)) ∨
      (q v = y ∧ maskAdj (next i) (lift x) v))

instance {n a b : ℕ} [NeZero n] [NeZero a] [NeZero b]
    (prev : Fin a → ℕ) (next : Fin b → ℕ) (prevValue : Fin a → ℤ) (nextValue : Fin b → ℤ)
    (row : CertificateRow) (i : Fin b) :
    Decidable (certificateCheck (n := n) prev next prevValue nextValue row i) := by
  unfold certificateCheck
  infer_instance

theorem verify_checked_level {n a b : ℕ} [NeZero n] [NeZero a] [NeZero b]
    (prev : Fin a → ℕ) (next : Fin b → ℕ) (prevValue : Fin a → ℤ) (nextValue : Fin b → ℤ)
    (rows : Fin b → CertificateRow)
    (hprev : ∀ i, (chromaticPolynomial (decodeEdges n (prev i))).coeff 1 = prevValue i)
    (hcheck : ∀ i, certificateCheck (n := n) prev next prevValue nextValue (rows i) i) :
    ∀ i, (chromaticPolynomial (decodeEdges (n + 1) (next i))).coeff 1 = nextValue i := by
  refine verify_level prev next prevValue nextValue hprev fun i => ?_
  have h := hcheck i
  dsimp only [certificateCheck] at h
  split at h
  · exact Or.inl h
  · rcases h with ⟨hlt, hcard, hval, hinj, hadd, hsection, hcollapse, huveq, hpush, hpull⟩
    refine Or.inr ⟨_, _, hcard,
      recurrence_of_check _ _ _ _ _ hlt (fun _ _ => hinj _ _) hadd (fun x => ⟨_, hsection x⟩)
        hcollapse huveq hpush ?_, hval⟩
    intro x y hxy
    rcases hpull x y hxy with h | ⟨he, h⟩ | ⟨he, h⟩
    · exact ⟨_, _, h, hsection x, hsection y⟩
    · exact ⟨_, _, h, he, hsection y⟩
    · exact ⟨_, _, h, hsection x, he⟩

end MO339464
