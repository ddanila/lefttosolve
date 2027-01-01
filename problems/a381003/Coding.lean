import Values

/-!
# Coding the space of all continuations

Read one natural number at each first genuinely free position.
Every rank is available. The next free position goes strictly up.
-/

namespace A381003
open OMA.S_oeis_a381003
open Std (HashMap)

abbrev Stream := ℕ → ℕ
abbrev Branch (m : Map) := {b : Stream // Valid b ∧ Fits m b}

structure Node extends Seed where
  clean : bad m = none

def Seed.node (s : Seed) : Node :=
  let out := propagate s.m
  have ok : out.isSome := (propagate_iff s.zero).mpr s.possible
  have e : propagate s.m = some (out.get ok) := (Option.some_get ok).symm
  ⟨⟨out.get ok,run_mem 0 s.zero e,(run_sound s.zero e).1⟩,output_closed e⟩

lemma Seed.node_iff (s : Seed) {b : Stream} (v : Valid b) : Fits s.node.m b ↔ Fits s.m b := by
  have ok := (propagate_iff s.zero).mpr s.possible
  exact run_forced s.zero (Option.some_get ok).symm v

namespace Node
variable (s : Node)

theorem hole : ∃ i : ℕ, i ∉ s.m := by
  obtain ⟨n,h⟩ := Finset.exists_nat_subset_range s.m.keys.toFinset
  exact ⟨n,fun e => (lt_irrefl n) (Finset.mem_range.mp (h
    (List.mem_toFinset.mpr (HashMap.mem_keys.mpr e))))⟩

def gap := Nat.find s.hole

lemma free : s.gap ∉ s.m := Nat.find_spec s.hole

lemma earlier {i : ℕ} (h : i < s.gap) : i ∈ s.m :=
  of_not_not (Nat.find_min s.hole h)

lemma done : propagate s.m = some s.m := by
  simp [propagate,run,s.clean]

def allowed (d : ℕ) := s.test s.gap d = true

instance : DecidablePred s.allowed := fun _ => inferInstanceAs (Decidable (_ = true))

theorem inf : (Set.ofPred s.allowed).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨a + cutoff s.m s.gap + 1,?_,by omega⟩
  exact (s.test_iff _ s.free _).mpr (cofinite s.zero s.done s.free (by omega))

def rank (d : ℕ) := Nat.count s.allowed d

lemma exists_rank (r : ℕ) : ∃ d, s.allowed d ∧ s.rank d = r := by
  exact ⟨Nat.nth s.allowed r,Nat.nth_mem_of_infinite s.inf r,
    Nat.count_nth (fun hf => (s.inf hf).elim)⟩

def pick (r : ℕ) := Nat.find (s.exists_rank r)

lemma spec (r : ℕ) : s.allowed (s.pick r) ∧ s.rank (s.pick r) = r :=
  Nat.find_spec (s.exists_rank r)

lemma pick_eq (r : ℕ) : s.pick r = Nat.nth s.allowed r := by
  have q := Nat.nth_count (s.spec r).1
  change Nat.nth s.allowed (s.rank (s.pick r)) = _ at q
  exact ((congrArg (Nat.nth s.allowed) (s.spec r).2).symm.trans q).symm

lemma increasing : StrictMono s.pick := by
  intro x y h
  rw [s.pick_eq,s.pick_eq]
  exact Nat.nth_strictMono s.inf h

lemma pick_rank {d : ℕ} (hd : s.allowed d) : s.pick (s.rank d) = d := by
  rw [pick_eq]
  exact Nat.nth_count hd

def next (r : ℕ) : Node :=
  let m := s.m.insert s.gap (s.pick r)
  have z : 0 ∈ m := by simp [m,s.zero]
  have ok : Ext m := (propagate_iff z).mp (s.spec r).1
  Seed.node ⟨m,z,ok⟩

theorem next_iff {b : Stream} (v : Valid b) (r : ℕ) :
    Fits (s.next r).m b ↔ Fits s.m b ∧ b s.gap = s.pick r := by
  unfold next
  exact (Seed.node_iff _ v).trans (advance s.free)

theorem next_all (r i : ℕ) (h : i ∈ s.m ∨ i = s.gap) : i ∈ (s.next r).m := by
  let m := s.m.insert s.gap (s.pick r)
  have z : 0 ∈ m := by simp [m,s.zero]
  have ok : (propagate m).isSome := (s.spec r).1
  have mem : i ∈ m := by simp [m]; tauto
  exact run_mem _ mem (Option.some_get ok).symm

theorem gap_lt (r : ℕ) : s.gap < (s.next r).gap := by
  by_contra! h
  apply (s.next r).free
  apply s.next_all
  rcases Nat.lt_or_eq_of_le h with e|e
  · exact .inl (s.earlier e)
  exact .inr e

variable (x : Stream)

def path : ℕ → Node
  | 0 => s
  | n+1 => (path n).next (x n)

theorem before (n : ℕ) : n ≤ (s.path x n).gap := by
  induction n with
  | zero => omega
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt ((s.path x n).gap_lt _))

def decode (n : ℕ) := get (s.path x (n+1)).m n

theorem nested {b : Stream} (v : Valid b) {j n : ℕ} (h : j ≤ n)
    (t : Fits (s.path x n).m b) : Fits (s.path x j).m b := by
  induction n, h using Nat.le_induction with
  | base => exact t
  | succ n _ ih =>
    rw [path] at t
    exact ih ((((s.path x n).next_iff v _).mp t).1)

theorem approx (n : ℕ) :
    ∃ b, Valid b ∧ Fits s.m b ∧ ∀ j ≤ n, b j = s.decode x j := by
  obtain ⟨b,v,t⟩ := (s.path x (n+1)).possible
  refine ⟨b,v,s.nested x v (Nat.zero_le _) t,fun j h => ?_⟩
  exact s.nested x v (Nat.succ_le_succ h) t j
    ((s.path x (j+1)).earlier (by have := s.before x (j+1); omega))

theorem valid : Valid (s.decode x) := by
  have z : s.decode x 0 = 0 := by
    obtain ⟨_,v,_,p⟩ := s.approx x 0
    exact (p 0 le_rfl).symm.trans v.1
  refine ⟨z,fun n h => ?_⟩
  obtain ⟨b,v,_,p⟩ := s.approx x (n+s.decode x n)
  obtain ⟨pos,eq⟩ := v.2 n h
  rw [OMA.R_oeis_a381003_R1.shift_eq v.1,p n (by omega),p _ (by omega),p _ le_rfl] at eq
  rw [OMA.R_oeis_a381003_R1.shift_eq z]
  exact ⟨by rwa [← p n (by omega)],eq⟩

theorem fits (n : ℕ) : Fits (s.path x n).m (s.decode x) := by
  intro i hi
  obtain ⟨b,v,t⟩ := (s.path x (max n (i+1))).possible
  have tv := s.nested x v (le_max_left _ _) t
  have td := s.nested x v (le_max_right _ _) t
  exact (td i ((s.path x (i+1)).earlier (by have := s.before x (i+1); omega))).symm.trans (tv i hi)

theorem at_gap (n : ℕ) :
    s.decode x (s.path x n).gap = (s.path x n).pick (x n) := by
  have t := s.fits x (n+1)
  rw [path] at t
  exact (((s.path x n).next_iff (s.valid x) _).mp t).2

def readPath (b : Stream) : ℕ → Node
  | 0 => s
  | n+1 =>
    let k := readPath b n
    k.next (k.rank (b k.gap))

def encode (b : Stream) (n : ℕ) :=
  let k := s.readPath b n
  k.rank (b k.gap)

theorem read_encode (b : Stream) (n : ℕ) :
    s.path (s.encode b) n = s.readPath b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,ih]
    rfl

theorem read_fits {b : Stream} (v : Valid b) (t : Fits s.m b) (n : ℕ) :
    Fits (s.readPath b n).m b := by
  induction n with
  | zero => exact t
  | succ n ih =>
    let k := s.readPath b n
    have d : k.allowed (b k.gap) := (k.test_iff _ k.free _).mpr ⟨b,v,ih,rfl⟩
    exact (k.next_iff v _).mpr ⟨ih,(k.pick_rank d).symm⟩

theorem decode_encode {b : Stream} (v : Valid b) (t : Fits s.m b) :
    s.decode (s.encode b) = b := by
  funext i
  have p := s.read_fits v t (i+1)
  rw [← s.read_encode b] at p
  have lt := s.before (s.encode b) (i+1)
  exact (p i ((s.path _ _).earlier lt)).symm

theorem read_decode (n : ℕ) : s.readPath (s.decode x) n = s.path x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readPath,ih,path]
    rw [s.at_gap,((s.path x n).spec (x n)).2]

theorem encode_decode : s.encode (s.decode x) = x := by
  funext n
  unfold encode
  rw [s.read_decode]
  dsimp only
  rw [s.at_gap]
  exact ((s.path x n).spec _).2

lemma path_eq {x y : Stream} (n : ℕ) (h : ∀ i < n, x i = y i) :
    s.path x n = s.path y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih (fun i e => h i (by omega)),h n (by omega)]

lemma agree {x y : Stream} {n i : ℕ} (h : ∀ j < n, x j = y j) (hi : i < (s.path x n).gap) :
    s.decode x i = s.decode y i := by
  have mem := (s.path x n).earlier hi
  have t := s.fits y n
  rw [← s.path_eq n h] at t
  exact (s.fits x n i mem).trans (t i mem).symm

theorem first_difference {x y : Stream} {n : ℕ}
    (h : ∀ i < n, x i = y i) (lt : x n < y n) :
    (∀ i < (s.path x n).gap, s.decode x i = s.decode y i) ∧
      s.decode x (s.path x n).gap < s.decode y (s.path x n).gap := by
  refine ⟨fun _ hi => s.agree h hi,?_⟩
  rw [s.at_gap,s.path_eq n h,s.at_gap]
  exact (s.path y n).increasing lt

open Filter Topology

lemma local_map {X : Type} [TopologicalSpace X] {f : X → Stream}
    (h : ∀ x n, ∀ᶠ y in 𝓝 x, f y n = f x n) : Continuous f := by
  apply continuous_pi
  intro i
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto (fun y => f y i) (𝓝 x) (𝓝 (f x i))
  rw [nhds_discrete ℕ, tendsto_pure]
  exact h x i

theorem continuous_decode : Continuous s.decode := by
  apply local_map
  intro a i
  have h : ∀ᶠ b : Stream in 𝓝 a, ∀ j ∈ Finset.range (i+1), b j = a j := by
    apply (Finset.eventually_all _).mpr
    intro j _
    have c := (continuous_apply (A := fun _ : ℕ => ℕ) j).continuousAt (x := a)
    simpa only [ContinuousAt,nhds_discrete ℕ,tendsto_pure] using c
  filter_upwards [h] with b hb
  exact s.agree (n := i+1) (fun j e => hb j (Finset.mem_range.mpr e)) (s.before b (i+1))

lemma local_readPath (b : Stream) (n : ℕ) :
    ∀ᶠ c : Stream in 𝓝 b, s.readPath c n = s.readPath b n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    have h : ∀ᶠ c : Stream in 𝓝 b, c (s.readPath b n).gap = b (s.readPath b n).gap := by
      have g : Continuous (fun c : Stream => c (s.readPath b n).gap) := continuous_apply _
      simpa only [ContinuousAt,nhds_discrete ℕ,tendsto_pure] using (g.continuousAt (x := b))
    filter_upwards [ih,h] with c hc e
    rw [readPath,readPath,hc]
    rw [e]

theorem continuous_encode : Continuous s.encode := by
  apply local_map
  intro b n
  have h : ∀ᶠ c : Stream in 𝓝 b, c (s.readPath b n).gap = b (s.readPath b n).gap := by
    have g : Continuous (fun c : Stream => c (s.readPath b n).gap) := continuous_apply _
    simpa only [ContinuousAt,nhds_discrete ℕ,tendsto_pure] using (g.continuousAt (x := b))
  filter_upwards [s.local_readPath b n,h] with c hc e
  unfold encode
  rw [hc]
  dsimp only
  rw [e]

end Node

open Topology

/-- Baire space parametrizes all valid continuations of a compatible seed. -/
def Seed.coding (s : Seed) : Stream ≃ₜ Branch s.m where
  toFun x := ⟨s.node.decode x,s.node.valid x,
    (s.node_iff (s.node.valid x)).mp (s.node.fits x 0)⟩
  invFun b := s.node.encode b.val
  left_inv := s.node.encode_decode
  right_inv b := Subtype.ext (s.node.decode_encode b.property.1
    ((s.node_iff b.property.1).mpr b.property.2))
  continuous_toFun := s.node.continuous_decode.subtype_mk _
  continuous_invFun := s.node.continuous_encode.comp continuous_subtype_val

theorem Seed.coding_zero (s : Seed) : (s.coding (fun _ => 0)).val = s.seq := by
  let z : Stream := fun _ => 0
  rw [s.characterize]
  refine ⟨(s.coding z).property.1,(s.coding z).property.2,?_⟩
  intro b v t n h
  let k := s.node
  let a := k.encode b
  have q : k.decode a = b := k.decode_encode v ((s.node_iff v).mpr t)
  change k.decode z n ≤ b n
  change ∀ j < n, k.decode z j = b j at h
  by_cases e : z = a
  · rw [e,q]
  have diff : ∃ i, z i ≠ a i := Function.ne_iff.mp e
  let j := Nat.find diff
  have d : z j < a j := Nat.pos_of_ne_zero (Ne.symm (Nat.find_spec diff))
  have p := k.first_difference (n := j)
    (fun i hi => of_not_not (Nat.find_min diff hi)) d
  rw [q] at p
  rcases lt_trichotomy n (k.path z j).gap with lt|eq|gt
  · exact (p.1 _ lt).le
  · rw [eq]; exact p.2.le
  · exact ((h _ gt).not_lt p.2).elim

theorem all_zero : (emptySeed.coding (fun _ => 0)).val = term :=
  emptySeed.coding_zero


end A381003

#print axioms A381003.Seed.coding
#print axioms A381003.Node.first_difference
#print axioms A381003.Seed.coding_zero
#print axioms A381003.all_zero
