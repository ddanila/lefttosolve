import Bitmap

namespace Delacorte.Compatible

/-- Keep at most extra + 1 distinct masks in increasing cost order. -/
def prefixIndex : ℕ → ℕ → List Row → Index
  | _, f, [] => ⟨[], f⟩
  | 0, _, r :: _ => ⟨[r], r.2⟩
  | k+1, f, r :: rs =>
    let t := prefixIndex k f (rs.filter fun a => a.1 != r.1)
    ⟨r :: t.rows, t.fallback⟩

theorem prefix_spec (extra f lo : ℕ) (rs : List Row) (ord : Ordered f rs)
    (lf : lo ≤ f) (lb : ∀ a ∈ rs, lo ≤ a.2) :
    let t := prefixIndex extra f rs
    Ordered t.fallback t.rows ∧ (∀ a ∈ rs, Covers t a) ∧
      lo ≤ t.fallback ∧ ∀ a ∈ t.rows, lo ≤ a.2 := by
  induction extra generalizing lo rs with
  | zero =>
    cases rs with
    | nil => simp [prefixIndex, Ordered, lf]
    | cons r rs =>
      have h := (List.pairwise_cons.mp ord.1).1
      have l := lb r (by simp)
      simp [prefixIndex, Ordered, Covers, l]
      exact fun x y ha => Or.inl (h (x,y) ha)
  | succ k ih =>
    cases rs with
    | nil => simp [prefixIndex, Ordered, lf]
    | cons r rs =>
      let rest := rs.filter fun a => a.1 != r.1
      have sub (a : Row) (ha : a ∈ rest) := (List.mem_filter.mp ha).1
      obtain ⟨h, p⟩ := List.pairwise_cons.mp ord.1
      have o : Ordered f rest :=
        ⟨p.filter _, fun a ha => ord.2 a (List.mem_cons_of_mem _ (sub a ha))⟩
      obtain ⟨s,c,b,d⟩ := ih r.2 rest o (ord.2 r (by simp)) (fun a ha => h a (sub a ha))
      have l := lb r (by simp)
      simp only [prefixIndex, Ordered, List.pairwise_cons, List.forall_mem_cons]
      refine ⟨⟨⟨d,s.1⟩,b,s.2⟩, ⟨Or.inr ⟨_,le_rfl,by simp⟩,?_⟩,l.trans b,l,
        fun a ha => l.trans (d a ha)⟩
      intro a ha
      by_cases e : a.1 = r.1
      · exact Or.inr ⟨r.2,h a ha,by simp [e]⟩
      rcases c a (List.mem_filter.mpr ⟨ha,by simp [e]⟩) with z | ⟨w,hw,hm⟩
      · exact Or.inl z
      exact Or.inr ⟨w,hw,List.mem_cons_of_mem _ hm⟩

def cheaper (a b : Row) := decide (a.2 ≤ b.2)

def prepare (budget low : ℕ) (rows : List Row) :=
  ((rows.filter fun r => decide (r.2 ≤ budget)).map
    fun r => (r.1 &&& low, r.2)).mergeSort cheaper

theorem prepared (budget low : ℕ) (rows : List Row) :
    Ordered (budget + 1) (prepare budget low rows) := by
  constructor
  · unfold prepare
    have tr : ∀ a b c, cheaper a b = true → cheaper b c = true → cheaper a c = true := by
      simp only [cheaper, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have tot : ∀ a b, (cheaper a b || cheaper b a) = true := by
      simp only [cheaper, Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    simpa only [cheaper, decide_eq_true_eq] using List.pairwise_mergeSort tr tot
      ((rows.filter fun r => decide (r.2 ≤ budget)).map fun r => (r.1 &&& low, r.2))
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp ha)
    exact (of_decide_eq_true (List.mem_filter.mp hr).2).trans (Nat.le_succ _)

theorem table_survives {ι : Type} [Fintype ι] (rows : ι → List Row) (choice : ι → Row)
    (extra low bytes used cheap loss penalty budget : ℕ)
    (fit : used < 256^bytes) (mem : ∀ i, choice i ∈ rows i)
    (free : ∀ i, used &&& ((choice i).1 &&& low) = 0)
    (hle : cheap ≤ loss)
    (feasible : loss + (∑ i, (choice i).2) + penalty ≤ budget) :
    cheap + (∑ i, price bytes used
      (prefixIndex extra (budget+1) (prepare budget low (rows i)))) ≤ budget := by
  have spec (i : ι) := prefix_spec extra (budget+1) 0 _ (prepared budget low (rows i))
    (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  apply bitmap_survives _ (fun i => ((choice i).1 &&& low, (choice i).2))
    bytes used cheap loss penalty budget fit (fun i => (spec i).1) _ free hle feasible
  intro i
  apply (spec i).2.1
  apply List.mem_mergeSort.mpr
  refine List.mem_map.mpr ⟨choice i, List.mem_filter.mpr ⟨mem i, decide_eq_true ?_⟩, rfl⟩
  have h : (choice i).2 ≤ ∑ j, (choice j).2 :=
    Finset.single_le_sum (f := fun j => (choice j).2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

example : (prefixIndex 1 11 (prepare 10 255 [(2,8),(257,4),(1,3),(4,9)])).fallback = 8 := by
  simp [prepare, List.mergeSort, cheaper]
  decide +kernel
example : (prefixIndex 2 11 (prepare 10 255 [(2,8),(257,4),(1,3),(4,12)])).fallback = 11 := by
  simp [prepare, List.mergeSort, cheaper]
  decide +kernel

#print axioms table_survives
end Delacorte.Compatible
