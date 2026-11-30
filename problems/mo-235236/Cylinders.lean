import Mathlib

open Set Filter Topology

namespace LeftToSolve.MO235236

private abbrev SequenceSpace (ι : Type*) := ι → OnePoint ℕ

private structure Cylinder (ι : Type*) where
  coordinates : Finset ι
  values : ι → ℕ

private def Cylinder.points {ι : Type*} (C : Cylinder ι) : Set (SequenceSpace ι) :=
  {x | ∀ i ∈ C.coordinates, x i = (C.values i : OnePoint ℕ)}

private theorem Cylinder.nonempty {ι : Type*} (C : Cylinder ι) : C.points.Nonempty :=
  ⟨fun i => (C.values i : OnePoint ℕ), fun _ _ => rfl⟩

private theorem Cylinder.isOpen {ι : Type*} (C : Cylinder ι) : IsOpen C.points := by
  have hopen (n : ℕ) : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa only [Set.image_singleton] using OnePoint.isOpen_image_coe.mpr
      (isOpen_discrete ({n} : Set ℕ))
  have heq : C.points = ⋂ i ∈ (C.coordinates : Set ι),
      (fun x : SequenceSpace ι => x i) ⁻¹' ({(C.values i : OnePoint ℕ)} : Set _) := by
    ext x
    simp [Cylinder.points]
  rw [heq]
  exact C.coordinates.finite_toSet.isOpen_biInter
    (fun i _ => (hopen (C.values i)).preimage (continuous_apply i))

private theorem exists_cylinder {ι : Type*} (U : Set (SequenceSpace ι))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C : Cylinder ι, C.points ⊆ U := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hnhds := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨coordinates, neighborhoods, hmem, hsub⟩ := hnhds
  have h (i : ι) : ∃ n : ℕ, (n : OnePoint ℕ) ∈ neighborhoods i :=
    OnePoint.denseRange_coe.mem_nhds (hmem i)
  choose values hvalues using h
  refine ⟨⟨coordinates, values⟩, ?_⟩
  intro y hy
  exact hsub fun i hi => by
    change y i ∈ neighborhoods i
    rw [hy i hi]
    exact hvalues i

private theorem Cylinder.values_eq {ι : Type*} {C D : Cylinder ι}
    (h : D.points ⊆ C.points) {i : ι} (hi : i ∈ C.coordinates) :
    (D.values i : OnePoint ℕ) = (C.values i : OnePoint ℕ) :=
  h (show (fun j => (D.values j : OnePoint ℕ)) ∈ D.points from fun _ _ => rfl) i hi

private theorem exists_points_in_dense_opens {ι : Type*} (hι : ¬ Countable ι)
    (U : Set (SequenceSpace ι)) (hU : IsOpen U) (hne : U.Nonempty)
    (V : ℕ → Set (SequenceSpace ι)) (hVo : ∀ n, IsOpen (V n))
    (hVd : ∀ n, Dense (V n)) :
    ∃ x y : SequenceSpace ι, x ∈ U ∩ (⋂ n, V n) ∧ y ∈ U ∩ (⋂ n, V n) ∧
      (∀ i, x i ≠ OnePoint.infty) ∧ ∃ i, y i = OnePoint.infty := by
  classical
  obtain ⟨first, hfirst⟩ := exists_cylinder U hU hne
  have next (n : ℕ) (C : Cylinder ι) :
      ∃ D : Cylinder ι, D.points ⊆ C.points ∩ V n := by
    apply exists_cylinder _ (C.isOpen.inter (hVo n))
    simpa [inter_comm] using (hVd n).inter_open_nonempty C.points C.isOpen C.nonempty
  choose step hstep using next
  let C : ℕ → Cylinder ι := Nat.rec first fun n previous => step n previous
  have hs (n : ℕ) : (C (n + 1)).points ⊆ (C n).points ∩ V n := hstep n (C n)
  have hanti : Antitone (fun n => (C n).points) :=
    antitone_nat_of_succ_le fun n => (hs n).trans inter_subset_left
  let used : Set ι := ⋃ n : ℕ, ((C n).coordinates : Set ι)
  have hused : used.Countable :=
    countable_iUnion fun n => (C n).coordinates.finite_toSet.countable
  obtain ⟨spare, hspare⟩ : ∃ i, i ∉ used := by
    by_contra! h
    exact hι (Set.countable_univ_iff.mp (by simpa [Set.eq_univ_of_forall h] using hused))
  have occurrence (i : ι) (hi : i ∈ used) : ∃ n, i ∈ (C n).coordinates := by
    simpa [used] using hi
  let x : SequenceSpace ι := fun i =>
    if hi : i ∈ used then ((C (occurrence i hi).choose).values i : OnePoint ℕ) else (0 : ℕ)
  have hx (n : ℕ) : x ∈ (C n).points := by
    intro i hi
    have hu : i ∈ used := mem_iUnion.mpr ⟨n, hi⟩
    rw [show x i = ((C (occurrence i hu).choose).values i : OnePoint ℕ) by simp [x, hu]]
    let k := (occurrence i hu).choose
    have hk : i ∈ (C k).coordinates := (occurrence i hu).choose_spec
    rcases le_total n k with h | h
    · exact Cylinder.values_eq (hanti h) hi
    · exact (Cylinder.values_eq (hanti h) hk).symm
  let y : SequenceSpace ι := fun i => if i = spare then OnePoint.infty else x i
  have hy (n : ℕ) : y ∈ (C n).points := by
    intro i hi
    have hin : i ∈ used := mem_iUnion.mpr ⟨n, hi⟩
    have hne' : i ≠ spare := fun eq => hspare (eq ▸ hin)
    simpa [y, hne'] using hx n i hi
  have hboth (z : SequenceSpace ι) (hz : ∀ n, z ∈ (C n).points) :
      z ∈ U ∩ (⋂ n, V n) :=
    ⟨hfirst (hz 0), mem_iInter.mpr fun n => (hs n (hz (n + 1))).2⟩
  refine ⟨x, y, hboth x hx, hboth y hy, ?_, spare, by simp [y]⟩
  intro i
  by_cases hi : i ∈ used <;> simp [x, hi]

theorem allCoordinatesFinite_not_borel {ι : Type*} (hι : ¬ Countable ι) :
    ¬ @MeasurableSet (SequenceSpace ι) (borel (SequenceSpace ι))
      {x | ∀ i, x i ≠ OnePoint.infty} := by
  classical
  borelize (SequenceSpace ι)
  intro h
  obtain ⟨U, hU, hEq⟩ := h.residualEq_isOpen
  have residualEq : {x : SequenceSpace ι | (∀ i, x i ≠ OnePoint.infty) ↔ x ∈ U}
      ∈ residual (SequenceSpace ι) := by
    filter_upwards [hEq] with x hx
    exact Iff.of_eq hx
  obtain ⟨S, hSo, hSd, hSc, hS⟩ := mem_residual_iff.mp residualEq
  obtain ⟨V, hV⟩ := (hSc.insert univ).exists_eq_range (Set.insert_nonempty _ _)
  have hVm (n : ℕ) : V n ∈ insert univ S := hV ▸ mem_range_self n
  have hVo (n : ℕ) : IsOpen (V n) := by
    rcases (mem_insert_iff.mp (hVm n)) with he | hm
    · simp [he]
    · exact hSo _ hm
  have hVd (n : ℕ) : Dense (V n) := by
    rcases (mem_insert_iff.mp (hVm n)) with he | hm
    · simp [he]
    · exact hSd _ hm
  have agree {x : SequenceSpace ι} (hx : x ∈ ⋂ n, V n) :
      (∀ i, x i ≠ OnePoint.infty) ↔ x ∈ U := by
    apply hS
    apply mem_sInter.mpr
    intro W hW
    have hr : W ∈ range V := hV.symm ▸ mem_insert_of_mem _ hW
    obtain ⟨n, rfl⟩ := hr
    exact mem_iInter.mp hx n
  by_cases hn : U.Nonempty
  · obtain ⟨_, y, _, hy, _, i, hi⟩ :=
      exists_points_in_dense_opens hι U hU hn V hVo hVd
    exact ((agree hy.2).mpr hy.1 i) hi
  · obtain ⟨x, _, hx, _, hall, _⟩ :=
      exists_points_in_dense_opens hι univ isOpen_univ univ_nonempty V hVo hVd
    exact hn ⟨x, (agree hx.2).mp hall⟩

end LeftToSolve.MO235236
