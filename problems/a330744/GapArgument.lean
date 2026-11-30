import OMAStatements.S_oeis_a330744

namespace A330744

open OMA.S_oeis_a330744

private theorem next_tau (x : Entry) : tau (next x).2 = tau (doubleShape x.2) := by
  let seed : Entry := (2 * x.1, doubleShape x.2)
  let step (best v : Entry) := if v.1 < best.1 && tau v.2 == tau seed.2 then v else best
  have invariant (ys : List Entry) (best : Entry) (h : tau best.2 = tau seed.2) :
      tau (ys.foldl step best).2 = tau seed.2 := by
    induction ys generalizing best with
    | nil => exact h
    | cons y ys ih =>
      rw [List.foldl_cons]
      apply ih
      unfold step
      split <;> simp_all
  exact invariant _ seed rfl

private theorem tau_double_gt (es : List Nat) : tau es < tau (doubleShape es) := by
  have positive (xs : List Nat) : 0 < tau xs := by
    induction xs with
    | nil => decide
    | cons x xs ih =>
      exact Nat.mul_pos (Nat.succ_pos x) ih
  cases es with
  | nil => decide
  | cons e es =>
    change (e + 1) * tau es < (e + 1 + 1) * tau es
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (positive es)

private theorem right_tau_strict : StrictMono (fun i => tau (right i).2) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  change tau (right i).2 < tau (next (right i)).2
  rw [next_tau]
  exact tau_double_gt _

theorem excluded
    (hleft : [7,4,2,1,1,1,1,1,1] ∈ leftPrefix 1927522396800)
    (h46 : tau (right 46).2 = 6912) (h47 : tau (right 47).2 = 8064) :
    ¬ (type_of% @OMA.S_oeis_a330744.main) := by
  intro h
  obtain ⟨len, hsub⟩ := h 1927522396800
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (hsub.subset hleft)
  have htau : tau (right i).2 = 7680 := by
    rw [hi]
    decide
  by_cases hil : i ≤ 46
  · have hle := right_tau_strict.monotone hil
    change tau (right i).2 ≤ tau (right 46).2 at hle
    omega
  · have hle := right_tau_strict.monotone (show 47 ≤ i by omega)
    change tau (right 47).2 ≤ tau (right i).2 at hle
    omega

end A330744
