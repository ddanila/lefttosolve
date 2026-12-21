import PrimeCollapse

/-! Under the three-unit cap even one suitably chosen active prime
must survive longer than any prescribed exponential in the starting index. -/
namespace SlowLoss263
open Filter Finset Joint263 Budget263

lemma geometric (D : ℕ) (S : Finset ℕ) (ne : S.Nonempty)
    (base : ∀ p ∈ S, D ≤ p)
    (step : ∀ p ∈ S, ∀ q ∈ S, p < q → D*p < q) :
    ∃ p ∈ S, D^S.card ≤ p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let q := S.max' ne
    have mem : q ∈ S := max'_mem _ _
    refine ⟨q,mem,?_⟩
    by_cases small : (S.erase q).Nonempty
    · obtain ⟨p,hp,le⟩ := ih _ (erase_ssubset mem) small
        (fun i hi => base i (mem_of_mem_erase hi))
        (fun i hi j hj => step i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
      obtain ⟨diff,pm⟩ := mem_erase.mp hp
      have l := step p pm q mem (lt_of_le_of_ne (le_max' _ _ pm) diff)
      have e : S.card = (S.erase q).card+1 := (card_erase_add_one mem).symm
      rw [e,pow_succ']
      exact (Nat.mul_le_mul_left D le).trans l.le
    have e := card_erase_add_one mem
    rw [not_nonempty_iff_eq_empty.mp small,card_empty] at e
    rw [← e,zero_add,pow_one]
    exact base q mem

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

lemma source {p : ℕ} (pr : p.Prime) (init : ¬ p ∣ v 0) (m : ℕ) (dv : p ∣ v m) :
    ∃ i < m, p ∣ b i := by
  induction m with
  | zero => exact (init dv).elim
  | succ m ih =>
    have d : p ∣ b m*v m := by rw [(h.move m).2.2]; exact dvd_mul_of_dvd_right dv _
    rcases pr.dvd_mul.mp d with left | right
    · exact ⟨m,by omega,left⟩
    obtain ⟨i,lt,x⟩ := ih right
    exact ⟨i,by omega,x⟩

theorem slow (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3) (B : ℕ) :
    ∀ᶠ m in atTop, Low u m → ∃ p > 3, Nat.Prime p ∧ B^m ≤ p ∧
      ∀ n ≥ m, n-m ≤ B^m → p ∣ v n := by
  let D := (B+1)^2
  filter_upwards [Support263.active h hb large 4,Crowding263.separated h hb cap D,
    Repayment263.elapsed h hb cap,eventually_gt_atTop (8*(D+v 0+10)),
    h.escape.eventually (eventually_gt_atTop 0)] with m count sep cost big up
  intro low
  let S := (v m).primeFactors \ range (m/8)
  have size : m ≤ 2*S.card := by
    have t : (v m).primeFactors ⊆ S ∪ range (m/8) := by
      intro i hi
      by_cases a : i < m/8 <;> simp [S,hi,a]
    have := (card_le_card t).trans (card_union_le _ _)
    rw [card_range] at this
    omega
  have data (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ p ∣ v m ∧ m/8 ≤ p ∧ ∃ i < m, p ∣ b i := by
    obtain ⟨a,c⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primeFactors a
    have d := Nat.dvd_of_mem_primeFactors a
    have l := not_lt.mp (mt mem_range.mpr c)
    exact ⟨pr,d,l,source h pr (fun x => by
      have := Nat.le_of_dvd (h.data 0).2.1 x; omega) m d⟩
  have step (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) (lt : p < q) : D*p < q := by
    obtain ⟨pr,_,l,x⟩ := data p hp
    obtain ⟨qr,_,_,y⟩ := data q hq
    exact sep p q pr qr lt (by nlinarith [show m < 8*(p+1) by omega,show 10 ≤ p by omega]) x y
  obtain ⟨p,hp,le⟩ := geometric D S (card_pos.mp (by omega))
    (fun p hp => by have := (data p hp).2.2.1; omega) step
  obtain ⟨pr,d,l,_⟩ := data p hp
  have ge : B^m ≤ p := calc
    _ ≤ (B+1)^m := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B+1)^(2*S.card) := Nat.pow_le_pow_right (by omega) size
    _ = D^S.card := pow_mul _ _ _
    _ ≤ _ := le
  refine ⟨p,by omega,pr,ge,?_⟩
  intro n mn lim
  by_contra gone
  have c := cost low n mn {p} (by simpa) (by simpa) (by simpa)
  rw [sum_singleton] at c
  have a := (Nat.le_mul_of_pos_left _ up).trans c
  nlinarith [show 10 ≤ p by omega]

#print axioms slow
end SlowLoss263
