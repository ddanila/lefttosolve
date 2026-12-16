import ArithmeticBound
import Mathlib

/-! No fixed modulus blocks the A371511 prefixes in all sufficiently large bases. -/
namespace DigitSieve

private theorem avoid (M A w : ℕ) (hm : 0 < M)
    (ok : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ A → ¬ p ∣ w) :
    ∃ t : ℕ, M.Coprime (A+t*w) := by
  let S := M.primeFactors.filter (fun p => ¬ p ∣ A)
  let t := ∏ p ∈ S, p
  refine ⟨t,Nat.coprime_of_dvd ?_⟩
  intro p hp hM h
  by_cases ha : p ∣ A
  · have hc : p.Coprime t := by
      apply Nat.Coprime.prod_right
      intro q hq
      obtain ⟨mem,no⟩ := Finset.mem_filter.mp hq
      apply hp.coprime_iff_not_dvd.mpr
      intro d
      have eq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors mem)).mp d
      exact no (eq ▸ ha)
    exact ok p hp hM ha (hc.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right ha).mpr h))
  have ht : p ∣ t := Finset.dvd_prod_of_mem id
    (show p ∈ S from Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hM,hm.ne'⟩,ha⟩)
  exact ha ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ht w)).mpr h)

private def value (n D : ℕ) (l tail : List ℕ) :=
  Nat.ofDigits n (D :: (l ++ tail))

private noncomputable def reach (M n D : ℕ) (l tail : List ℕ) : Finset ℕ := by
  classical
  exact (Finset.range M).filter fun a =>
    ∃ v, v.Perm l ∧ value n D v tail % M = a

private theorem hit {M n D : ℕ} {l tail v : List ℕ} (hm : 0 < M) (perm : v.Perm l) :
    value n D v tail % M ∈ reach M n D l tail := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm),v,perm,rfl⟩

private theorem grow (M n D r i : ℕ) (hm : 0 < M) (hn : 1 < n)
    (unit : M.Coprime D) (tail : List ℕ)
    (sum : (D + (List.range' r (2*i)).sum + tail.sum).Coprime (n-1))
    (bad : ∀ v : List ℕ, v.Perm (List.range' r (2*i)) → ¬ M.Coprime (value n D v tail)) :
    i+1 ≤ (reach M n D (List.range' r (2*i)) tail).card := by
  classical
  induction i generalizing tail with
  | zero =>
    exact Finset.card_pos.mpr ⟨_,hit hm (List.Perm.refl _)⟩
  | succ i ih =>
    let l := List.range' r (2*i)
    let x := r+2*i
    let a := [x+1,x]
    let b := [x,x+1]
    let T := a ++ tail
    have eq : List.range' r (2*(i+1)) = l ++ b := by
      rw [show 2*(i+1) = 2*i+1+1 by omega, List.range'_1_concat, List.range'_1_concat]
      simp [l,b,x,add_assoc]
    have ab : a.Perm b := List.Perm.swap _ _ _
    rw [eq] at sum bad ⊢
    have same (v : List ℕ) (pv : v.Perm l) :
        (v ++ a).Perm (l ++ b) := pv.append ab
    have lift (v : List ℕ) : value n D (v ++ a) tail = value n D v T := by
      simp [value,T]
    have prev := ih T (by
      unfold T
      rw [List.sum_append,ab.sum_eq]
      rw [List.sum_append] at sum
      simpa only [add_assoc] using sum) (fun v pv => by
        rw [← lift]; exact bad _ (same v pv))
    let S := reach M n D l T
    let U := reach M n D (l ++ b) tail
    have sub : S ⊆ U := by
      intro z hz
      obtain ⟨v,pv,rfl⟩ := (Finset.mem_filter.mp hz).2
      rw [← lift]
      exact hit hm (same v pv)
    have strict : S ⊂ U := by
      refine ⟨sub,?_⟩
      intro back
      let w := n^(l.length+1)*(n-1)
      have shift (v : List ℕ) (pv : v.Perm l) :
          value n D (v ++ b) tail = value n D v T + w := by
        unfold value T w a b
        simp only [List.append_assoc,Nat.ofDigits_cons,Nat.ofDigits_append,
          List.length_cons,List.length_nil,Nat.ofDigits_nil,pv.length_eq]
        rw [pow_succ]
        have h : n = n-1+1 := by omega
        generalize n-1 = k at *
        rw [h]
        ring
      have step (z : ℕ) (hz : z%M ∈ S) : (z+w)%M ∈ S := by
        obtain ⟨v,pv,hv⟩ := (Finset.mem_filter.mp hz).2
        apply back
        rw [← (show value n D v T ≡ z [MOD M] from hv).add_right w, ← shift v pv]
        exact hit hm (pv.append_right _)
      let A := value n D l T
      have safe (p : ℕ) (hp : p.Prime) (pm : p ∣ M) (pa : p ∣ A) : ¬p ∣ w := by
        intro pw
        rcases hp.dvd_mul.mp pw with h|h
        · have pn := hp.dvd_of_dvd_pow h
          have pd : p ∣ D := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left pn _)).mpr pa
          exact hp.not_dvd_one (unit.gcd_eq_one ▸ Nat.dvd_gcd pm pd)
        have hmod : n%p = 1 := by
          rw [show n = 1+(n-1) by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd h]
          simp [Nat.mod_eq_of_lt hp.one_lt]
        have hsum := Nat.ofDigits_modEq n p (D :: (l ++ T))
        rw [hmod,Nat.ofDigits_one] at hsum
        have div := (hsum.dvd_iff (dvd_refl p)).mp pa
        simp only [T,List.sum_cons,List.sum_append,ab.sum_eq] at div
        rw [List.sum_append] at sum
        have ds : p ∣ D + (List.range' r (2*i)).sum + b.sum + tail.sum := by
          simpa only [l,add_assoc] using div
        rw [← add_assoc] at sum
        have g := Nat.dvd_gcd ds h
        rw [sum.gcd_eq_one] at g
        exact hp.not_dvd_one g
      obtain ⟨t,ht⟩ := avoid M A w hm safe
      have walk (j : ℕ) : (A+j*w)%M ∈ S := by
        induction j with
        | zero => rw [zero_mul,add_zero]; exact hit hm (List.Perm.refl _)
        | succ j ih => rw [Nat.succ_mul,← add_assoc]; exact step _ ih
      obtain ⟨v,pv,hv⟩ := (Finset.mem_filter.mp (walk t)).2
      apply bad _ (same v pv)
      rw [lift]
      exact Nat.coprime_of_dvd (fun p hp pm h => hp.not_dvd_one (by
        have g := Nat.dvd_gcd pm ((show value n D v T ≡ A+t*w [MOD M] from hv).dvd_iff pm |>.mp h)
        rwa [ht.gcd_eq_one] at g))
    exact Nat.succ_le_of_lt (prev.trans_lt (Finset.card_lt_card strict))

theorem cut_range {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    List.range' a (c-a) = List.range' a (b-a) ++ List.range' b (c-b) := by
  have hh := List.range'_append (s:=a) (m:=b-a) (n:=c-b) (step:=1)
  rw [one_mul, Nat.add_sub_of_le h,show b-a+(c-b) = c-a by omega] at hh
  exact hh.symm

theorem arrangeTo (M n r D H : ℕ) (hm : 0 < M) (hn : 1 < n)
    (lo : r+2*M ≤ D) (hi : D < H) (unit : M.Coprime D)
    (top : List ℕ)
    (sum : ((List.range' r (H-r)).sum + top.sum).Coprime (n-1)) :
    ∃ l : List ℕ, l.Perm (List.range' r (H-r)) ∧ l.head? = some D ∧ M.Coprime (Nat.ofDigits n (l ++ top)) := by
  classical
  let block := List.range' r (2*M)
  let a := List.range' (r+2*M) (D-(r+2*M))
  let b := List.range' (D+1) (H-(D+1))
  have split : List.range' r (H-r) = (block ++ a) ++ D::b := by
    rw [cut_range (b:=D) (by omega) (by omega),
      cut_range (a:=r) (c:=D) (b:=r+2*M) (by omega) (by omega),
      show r+2*M-r = 2*M by omega, show H-D = H-(D+1)+1 by omega,
      List.range'_succ]
  let T := (a ++ b) ++ top
  have hs : (D+block.sum+T.sum).Coprime (n-1) := by
    rw [split] at sum
    simp only [List.sum_append,List.sum_cons] at sum
    unfold T
    rw [List.sum_append,List.sum_append]
    convert sum using 1
    omega
  by_contra! h
  have bad (v : List ℕ) (pv : v.Perm block) : ¬ M.Coprime (value n D v T) := by
    have perm : (D :: ((v ++ a) ++ b)).Perm (List.range' r (H-r)) := by
      rw [split]
      exact ((pv.append_right a).append_right b |>.cons D).trans List.perm_middle.symm
    simpa [value,T] using h _ perm rfl
  have low := grow M n D r M hm (by omega) unit T hs bad
  have hi : (reach M n D block T).card ≤ M := by
    unfold reach
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  exact (Nat.not_succ_le_self M) (low.trans hi)

private theorem arrange (M n r : ℕ) (hm : 0 < M) (hn : 4*M+3 ≤ n)
    (hr : r ≤ 3) (top : List ℕ)
    (sum : ((List.range' r (n-1-r)).sum + top.sum).Coprime (n-1)) :
    ∃ l : List ℕ, l.Perm (List.range' r (n-1-r)) ∧ M.Coprime (Nat.ofDigits n (l ++ top)) := by
  classical
  let D := 4*M+1
  have unit : M.Coprime D := by
    apply Nat.coprime_of_dvd
    intro p hp h d
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h 4)).mpr d)
  obtain ⟨l,pl,_,cl⟩ := arrangeTo M n r D (n-1) hm (by omega)
    (by unfold D; omega) (by unfold D; omega) unit top sum
  exact ⟨l,pl,cl⟩

theorem assemble (n : ℕ) (hn : 7 ≤ n) (P : ℕ → Prop)
    (make : ∀ r ≤ 3, ∀ top : List ℕ,
      ((List.range' r (n-1-r)).sum + top.sum).Coprime (n-1) →
      ∃ l : List ℕ, l.Perm (List.range' r (n-1-r)) ∧ P (Nat.ofDigits n (l ++ top))) :
    ∃ p : ℕ, P p ∧ (∀ d < n-1, d ∈ Nat.digits n p) ∧ n-1 ∉ Nat.digits n p ∧
      (Nat.digits n p).sum = (if n%4 = 3 then 2 else 1) + (n-2)*(n-1)/2 ∧
      p < if n%4 = 3 then ((n^2+2)*n+3)*n^(n-4) else (n^2+2)*n^(n-3) := by
  let r := if n%4 = 3 then 3 else 2
  let top : List ℕ := if n%4 = 3 then [2,2,0,1] else [1,0,1]
  have hr : r ≤ 3 := by unfold r; split <;> omega
  have hh : 3 < n := by omega
  have ht : top ≠ [] := by unfold top; split <;> simp
  have sum : (List.range' r (n-1-r)).sum + top.sum =
      (if n%4 = 3 then 2 else 1) + (n-2)*(n-1)/2 := by
    have e := congrArg List.sum (cut_range (a:=0) (b:=r) (c:=n-1) (by omega) (by omega))
    rw [List.sum_append] at e
    simp only [Nat.sub_zero, List.sum_range' (start:=0), mul_zero, zero_add, mul_one,
      show n-1-1 = n-2 by omega, mul_comm (n-1) (n-2)] at e
    unfold r top at *
    split <;> rename_i h <;> simp [h,List.sum_range'] at * <;> omega
  have hc : ((List.range' r (n-1-r)).sum + top.sum).Coprime (n-1) := by
    rw [sum]
    have h := (DigitThreshold.threshold hh).1.2
    split <;> rename_i h3 <;> simpa [h3] using h
  obtain ⟨l,perm,cop⟩ := make r hr top hc
  have len : l.length = n-1-r := perm.length_eq.trans List.length_range'
  have mem (d : ℕ) : d ∈ l ++ top ↔ d < n-1 := by
    rw [List.mem_append,perm.mem_iff,List.mem_range'_1]
    unfold r top
    split <;> simp <;> omega
  have base : 1 < n := by omega
  have digits : Nat.digits n (Nat.ofDigits n (l ++ top)) = l ++ top := by
    apply Nat.digits_ofDigits n base
    · intro d hd
      exact ((mem d).mp hd).trans_le (by omega)
    intro ne
    rw [List.getLast_append_of_right_ne_nil l top ht]
    unfold top at *
    split <;> simp
  refine ⟨_,cop,?_,?_,?_,?_⟩
  · rw [digits]
    exact fun d hd => (mem d).mpr hd
  · rw [digits,mem]
    exact lt_irrefl _
  · rw [digits,List.sum_append,perm.sum_eq,sum]
  have hlow := Nat.ofDigits_lt_base_pow_length base (l:=l) (by
    intro d hd
    have := (mem d).mp (List.mem_append_left top hd)
    omega)
  rw [Nat.ofDigits_append]
  have step : Nat.ofDigits n l + n^l.length * Nat.ofDigits n top <
      (Nat.ofDigits n top + 1)*n^l.length := by
    rw [add_mul,one_mul,mul_comm (Nat.ofDigits n top)]
    omega
  apply step.trans_le
  rw [len]
  unfold r top
  split
  · rw [show n-1-3 = n-4 by omega]
    apply Nat.mul_le_mul_right
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    exact le_of_eq (by ring)
  · rw [show n-1-2 = n-3 by omega]
    apply Nat.mul_le_mul_right
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    exact le_of_eq (by ring)

/-- For any fixed finite sieve, all sufficiently large bases admit a survivor
below the corresponding A371511 cutoff, with the predicted digit sum. -/
theorem survivor (M n : ℕ) (hm : 0 < M) (hn : 4*M+3 ≤ n) :
    ∃ p : ℕ, M.Coprime p ∧ (∀ d < n-1, d ∈ Nat.digits n p) ∧ n-1 ∉ Nat.digits n p ∧
      (Nat.digits n p).sum = (if n%4 = 3 then 2 else 1) + (n-2)*(n-1)/2 ∧
      p < if n%4 = 3 then ((n^2+2)*n+3)*n^(n-4) else (n^2+2)*n^(n-3) := by
  exact assemble n (by omega) (M.Coprime) (fun r hr top hc => arrange M n r hm hn hr top hc)

/-- No finite set of primes can block all the admissible permutations. -/
theorem finite_sieve (S : Finset ℕ) (pr : ∀ q ∈ S, q.Prime)
    (n : ℕ) (hn : 4*(∏ q ∈ S, q)+3 ≤ n) :
    ∃ p : ℕ, (∀ q ∈ S, ¬ q ∣ p) ∧ (∀ d < n-1, d ∈ Nat.digits n p) ∧
      n-1 ∉ Nat.digits n p ∧
      (Nat.digits n p).sum = (if n%4 = 3 then 2 else 1) + (n-2)*(n-1)/2 ∧
      p < if n%4 = 3 then ((n^2+2)*n+3)*n^(n-4) else (n^2+2)*n^(n-3) := by
  obtain ⟨p,hc,h⟩ := survivor _ n (Finset.prod_pos fun q hq => (pr q hq).pos) hn
  exact ⟨p,fun q hq => (pr q hq).coprime_iff_not_dvd.mp
    (hc.of_dvd_left (Finset.dvd_prod_of_mem id hq)),h⟩

#print axioms finite_sieve
end DigitSieve
