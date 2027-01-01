import TransferEarly
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit
open scoped Classical
noncomputable section

theorem codesExact (t r : ℕ) : (codes t r).card = t.choose r := by
  apply le_antisymm _ (codesLower _ _)
  induction t generalizing r with
  | zero =>
    cases r with
    | zero =>
      have h : codes 0 0 ⊆ {1} := by
        intro z hz
        obtain ⟨a,_,b⟩ := mem_filter.mp hz
        have := mem_range.mp a
        change z%2=1 at b
        simp only [mem_singleton]
        omega
      simpa using card_le_card h
    | succ r =>
      have h : codes 0 (r+1) = ∅ := by
        ext z; simp [codes,clock]
      simp [h]
  | succ t ih =>
    let A := (codes t r).image fun i => 2*i
    let B := (codes (t+1) r).filter fun z => z%2=1
    have h : codes (t+1) r ⊆ A ∪ B := by
      intro z hz
      by_cases e : z%2=1
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,e⟩)
      obtain ⟨l,c,p⟩ := mem_filter.mp hz
      have u := mem_range.mp l
      rw [pow_succ' 2 (t+1)] at u
      have st : step z=z/2 := by simp [step,show z%2=0 by omega]
      rw [clock,st] at c
      rw [show run z (t+1)=run (z/2) t by simp [run,Function.iterate_succ_apply,st]] at p
      exact mem_union_left _ (mem_image.mpr ⟨z/2,mem_filter.mpr
        ⟨mem_range.mpr (by omega),by omega,p⟩,by omega⟩)
    apply ((card_le_card h).trans (card_union_le _ _)).trans
    have u : A.card ≤ t.choose r := card_image_le.trans (ih r)
    cases r with
    | zero =>
      have e : B=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨q,o⟩ := mem_filter.mp hx
        have a := (mem_filter.mp q).2.1
        rw [clock,o] at a
        omega
      rw [e,card_empty,add_zero]
      simpa using u
    | succ r =>
      have e : B.card=(codes t r).card := oddCount t r
      rw [e,Nat.choose_succ_succ,add_comm]
      exact Nat.add_le_add (ih r) u

theorem fixedCode (t u r p : ℕ) :
    ((codes (t+u) r).filter (fun x => x%2^t=p)).card ≤
      u.choose (r-clock p t) := by
  rw [← codesExact]
  let f := fun x => run x t % 2^(u+1)
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨a,h⟩ := mem_filter.mp hx
    obtain ⟨_,e,q⟩ := mem_filter.mp a
    have l := (lift_run t (x%2^t) (x/2^t)).2
    rw [Nat.mod_add_div,h] at l
    rw [(compose x t u).1] at q
    rw [(compose x t u).2,l] at e
    exact (codeMod _ _ _).mpr ⟨by omega,q⟩
  · intro x hx y hy eq
    have k (z : ℕ) (hz : z ∈ (codes (t+u) r).filter (fun x => x%2^t=p)) :
        z/2^t < 2^(u+1) ∧ run z t = run p t + 3^clock p t*(z/2^t) := by
      obtain ⟨a,h⟩ := mem_filter.mp hz
      have lt := mem_range.mp (mem_filter.mp a).1
      rw [add_assoc,pow_add,mul_comm] at lt
      have q := (lift_run t (z%2^t) (z/2^t)).1
      rw [Nat.mod_add_div,h] at q
      exact ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr lt,q⟩
    obtain ⟨a,b⟩ := k x hx
    obtain ⟨c,d⟩ := k y hy
    have e : run x t ≡ run y t [MOD 2^(u+1)] := eq
    rw [b,d] at e
    have co : Nat.Coprime (2^(u+1)) (3^clock p t) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have g : (x/2^t)%2^(u+1)=(y/2^t)%2^(u+1) :=
      Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) e)
    rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt c] at g
    have l := Nat.mod_add_div x (2^t)
    rw [(mem_filter.mp hx).2,g,←(mem_filter.mp hy).2,Nat.mod_add_div] at l
    exact l.symm
end
end Q3Transfer
#print axioms Q3Transfer.codesExact
#print axioms Q3Transfer.fixedCode
