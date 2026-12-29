-- Lean 4.19 and 4.30-rc2. SummitFlex + SummitMargin + session 2's SummitTriple.
import SummitFlex
import SummitMargin
import SummitTriple
namespace SummitThreeMargin
open SummitFlex SummitMargin SummitTripleLocal GuardSummit GuardSparse GuardSwitch
open FloorUnion StableEntry CrossScale Clock24

theorem simultaneous (K L : Nat) : ∃ k≥L, ∀ n,
    n=idx k ∨ n=idx k+2 ∨ n=idx k+4 →
    ∀ a, Family a n → a.log2+K<n := by
  obtain ⟨t,R,⟨w,e⟩,q⟩ := batch K 3 (fun i => idx L+2*i) (by intro i;simp only [idx];omega)
  refine ⟨L+w,by omega,?_⟩
  intro n h a y
  have r : Paid K R n := by
    have v : idx (L+w)=idx L+t := by unfold idx;omega
    rcases h with h|h|h
    · rw [h,v];exact q 0 (by decide)
    · rw [h,v,Nat.add_right_comm];exact q 1 (by decide)
    · rw [h,v,Nat.add_right_comm];exact q 2 (by decide)
  obtain ⟨j,_,g⟩ := r
  have z := small (K:=K) (j:=j) y g
  apply SummitGap.exp (by decide : 0<2)
  rw [Nat.pow_add,Nat.mul_comm]
  have b := y.1
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le (Nat.log2_self_le (by omega : a≠0))) (Nat.two_pow_pos K)) z

theorem delayed (K B : Nat) :
    ∃ a>B, Candidates a ∧ ∃ n, Family a n ∧ a.log2+K<n ∧
      Strong a n ∧ ¬Guard a a := by
  obtain ⟨L,h⟩ := PairTrace.bound (fun a n => SummitConflict.BadEnd a ∧ Family a n)
    SummitConflict.ceiling B
  obtain ⟨k,l,p⟩ := simultaneous K L
  obtain ⟨a,n,v,f,u⟩ := SummitTripleLocal.fail k
  have t : L<n := by unfold idx at v;omega
  exact ⟨a,Nat.lt_of_not_ge fun b => Nat.not_lt_of_ge (h _ b n ⟨.inl u,f⟩) t,
    ⟨f.2.2.2.1,f.2.2.2.2.1⟩,n,f,p n v a f,f.2.2.2.2.2.1,u⟩

-- Even if the smaller unit is allowed arbitrarily many steps, the first
-- forward failure can be delayed by an arbitrarily large additive amount.
theorem first (K B : Nat) :
    ∃ a>B, Candidates a ∧ ∃ t>a.log2+K, Strong a (t-1) ∧
      ∃ y<a, y%3≠0 ∧ ∃ i, run y i=run a t := by
  obtain ⟨a,b,c,n,_,p,g,f⟩ := delayed K B
  have h : ∃ t, ∃ y<a, y%3≠0 ∧ ∃ i, run y i=run a t := by
    apply Classical.byContradiction
    intro z
    exact f fun t y i u e => Nat.le_of_not_gt fun l => z ⟨t,y,l,u,i,e⟩
  obtain ⟨t,v,m⟩ := least h
  obtain ⟨y,l,u,i,e⟩ := v
  have s : n<t := Nat.lt_of_not_ge fun r => g _ r y l u i e
  refine ⟨a,b,c,t,by omega,?_,y,l,u,i,e⟩
  intro j r x d w k q
  have := m j ⟨x,d,w,k,q⟩
  omega
#print axioms simultaneous
#print axioms delayed
#print axioms first
end SummitThreeMargin
