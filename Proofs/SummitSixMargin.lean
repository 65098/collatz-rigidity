import SummitFourSelect
import Proofs.SummitFlexPeriod
import SummitMargin

namespace SummitSixMargin
open GuardSummit SummitConflict SummitSix SummitSixLoss SummitTripleFailure SummitOutlet

/-- One shift preserves the six offsets and the order of all D groups. -/
theorem margins (K D L : Nat) :
    ∃ s≥L, ∀ k<D, ∀ n, Group (s+k) n → ∀ a, Family a n → a.log2+K<n := by
  let b := fun j : Nat => idx (L+j/6)+2*(j%6)
  obtain ⟨t,R,⟨u,e⟩,h⟩ := SummitFlexPeriod.batch K (6*D) 18 b
    (by intro j; unfold b idx; omega)
  change t=4294967296*u at e
  refine ⟨L+u,by omega,?_⟩
  rintro k l n ⟨r,v,p⟩ a f
  have q := h (6*k+r) (by omega)
  rw [show b (6*k+r)+t=n by unfold b; unfold idx at *; omega] at q
  obtain ⟨j,_,w⟩ := q
  have z := SummitMargin.small (K:=K) f w
  apply SummitGap.exp (by decide : 0<2)
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le (Nat.log2_self_le (by have := f.1;omega : a≠0))) (Nat.two_pow_pos K)) z

/-- Four distinct roots per group. Injectivity includes roots in different groups. -/
theorem batch (K B D : Nat) :
    ∃ s, ∃ A E : Nat → Fin 4 → Nat,
      (∀ k<D, ∀ i, Group (s+k) (E k i) ∧ B<A k i ∧ Family (A k i) (E k i) ∧
        Fails (A k i) (E k i) ∧ Falls (A k i) (E k i) 34 ∧ (A k i).log2+K<E k i) ∧
      ∀ k l i j, A k i=A l j → k=l ∧ i=j := by
  obtain ⟨L,g⟩ := PairTrace.bound (fun a n => BadEnd a ∧ Family a n) ceiling B
  obtain ⟨s,hs,h⟩ := margins K D L
  obtain ⟨A,E,sel,inj⟩ := SummitFourSelect.sequence
  refine ⟨s,fun k => A (s+k),fun k => E (s+k),?_,?_⟩
  · intro k p i
    obtain ⟨u,x,f,v⟩ := sel (s+k) i
    refine ⟨u,?_,x,f,v,h k p _ u _ x⟩
    apply Nat.lt_of_not_ge
    intro le
    have t := g _ le _ ⟨.inl f.1,x⟩
    obtain ⟨r,_,b⟩ := u
    unfold idx at b
    omega
  · intro k l i j e
    obtain ⟨q,r⟩ := inj (s+k) (s+l) i j e
    exact ⟨Nat.add_left_cancel q,r⟩

end SummitSixMargin
