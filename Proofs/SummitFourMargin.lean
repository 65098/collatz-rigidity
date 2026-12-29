import SummitDoubleFail
import Proofs.SummitFlexPeriod
import SummitMargin

namespace SummitFourMargin
open GuardSummit SummitDoubleFail SummitConflict

/-- Apply the same shift to all four offsets of each group. -/
theorem margins (K D L : Nat) :
    ∃ s≥L, ∀ k<D, ∀ n, Block (Summit20.idx (s+k)) n →
      ∀ a, Family a n → a.log2+K<n := by
  let b := fun j : Nat => Summit20.idx (L+j/4)+2*(j%4)
  obtain ⟨t,R,⟨u,e⟩,h⟩ := SummitFlexPeriod.batch K (4*D) 4 b
    (by intro j;unfold b Summit20.idx;omega)
  change t=262144*u at e
  refine ⟨L+u,by omega,?_⟩
  intro k l n g a f
  obtain ⟨r,v,p⟩ : ∃ r<4, n=Summit20.idx (L+u+k)+2*r := by
    rcases g with eq|eq|eq|eq
    · exact ⟨0,by decide,eq⟩
    · exact ⟨1,by decide,eq⟩
    · exact ⟨2,by decide,eq⟩
    · exact ⟨3,by decide,eq⟩
  have q := h (4*k+r) (by omega)
  rw [show b (4*k+r)+t=n by unfold b;unfold Summit20.idx at *;omega] at q
  obtain ⟨j,_,w⟩ := q
  have z := SummitMargin.small (K:=K) f w
  apply SummitGap.exp (by decide : 0<2)
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le (Nat.log2_self_le (by have := f.1;omega : a≠0))) (Nat.two_pow_pos K)) z

/-- Distinctness is asserted within each group. The same s works for all D groups. -/
theorem batch (K B D : Nat) :
    ∃ s, ∀ k<D, ∃ a>B, ∃ b>B, ∃ i j,
      Lost (Summit20.idx (s+k)) a i ∧ Lost (Summit20.idx (s+k)) b j ∧
      i≠j ∧ a≠b ∧ a.log2+K<i ∧ b.log2+K<j := by
  obtain ⟨L,g⟩ := PairTrace.bound (fun a n => BadEnd a ∧ Family a n) ceiling B
  obtain ⟨s,hs,h⟩ := margins K D L
  refine ⟨s,?_⟩
  intro k p
  have bound {a n : Nat} (x : Lost (Summit20.idx (s+k)) a n) : B<a := by
    apply Nat.lt_of_not_ge
    intro le
    have t := g a le n ⟨.inl x.2.2.1,x.2.1⟩
    have r := x.1
    unfold Block Summit20.idx at r
    omega
  obtain ⟨a,b,i,j,x,y,l,r⟩ := two (s+k)
  exact ⟨a,bound x,b,bound y,i,j,x,y,l,r,h k p i x.1 a x.2.1,h k p j y.1 b y.2.1⟩

end SummitFourMargin
