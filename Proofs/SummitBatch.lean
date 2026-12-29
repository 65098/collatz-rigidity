import SummitFlex
import SummitMargin
import Proofs.SummitFrequency

namespace SummitBatch
open GuardSummit SummitTripleFailure SummitConflict

/-- Lift all three offsets in every group before choosing the failing member. -/
theorem margins (K D L : Nat) :
    ∃ s≥L, ∀ i<D, ∀ r<3, ∀ a, Family a (1885+16384*(s+i)+2*r) →
      a.log2+K < 1885+16384*(s+i)+2*r := by
  let b := fun j : Nat => 1885+16384*(L+j/3)+2*(j%3)
  obtain ⟨t,R,⟨u,e⟩,h⟩ := SummitFlex.batch K (3*D) b (by intro j;unfold b;omega)
  refine ⟨L+u,by omega,?_⟩
  intro i l r q a f
  have p := h (3*i+r) (by omega)
  rw [show b (3*i+r)+t=1885+16384*(L+u+i)+2*r by unfold b;omega] at p
  obtain ⟨j,_,v⟩ := p
  have z := SummitMargin.small (K:=K) f v
  apply SummitGap.exp (by decide : 0<2)
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le (Nat.log2_self_le (by have := f.1;omega : a≠0))) (Nat.two_pow_pos K)) z

/-- The same starting index works for the whole batch. Roots need not be distinct. -/
theorem batch (K B D : Nat) :
    ∃ s, ∀ i<D, ∃ r<3, ∃ a>B,
      let n := 1885+16384*(s+i)+2*r
      Family a n ∧ Fails a n ∧ a.log2+K<n := by
  obtain ⟨L,g⟩ := PairTrace.bound (fun a n => BadEnd a ∧ Family a n) ceiling B
  obtain ⟨s,hs,h⟩ := margins K D L
  refine ⟨s,?_⟩
  intro i p
  obtain ⟨r,l,a,_,f,w⟩ := SummitFrequency.group (s+i)
  have high : B<a := Nat.lt_of_not_ge fun le => by
    have := g a le _ ⟨.inl w.1,f⟩
    omega
  exact ⟨r,l,a,high,f,w,h i p r l a f⟩

end SummitBatch
