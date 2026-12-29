import SummitDoubleLog
import Proofs.SummitInjectiveBatch
import Proofs.SummitLateCount

namespace SummitDelayProgression
open SummitTripleLocal (idx)
open SummitSharedWord GuardSummit SummitDistinct GuardSparse StableEntry

theorem lifts (r : Nat) :
    ∃ k<3^r, ∀ i : Nat, ∃ b,
      2^(1911+16384*(k+3^r*i))=120455405+3^(r+1)*b := by
  obtain ⟨k,l,b,e⟩ := SummitDoubleLog.lift r
  refine ⟨k,l,?_⟩
  intro i
  have h : 2*3^r ∣ 16384*(3^r*i) := by
    refine ⟨8192*i,?_⟩
    rw [show (16384:Nat)=2*8192 by decide];ac_rfl
  obtain ⟨u,p⟩ := SummitBudget.repeats h
  refine ⟨b+2^(1911+16384*k)*u,?_⟩
  rw [Nat.mul_add 16384,← Nat.add_assoc,Nat.pow_add,p,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm _ (3^(r+1)),Nat.mul_add (3^(r+1)),← Nat.add_assoc,e]

theorem progression (K : Nat) :
    ∃ k<3^(68+2*K), ∀ i : Nat, ∃ a n,
      idx (k+3^(68+2*K)*i)≤n ∧ n≤idx (k+3^(68+2*K)*i)+4 ∧
      Family a n ∧ Drop a n 16 ∧ Candidates a ∧ Strong a (a.log2+3*K) ∧
      ¬Guard a a ∧ a.log2+K<n ∧ 3^(2*K)*(a+1)≤2^(n+2*K) := by
  obtain ⟨k,l,h⟩ := lifts (68+2*K)
  refine ⟨k,l,?_⟩
  intro i
  let z := k+3^(68+2*K)*i
  have q : ∃ b, 2^(1911+16384*z)=120455405+3^(68+2*K+1)*b := h i
  obtain ⟨a,r,u,f,d⟩ := SummitInjectiveBatch.offset z
  let n := idx z+2*r
  have v : 3^(2*K)*(a+1)≤2^(n+2*K) := by
    have off : n=1885+16384*z+2*r := rfl
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with p|p|p
    · exact weighted f words.1 (by omega)
        (by change ∃ b, 2^(n+26)=_; rw [show n+26=1911+16384*z by omega];exact q)
    · exact weighted f words.2.1 (by omega)
        (by change ∃ b, 2^(n+24)=_; rw [show n+24=1911+16384*z by omega];exact q)
    · exact weighted f words.2.2 (by omega)
        (by change ∃ b, 2^(n+22)=_; rw [show n+22=1911+16384*z by omega];exact q)
  have j : 2^(3*K)≤3^(2*K) := by
    rw [Nat.pow_mul,Nat.pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have y := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le (Nat.log2_self_le (by have := f.1;omega : a≠0)))
    (Nat.two_pow_pos (3*K))) (Nat.le_trans (Nat.mul_le_mul_right _ j) v)
  rw [← Nat.pow_add] at y
  have := SummitGap.exp (by decide : 0<2) y
  refine ⟨a,n,Nat.le_add_right _ _,Nat.add_le_add_left (by omega : 2*r≤4) _,
    f,d,⟨f.2.2.2.1,f.2.2.2.2.1⟩,?_,(failClock f d).1,by omega,v⟩
  obtain ⟨s,e⟩ := f.2.2.2.2.2.2.1
  have speed := SummitExactRate.speed e v
  intro t b x lt unit m meet
  have st := SummitLateCount.before f e lt unit meet
  omega

end SummitDelayProgression
