import Proofs.SummitRange
import Proofs.GuardSummitEscape

namespace SummitFixed
open GuardSummit GuardSparse StableEntry CrossScale

def Late (a k : Nat) := ∃ n>k, n%2=1 ∧ Family a n ∧
    ∀ t, run a t=3^n-1 → k*n<t

theorem lower {a k j : Nat} (h : Late a k) (l : j≤k) : Late a j := by
  obtain ⟨n,b,p,f,g⟩ := h
  exact ⟨n,by omega,p,f,fun t e => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n l) (g t e)⟩

private theorem choose (B : Nat) (h : ∀ k, ∃ a<B, Late a k) :
    ∃ a<B, ∀ k, Late a k := by
  induction B with
  | zero => obtain ⟨a,l,_⟩ := h 0; omega
  | succ B ih =>
    by_cases e : ∀ k, Late B k
    · exact ⟨B,by omega,e⟩
    obtain ⟨k,g⟩ := Classical.not_forall.mp e
    have p : ∀ j, ∃ a<B, Late a j := by
      intro j
      obtain ⟨a,l,q⟩ := h (j+k)
      have v : a≠B := by intro w; subst a; exact g (lower q (by omega))
      exact ⟨a,by omega,lower q (by omega)⟩
    obtain ⟨a,l,q⟩ := ih p
    exact ⟨a,by omega,q⟩

theorem fixed {B : Nat} (often : ∀ k, ∃ a<B, Late a k) :
    ∃ a<B, Candidates a ∧ Guard a a ∧ (∀ k, Late a k) ∧
      ∀ M, ∃ N, ∀ t≥N, M<run a t := by
  obtain ⟨a,b,h⟩ := choose B often
  obtain ⟨_,_,_,f,_⟩ := h 0
  refine ⟨a,b,⟨f.2.2.2.1,f.2.2.2.2.1⟩,GuardSwitch.pass.mpr ?_,h,GuardSummitEscape.escape ?_⟩
  · intro d
    obtain ⟨n,l,_,p,_⟩ := h d
    exact finite p.2.2.2.2.2.1 d (by omega)
  · intro M
    obtain ⟨n,l,_,p,_⟩ := h M
    obtain ⟨t,e⟩ := p.2.2.2.2.2.2.1
    have := Nat.lt_two_pow_self (n:=n)
    have := Nat.pow_le_pow_left (by decide : 2≤3) n
    exact ⟨t,by omega⟩

end SummitFixed
