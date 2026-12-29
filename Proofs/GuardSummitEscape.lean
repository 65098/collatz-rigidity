import GuardSummit
import Proofs.GuardSparse
import Proofs.GuardRepeat

namespace GuardSummitEscape
open CrossScale GuardSparse StableEntry GateTest

theorem escape {a : Nat} (high : ∀ B, ∃ t, B<run a t) :
    ∀ M, ∃ N, ∀ t≥N, M<run a t := by
  have no {i j : Nat} (l : i<j) (e : run a i=run a j) : False := by
    obtain ⟨B,b⟩ := PairTrace.bound (fun k v => run a k=v)
      (fun k => ⟨run a k,fun v h => Nat.le_of_eq h.symm⟩) j
    obtain ⟨t,h⟩ := high B
    obtain ⟨k,u,w⟩ := GuardRepeat.reduce l e t
    exact Nat.not_lt_of_ge (b k (Nat.le_of_lt u) _ w) h
  have last (v : Nat) : ∃ b, ∀ i, run a i=v → i≤b := by
    by_cases p : ∃ t, run a t=v
    · obtain ⟨t,e⟩ := p
      exact ⟨t,fun i h => Nat.le_of_not_gt fun l => no l (e.trans h.symm)⟩
    · exact ⟨0,fun i h => False.elim (p ⟨i,h⟩)⟩
  intro M
  obtain ⟨b,h⟩ := PairTrace.bound (fun v i => run a i=v) last M
  exact ⟨b+1,fun t l => Nat.lt_of_not_ge fun p => Nat.not_lt_of_ge (h _ p t rfl) l⟩

theorem alternative :
    (∀ B, ∃ a>B, Candidates a) ∨
    (∃ a, Candidates a ∧ Guard a a ∧ ∀ M, ∃ N, ∀ t≥N, M<run a t) := by
  rcases GuardSummit.alternative with all|⟨a,_,g,h⟩
  · left
    intro B
    obtain ⟨a,_,l,_,_,_,_,r,c,_⟩ := all B
    exact ⟨a,l,r,c⟩
  · right
    obtain ⟨_,_,_,_,_,_,r,c,_⟩ := h 0
    refine ⟨a,⟨r,c⟩,g,escape ?_⟩
    intro B
    obtain ⟨n,l,_,_,_,_,_,_,_,⟨t,e⟩,_⟩ := h B
    have b := Nat.lt_two_pow_self (n:=n)
    have w := Nat.pow_le_pow_left (by decide : 2≤3) n
    exact ⟨t,by omega⟩

theorem unbounded (h : ∀ x, 0<x → Converges x) : ∀ B, ∃ a>B, Candidates a := by
  rcases alternative with p|⟨a,c,g,_⟩
  · exact p
  · have v := c.1
    unfold GuardTwo.Four at v
    obtain ⟨t,e⟩ := h a (by omega)
    have l := g t 1 0 (by decide) e.symm
    omega

end GuardSummitEscape
