import Proofs.SummitTripleFailure
import Proofs.GuardTreeComplete

namespace SummitFirst
open GuardSummit GuardSwitch GuardTreeTest GuardTreeComplete SummitTripleFailure CrossScale

/-- The first failed square has a witness on its boundary.  Every witness,
even with unrestricted source time, must meet the root beyond the summit index. -/
theorem boundary {a n : Nat} (f : Family a n) (h : Fails a n) :
    ∃ d>n, (∀ k, scan a k k=true ↔ k<d) ∧
      ∃ y<a, y%3≠0 ∧ ∃ i t, n<t ∧ max i t=d ∧ run y i=run a t := by
  obtain ⟨s,_,v⟩ := h.2.2.2
  obtain ⟨d,b,least⟩ := FloorUnion.least (P:=fun k => ¬Check a k) ⟨s,v⟩
  have u := f.2.1
  have cut (k : Nat) : scan a k k=true ↔ k<d := by
    rw [scanIff u]
    constructor
    · exact fun c => Nat.lt_of_not_ge fun l => b (GuardSparse.restrict c l)
    · exact fun l => Classical.byContradiction fun e => Nat.not_le_of_gt l (least k e)
  have bad : scan a d d=false := by
    cases e : scan a d d
    · rfl
    · exact False.elim (b (verify a d e))
  obtain ⟨y,_,l,w,i,r,t,q,e⟩ := (failure u).mp bad
  have p : n<t := Nat.lt_of_not_ge fun g => f.2.2.2.2.2.1 t g y l w i e
  have m := least (max i t) (fun c => c y l w i (Nat.le_max_left ..) t (Nat.le_max_right ..) e)
  exact ⟨d,by omega,cut,y,l,w,i,t,p,by omega,e⟩

end SummitFirst
