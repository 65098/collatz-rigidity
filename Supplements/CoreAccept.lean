import Proofs.SummitBatch
import Proofs.SummitFirst
import PaperSize

namespace CoreAccept
open GuardSummit GuardSwitch GuardSparse GuardTreeTest SummitTripleFailure CrossScale
theorem marginFailure (K B : Nat) :
    ∃ a>B, Candidates a ∧ Strong a (a.log2+K) ∧
      ∃ n, Family a n ∧ a.log2+K<n ∧ Fails a n ∧
        ∃ d>n, (∀ k, scan a k k=true ↔ k<d) ∧
          ∃ y<a, y%3≠0 ∧ ∃ i t, n<t ∧ max i t=d ∧ run y i=run a t := by
  obtain ⟨s,h⟩ := SummitBatch.batch K B 1
  obtain ⟨r,_,a,l,f,w,p⟩ := h 0 (by decide)
  exact ⟨a,l,⟨f.2.2.2.1,f.2.2.2.2.1⟩,fun t u => f.2.2.2.2.2.1 t (u.trans p.le),
    _,f,p,w,SummitFirst.boundary f w⟩

theorem childStrict (y x : ℕ) :
    PaperSize.child y x ↔ x%2=1 ∧ x%3≠0 ∧ 3*x<64*y ∧ Q1Retention.S x=y := by
  unfold PaperSize.child
  constructor
  · rintro ⟨o,u,l,s⟩
    exact ⟨o,u,by omega,s⟩
  · rintro ⟨o,u,l,s⟩
    exact ⟨o,u,l.le,s⟩

#print axioms marginFailure
#print axioms childStrict
end CoreAccept
