-- Lean 4.19 / 4.30-rc2. Standalone dependency chain via SummitMany.
import SummitSix
import SummitMany
namespace SummitSixLoss
open SummitSix GuardSummit SummitTripleFailure
def Group (k r : Nat) := ∃ i<6, r=idx k+2*i

theorem four (k : Nat) :
    ∃ u v, ∀ r, Group k r → r≠u → r≠v → ∃ a, Family a r ∧ Fails a r ∧
      ∀ s, Group k s → Family a s → s=r := by
  apply SummitMany.many (Group k) 34 (by decide)
  · rintro r ⟨i,_,rfl⟩
    unfold idx
    omega
  · rintro r s ⟨i,l,rfl⟩ ⟨j,m,rfl⟩
    exact (sync k i l).trans (sync k j m).symm
#print axioms four
end SummitSixLoss
