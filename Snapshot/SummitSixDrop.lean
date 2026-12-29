-- Import the standalone SummitDistinct, not Proofs.SummitDistinct.
import SummitFourSelect
import SummitDistinct
namespace SummitSixDrop
open SummitSixLoss GuardSummit SummitTripleFailure
theorem sequence :
    ∃ A E : Nat → Fin 4 → Nat,
      (∀ k i, Group k (E k i) ∧ Family (A k i) (E k i) ∧ Fails (A k i) (E k i) ∧
        SummitDistinct.Drop (A k i) (E k i) 34) ∧
      ∀ k l i j, A k i=A l j → k=l ∧ i=j :=
  SummitFourSelect.sequence
#print axioms sequence
end SummitSixDrop
