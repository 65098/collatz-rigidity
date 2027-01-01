import GuardTreeTest
import Proofs.GuardHalfWindow
namespace HalfIntent
open GuardHalfWindow GuardSwitch CrossScale

theorem allTimes {a T : Nat} (u : a%3≠0) (c : Check a (depth a T)) :
    ∀ t≤T, a≤run a t ∧ test a (run a t)=true := by
  intro t l
  have b : a≤run a t :=
    Nat.le_of_not_gt fun w => c _ w (GateTest.unit a t u) 0 (Nat.zero_le _) t
      (Nat.le_trans l (Nat.le_max_left ..)) rfl
  exact ⟨b,uniform c t l b⟩

theorem rejects {a t : Nat} (u : a%3≠0) (h : test a (run a t)=false) :
    ¬Check a (depth a t) :=
  fun c => Bool.noConfusion (((allTimes u c t (Nat.le_refl _)).2).symm.trans h)

theorem notConverse :
    (∀ t≤1, test 2 (run 2 t)=true) ∧ ¬Check 2 (depth 2 1) := by
  refine ⟨?_,fun c => c 1 (by decide) (by decide) 0 (by decide) 1 (by decide) rfl⟩
  intro t l
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> decide
#print axioms allTimes
#print axioms rejects
#print axioms notConverse
end HalfIntent
namespace HalfIntent
open GuardHalfWindow GuardSwitch CrossScale
theorem candidateFails :
    Check 167 10 ∧ (∀ t≤11, 167≤run 167 t ∧ test 167 (run 167 t)=true) ∧
      run 155 11=167 ∧ ¬Check 167 (depth 167 11) := by
  have w : run 155 11=167 := by decide +kernel
  refine ⟨GuardTreeTest.verify _ _ (by decide +kernel),?_,w,
    fun c => c 155 (by decide) (by decide) 11 (by decide) 0 (by decide) w⟩
  have p : (List.range 12).all (fun t => decide (167≤run 167 t) && test 167 (run 167 t))=true :=
    by decide +kernel
  intro t b
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp p t (List.mem_range.mpr (by omega)))
  exact ⟨of_decide_eq_true u,v⟩
#print axioms candidateFails
end HalfIntent
