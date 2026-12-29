import GuardTwelve
import Proofs.GuardSparse

namespace GuardFourCases
open GuardSwitch GuardSparse
open CrossScale

-- The earlier collision at depth 21 precedes the generic depth-22 row.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem first21 : Check 35839 20 ∧ ¬Check 35839 21 ∧
    run 27247 0 = run 35839 21 := by
  have h : run 27247 0 = run 35839 21 := by decide +kernel
  exact ⟨GuardTreeTest.verify _ _ (by decide +kernel),
    fun c => c 27247 (by decide) (by decide) 0 (by decide) 21 (by decide) h,h⟩

/-- Every class has a survivor of logarithmic depth that fails later. -/
theorem each {r : Nat} (hr : r=7 ∨ r=19 ∨ r=23 ∨ r=31) :
    ∃ a n, a%36=r ∧ Candidates a ∧ a.log2<n ∧ n≤31 ∧ ¬Check a n := by
  have build (a n : Nat) (e : a%36=r) (p : Check a a.log2)
      (b : n≤31) (f : ¬Check a n) :
      ∃ x d, x%36=r ∧ Candidates x ∧ x.log2<d ∧ d≤31 ∧ ¬Check x d :=
    ⟨a,n,e,⟨by unfold GuardTwo.Four; omega,p⟩,
      Nat.lt_of_not_ge (fun l => f (restrict p l)),b,f⟩
  obtain ⟨⟨u,c,_⟩,⟨v,h⟩,⟨w,j⟩,⟨z,k⟩⟩ := GuardTwelve.four
  rcases hr with rfl|rfl|rfl|rfl
  · exact build _ 29 w j.1 (by decide) j.2.2.1
  · exact build _ 21 u c (by decide) first21.2.1
  · exact build _ 26 v h.1 (by decide) h.2.2.1
  · exact build _ 31 z k.1 (by decide) k.2.2.1

end GuardFourCases
