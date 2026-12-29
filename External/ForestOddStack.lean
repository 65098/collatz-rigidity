import ForestOddResult
namespace ForestOddStack
open ForestGateFamily CrossScale Clock24 FloorVisits

def stride (n : ℕ) := 600*height n/1000000

inductive Stack (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | zero (b x) : Stack n 0 b x x
  | push {m b x y z} (tail : Stack n m b y z)
      (step : ∃ t, Landing (2^(b+m*stride n)) x y t ∧
        ∃ j<t,run x j%2=1 ∧ run x j<2^(b+m*stride n+300*height n/1000000)) :
      Stack n (m+1) b x z

theorem stackVisits {n m b x z : ℕ} (s : Stack n m b x z) :
    ∃ t,run x t=z ∧ m≤odds x t ∧ ∀ i<m,∃ j<t,run x j%2=1 ∧
      2^(b+i*stride n)<run x j ∧ run x j<2^(b+i*stride n+300*height n/1000000) := by
  induction s with
  | zero b x => exact ⟨0,rfl,Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @push m b x y z tail step ih =>
    obtain ⟨t,L,j,l,p,u⟩ := step
    obtain ⟨w,e,a,h⟩ := ih
    refine ⟨t+w,by rw [shifted,L.1,e],?_,?_⟩
    · have one : 1≤odds x t := by
        obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show j+1≤t from l)
        rw [hv,ChargeLanding.splitOdds,odds,p]
        omega
      rw [ChargeLanding.splitOdds,L.1]
      omega
    intro i r
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with rfl|g
    · exact ⟨j,by omega,p,L.2.2 j l,u⟩
    obtain ⟨k,f,q,d⟩ := h i g
    refine ⟨t+k,by omega,?_⟩
    rw [shifted,L.1]
    exact ⟨q,d⟩

open Lean in
run_cmd do
  let n := `ForestOddStack.stackVisits
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddStack.Stack.rec,`ChargeLanding.splitOdds,`Clock24.shifted] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddStack
