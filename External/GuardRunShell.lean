-- Lean 4.30.0-rc2, External/TurnDensity and GuardRunPack
import TurnDensity
import GuardRunPack
namespace GuardRunShell
open GuardRunPack GateTest PrimitiveRoots OrbitWindows

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C : ℕ, 0<C ∧ ∀ H : ℕ, ∃ h≥H, ∃ r : ℕ, 1≤r ∧
      128*(r*r)≤h ∧ h<128*((r+1)*(r+1)) ∧
      ∀ M : ℕ, ∀ Z : ℕ → ℕ, 2*C*M≤2^(h/4) →
      2^h≤(2*C*tally (fun t => (2^h≤t ∧ Boundary t) ∧ Avoid r M Z t) (2*2^h))^2 := by
  obtain ⟨C,p,g⟩ := TurnDensity.dyadic bad
  refine ⟨C,p,fun H => ?_⟩
  obtain ⟨h,l,b⟩ := g (H+128)
  let r := Nat.sqrt (h/128)
  have a : r*r≤h/128 := Nat.sqrt_le _
  have f : h/128<(r+1)*(r+1) := Nat.lt_succ_sqrt _
  have lo : 128*(r*r)≤h := by omega
  have hi : h<128*((r+1)*(r+1)) := by omega
  have u : 1≤r := by
    by_cases e : r=0
    · rw [e] at hi;omega
    omega
  refine ⟨h,by omega,r,u,lo,hi,fun M Z room => ?_⟩
  exact residual _ Z b lo u hi room

#print axioms deep
end GuardRunShell
