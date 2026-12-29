import Proofs.FirstBudget
import Proofs.EventualBudget
namespace FirstBudget

def Persistent (z C : Nat) := ∃ L, ∀ d≥L, 2^d*2^d < C*Mass z d d

/-- Even if each value gets its own starting scale, a common positive
fraction can hold eventually at only bounded first-hit values. -/
theorem threshold (C : Nat) : ∃ H, ∀ z>H, ¬Persistent z C := by
  apply Classical.byContradiction
  intro no
  have h (H : Nat) : ∃ z>H, Persistent z C := by
    apply Classical.byContradiction
    intro none
    exact no ⟨H,fun z l p => none ⟨z,l,p⟩⟩
  obtain ⟨z,L,ne,g⟩ := EventualBudget.simultaneous
    (F:=fun z d => 2^d*2^d < C*Mass z d d) h (C+1)
  have many := g L (Nat.le_refl _)
  have pos : 0<C := by
    have p := many 0 (by omega)
    by_cases e : C=0
    · simp [e] at p
    · omega
  have k := limit z (C+1) L L C
    (fun i a j b e => Classical.byContradiction fun n => ne i a j b n e) pos many
  omega

theorem smallOften (C : Nat) :
    ∃ H, ∀ z>H, ∀ L, ∃ d≥L, C*Mass z d d ≤ 2^d*2^d := by
  obtain ⟨H,q⟩ := threshold C
  refine ⟨H,?_⟩
  intro z l L
  apply Classical.byContradiction
  intro none
  exact q z l ⟨L,fun d b => Nat.lt_of_not_ge fun e => none ⟨d,b,e⟩⟩
end FirstBudget
