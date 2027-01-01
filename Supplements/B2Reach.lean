import FuseReach
namespace B2Reach
open FuseState

def follow : List Bool → State → State
  | [], x => x
  | b :: rest, x => follow rest (if b then hi x else lo x)

theorem finitePath (x : State) : ∃ p : List Bool, follow p x = (0,0) := by
  refine FuseReach.all (P := fun w => ∃ p : List Bool, follow p w = (0,0)) ⟨[], rfl⟩ ?_ x
  rintro w (⟨p,h⟩ | ⟨p,h⟩)
  · exact ⟨false :: p,h⟩
  · exact ⟨true :: p,h⟩

#print axioms finitePath
end B2Reach
