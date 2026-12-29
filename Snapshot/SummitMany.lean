-- Lean 4.19 and 4.30-rc2. Standalone dependency SummitDoubleFail.
import SummitDoubleFail
namespace SummitMany
open CrossScale Clock24 FloorRoot GuardSummit SummitTripleFailure StableEntry
def Good (r : Nat) := ∃ a, Family a r ∧ Guard a a

theorem bounded (P : Nat → Prop) (d : Nat)
    (large : ∀ r, P r → 2*d≤r)
    (sync : ∀ i j, P i → P j → run (3^i-1) d=run (3^j-1) d) :
    ∃ i j, ∀ r, P r → r≠i → r≠j → ¬Good r := by
  by_cases u : ∃ i, P i ∧ Good i
  · obtain ⟨i,p,a,x,g⟩ := u
    by_cases v : ∃ j, P j ∧ Good j ∧ i≠j
    · obtain ⟨j,q,⟨b,y,h⟩,ne⟩ := v
      refine ⟨i,j,?_⟩
      rintro r w l m ⟨c,z,t⟩
      rcases clash x y z (large i p) (large j q) (large r w) ne (Ne.symm l) (Ne.symm m)
        (sync i j p q) (sync j r q w) with f|f|f
      · exact f.1 g
      · exact f.1 h
      · exact f.1 t
    exact ⟨i,i,fun r w l _ h => v ⟨r,w,h,Ne.symm l⟩⟩
  exact ⟨0,0,fun r w _ _ h => u ⟨r,w,h⟩⟩

theorem many (P : Nat → Prop) (d : Nat) (pos : 0<d)
    (large : ∀ r, P r → 2*d≤r ∧ r%2=1)
    (sync : ∀ i j, P i → P j → run (3^i-1) d=run (3^j-1) d) :
    ∃ i j, ∀ r, P r → r≠i → r≠j → ∃ a, Family a r ∧ Fails a r ∧
      ∀ s, P s → Family a s → s=r := by
  obtain ⟨i,j,h⟩ := bounded P d (fun r w => (large r w).1) sync
  refine ⟨i,j,?_⟩
  intro r w l m
  obtain ⟨t,u⟩ := large r w
  obtain ⟨a,x⟩ : ∃ a, Family a r := summit u (by omega)
  have no : ¬Guard a a := fun g => h r w l m ⟨a,x,g⟩
  refine ⟨a,x,deeper x no,?_⟩
  intro s q y
  exact Classical.byContradiction fun e =>
    no (SummitDoubleFail.common y x (large s q).1 t e (sync s r q w))
#print axioms many
end SummitMany
