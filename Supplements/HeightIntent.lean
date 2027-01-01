import HeightGain
namespace HeightIntent
open HeightGain
theorem sharp (m : Nat) (p : 0<m) :
    ∀ H : Nat, (∀ v, m≤v → v<2*m → Peak v ≤ H) ↔ 82944*m ≤ H+41392 := by
  intro H
  constructor
  · intro h
    have e := h (2*m-1) (by omega) (by omega)
    unfold Peak at e
    omega
  · intro h v l u
    unfold Peak
    omega

theorem doublingFails (m : Nat) (p : 3≤m) :
    ∃ v, m≤v ∧ v<2*m ∧ ¬ Safe (2*(32768*m)) (N v) := by
  refine ⟨2*m-1,by omega,by omega,blocked _ _ (by omega) ?_⟩
  unfold Peak
  omega

theorem prescribed (j : Nat) :
    let v := (2^(486*j+1)-2)/729
    ¬Safe (2*N v) (N v) ∧ Safe (2*N v) (N v+6) ∧ Safe (Peak v) (N v) := by
  obtain ⟨v,e⟩ := family j
  have w : (2^(486*j+1)-2)/729 = v := by unfold End at e; omega
  dsimp only
  rw [w]
  exact gain v _ e
#print axioms sharp
#print axioms doublingFails
#print axioms prescribed
end HeightIntent
