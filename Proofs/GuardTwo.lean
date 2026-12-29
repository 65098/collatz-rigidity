import GuardSwitch
import Proofs.GuardDescent

namespace GuardTwo
open GuardSwitch GateTest Clock24 CrossScale

def Four (a : Nat) := a%36=7 ∨ a%36=19 ∨ a%36=23 ∨ a%36=31

theorem band {a : Nat} (ha : 1<a) (u : a%3≠0) (g : Check a 2) : Four a := by
  have lower (i : Nat) (l : i≤2) : a≤run a i :=
    Nat.le_of_not_gt fun h => g _ h (GateTest.unit a i u) 0 (by decide) i l rfl
  have o : a%4=3 := by
    have v := lower 1 (by decide)
    have w := lower 2 (by decide)
    simp only [run,T] at v w
    split at v <;> split at w <;> split at w <;> omega
  have alt : a%3=2 → a%9=5 := by
    intro h
    by_cases e : a%9=5
    · exact e
    have v : run ((2*a-1)/3) 1=a := by simp only [run,T];split <;> omega
    exact False.elim (g ((2*a-1)/3) (by omega) (by omega) 1 (by decide) 0 (by decide) v)
  unfold Four
  omega

theorem criterion :
    (∀ x, 0<x → Converges x) ↔ ∀ a, Four a → ∃ n, ¬Check a n := by
  rw [GuardDescent.criterion]
  constructor
  · intro meet a h
    unfold Four at h
    obtain ⟨y,i,t,l,u,e⟩ := meet a (by omega) (by omega)
    exact ⟨i+t, fun g => g y l u i (by omega) t (by omega) e⟩
  · intro fail a ha u
    apply Classical.byContradiction
    intro no
    have g : StableEntry.Guard a a := by
      intro t y i v e
      exact Nat.le_of_not_gt fun l => no ⟨y,i,t,l,v,e⟩
    obtain ⟨n,h⟩ := fail a (band ha u (pass.mp g 2))
    exact h (pass.mp g n)

end GuardTwo
