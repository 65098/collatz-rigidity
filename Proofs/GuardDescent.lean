import GuardFront

namespace GuardDescent
open GateTest FloorRoot StableEntry Clock24 CrossScale WordCover

/-- The two clocks can differ. Convergence of every smaller positive
unit lets a meeting on the forward orbit transfer convergence to a. -/
theorem guarded {a : Nat} (ha : 1<a)
    (small : ∀ y, 0<y → y<a → y%3≠0 → Converges y) :
    ¬Converges a ↔ Guard a a := by
  constructor
  · intro bad t y i u e
    apply Nat.le_of_not_gt
    intro l
    have h := (reach y i).mp (small y (by omega) l u)
    rw [e] at h
    exact bad ((reach a t).mpr h)
  · rintro g ⟨i,h⟩
    exact Nat.not_le_of_gt ha (g i 1 0 (by decide) h.symm)

theorem criterion :
    (∀ x, 0<x → Converges x) ↔
    ∀ a, 1<a → a%3≠0 → ∃ y i t, y<a ∧ y%3≠0 ∧ run y i=run a t := by
  constructor
  · intro all a ha _
    obtain ⟨t,e⟩ := all a (by omega)
    exact ⟨1,0,t,ha,by decide,e.symm⟩
  · intro meet x hx
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,m,_⟩ := FloorRoot.minimum ⟨x,hx,bad⟩
    have self : Hits a a := ⟨0,rfl⟩
    exact (GuardFront.failure self).mpr (meet a m.1 m.2.1) (protect m self)

end GuardDescent
