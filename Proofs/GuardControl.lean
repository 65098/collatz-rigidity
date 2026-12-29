import PortControl

namespace GuardControl
open StableEntry FloorRoot GateTest CrossScale Clock24

theorem root {a x : Nat} (g : Guard a x) (h : Hits a x) : Guard a a := by
  obtain ⟨k, e⟩ := h
  intro t y i u r
  exact g (k+t) y i u (by rw [shifted, e, r])

/-- The witness 1 is itself a unit modulo 3. No restriction on a modulo 3 is needed. -/
theorem nonconverges {a : Nat} (p : 1 < a) (g : Guard a a) : ¬Converges a := by
  rintro ⟨t, e⟩
  exact Nat.not_le_of_gt p (g t 1 0 (by decide) e.symm)

theorem seven {x : Nat} (h : Hits 7 x) : ¬Guard 7 x := by
  intro g
  exact nonconverges (by decide : 1 < 7) (root g h) PortControl.control.1

end GuardControl
