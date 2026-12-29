import StableBasin
import CycleArms
import EffectivePair

namespace StablePrefix
open StableBasin FloorRoot EffectiveScale CrossScale Clock24

theorem branch {a b d x : Nat} (h : Hits a b) (p : Base b x)
    (q : LongClear d x 1 (fun _ => b)) :
    Base a x ∧ LongClear d x 1 (fun _ => a) ∧ ∀ t, run x t = b → 3*d < t := by
  refine ⟨⟨CycleArms.trans p.1 h, p.2⟩, ⟨?_, q.2⟩, ?_⟩
  · rintro s hs ⟨_, _, t, e⟩
    obtain ⟨k, hk⟩ := h
    exact q.1 s hs ⟨0, by decide, k+t, by rw [shifted, hk]; exact e⟩
  · intro t e
    exact Nat.lt_of_not_ge fun ht => q.1 t ht ⟨0, by decide, 0, e.symm⟩

end StablePrefix
