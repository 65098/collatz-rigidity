import StableEntry

namespace StablePort
open StableEntry CrossScale Clock24 FloorRoot

/-- An earlier encounter with the root orbit would put b on that orbit. -/
theorem splice {a b x r t z : Nat} (off : ¬Hits b a) (e : run x r=b)
    (f : First a b t) (v : run b t=z) :
    First a x (r+t) ∧ run x (r+t)=z := by
  have u : run x (r+t)=run b t := by rw [shifted,e]
  refine ⟨⟨by rw [u];exact f.1,?_⟩,u.trans v⟩
  intro i l h
  by_cases p : i<r
  · obtain ⟨j,w⟩ := h.1
    exact off ⟨j+(r-i),by rw [shifted,w,← shifted,Nat.add_sub_of_le (by omega),e]⟩
  · apply f.2 (i-r) (by omega)
    rwa [← e,← shifted,Nat.add_sub_of_le (by omega)]

/-- Every time at the root splits into the prefix to b, the fixed segment
from b to z, and a (possibly zero) return time from z to a. -/
theorem rootTime {a b x r t z n : Nat} (g : Guard a x) (off : ¬Hits b a)
    (e : run x r=b) (f : First a b t) (v : run b t=z) :
    run x n=a ↔ ∃ s, n=r+t+s ∧ run z s=a := by
  obtain ⟨q,w⟩ := splice off e f v
  constructor
  · intro h
    have l : r+t≤n := Nat.le_of_not_lt fun p =>
      q.2 n p ⟨⟨0,by rw [run,h]⟩,g n⟩
    exact ⟨n-(r+t),by omega,by rw [← w,← shifted,Nat.add_sub_of_le l,h]⟩
  · rintro ⟨s,rfl,h⟩
    rw [shifted,w,h]

theorem firstRoot {a b x r t z s : Nat} (m : Minimum a) (off : ¬Hits b a)
    (e : run x r=b) (f : First a b t) (v : run b t=z)
    (h : run z s=a) (l : ∀ u<s, run z u≠a) :
    run x (r+t+s)=a ∧ ∀ n<r+t+s, run x n≠a := by
  have w := (splice off e f v).2
  have p : run x (r+t+s)=a := by rw [shifted,w,h]
  refine ⟨p,?_⟩
  intro n hn hit
  obtain ⟨u,q,d⟩ := (rootTime (protect m ⟨_,p⟩) off e f v).mp hit
  exact l u (by omega) d

end StablePort
