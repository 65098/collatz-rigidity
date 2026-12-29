import GuardedCount

namespace GuardedJoin
open CrossScale Clock24 StableEntry FloorRoot PrimitiveRoots FloorUnion GuardedCount

def Joint (a y : Nat) := y%3≠0 ∧ ∃ s t, run y s=run a t

theorem canonical {a y : Nat} (p : Joint a y) : ∃ s t, Join a y s t := by
  obtain ⟨u,s,t,e⟩ := p
  obtain ⟨i,w,h⟩ := least (P:=fun k => Hits (run y k) a) ⟨s,t,e.symm⟩
  obtain ⟨j,f,g⟩ := least (P:=fun k => run a k=run y i) w
  exact ⟨i,j,u,f.symm,fun k l z => Nat.not_le_of_gt l (h k z),
    fun k l z => Nat.not_le_of_gt l (g k z)⟩

theorem band {a y : Nat} (g : Guard a a) (p : Joint a y) (l : 3*y+1<4*a) :
    a≤y ∧ (y%36=7 ∨ y%36=19 ∨ y%36=23 ∨ y%36=31) := by
  obtain ⟨s,t,h⟩ := canonical p
  exact GuardedCount.band g h l

/-- Count sources directly, without a separate table of clocks. -/
theorem count {a B : Nat} (g : Guard a a) (range : 3*B+1<4*a) (lo : a≤B) :
    tally (Joint a) (B+1) ≤ 4*((B-a)/36+1) := by
  let tag := fun y => 4*((y-a)/36)+code y
  apply cover _ (fun v y => Joint a y ∧ tag y=v)
  · intro y l u
    have h := (band g u (by omega)).1
    refine ⟨tag y,?_,u,rfl⟩
    unfold tag code
    repeat' first | omega | split
  · rintro v _ i l j b ⟨p,e⟩ ⟨q,d⟩
    have a1 := band g p (by omega)
    have a2 := band g q (by omega)
    unfold tag code at e d
    split at e <;> split at d <;> repeat' first | omega | split at e | split at d

end GuardedJoin
