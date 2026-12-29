-- Lean 4.19 / 4.30-rc2
import IslandTenRows
namespace IslandTenCount
open IslandTenBase IslandRules IslandTenLift PrimitiveRoots FloorUnion Classical

theorem transport (N : Nat) :
    tally (fun x => 4*N≤x ∧ Clean x) (8*N) ≤
    129*tally (fun y => N≤y ∧ Open y) (2048*N) := by
  apply sumCover _ _ (fun y x => x=y ∨ IslandTenBase.Map y x)
  · rintro x l ⟨a,p⟩
    by_cases h : x%512∈short
    · obtain ⟨y,q,e,s,t⟩ := route p h
      exact ⟨y,by omega,⟨by omega,q⟩,.inr e⟩
    have z := IslandArms.exclude p.1
    obtain ⟨q,b,c⟩ := p
    exact ⟨x,by omega,⟨by omega,q,by omega,by omega,by omega,h⟩,.inl rfl⟩
  intro y _ _
  let f := fun j : Nat => if h : j<pool.length then
    pool[j].2.1*(y/pool[j].1)+pool[j].2.2 else y
  apply cover _ (fun j x => x=f j)
  · rintro x _ (rfl|⟨u,w,e⟩)
    · exact ⟨128,by decide,by simp [f,show pool.length=128 by rfl]⟩
    obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp w
    have : pool.length=128 := rfl
    exact ⟨j,by omega,by simpa only [f,dif_pos v] using e⟩
  exact fun _ _ _ _ _ _ a b => a.trans b.symm
#print axioms transport
end IslandTenCount
