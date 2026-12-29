-- Lean 4.19 / 4.30-rc2. No dependency on either SummitDistinct module.
import SummitSixLoss
namespace SummitOutlet
open CrossScale Clock24 FloorRoot GuardSummit SummitTripleFailure StableEntry

def Falls (a r d : Nat) := ∃ y, y<a ∧ y%3≠0 ∧ Hits (run (3^r-1) d) y

theorem many (P : Nat → Prop) (d : Nat) (pos : 0<d)
    (large : ∀ r, P r → 2*d≤r ∧ r%2=1)
    (sync : ∀ i j, P i → P j → run (3^i-1) d=run (3^j-1) d) :
    ∃ i j, ∀ r, P r → r≠i → r≠j → ∃ a, Family a r ∧ Fails a r ∧ Falls a r d := by
  by_cases h : ∃ i a, P i ∧ Family a i ∧ ¬Falls a i d
  · obtain ⟨i,a,p,x,no⟩ := h
    have tie (r b : Nat) (q : P r) (z : Family b r) (f : ¬Falls b r d) : b=a := by
      obtain ⟨u,e⟩ := x.2.2.2.2.2.2.1
      obtain ⟨v,g⟩ := z.2.2.2.2.2.2.1
      exact Nat.le_antisymm (Nat.le_of_not_gt fun l =>
        f ⟨a,l,x.2.1,u+d,by rw [shifted,e];exact sync i r p q⟩)
        (Nat.le_of_not_gt fun l =>
        no ⟨b,l,z.2.1,v+d,by rw [shifted,g];exact sync r i q p⟩)
    have aux : ∃ j, ∀ r, P r → r≠i → r≠j → ¬Family a r := by
      by_cases w : ∃ j, P j ∧ j≠i ∧ Family a j
      · obtain ⟨j,q,l,y⟩ := w
        exact ⟨j,fun r t u v z => SummitTripleGeneral.impossible
          (large i p).1 (large j q).1 (large r t).1 (Ne.symm l) (Ne.symm u) (Ne.symm v)
          (sync i j p q) (sync j r q t) x.2.2.2.2.2.2.1 y.2.2.2.2.2.2.1 z.2.2.2.2.2.2.1⟩
      exact ⟨i,fun r t u _ z => w ⟨r,t,u,z⟩⟩
    obtain ⟨j,v⟩ := aux
    refine ⟨i,j,?_⟩
    intro r q l m
    obtain ⟨e,o⟩ := large r q
    obtain ⟨b,z⟩ : ∃ b, Family b r := summit o (by omega)
    have g : Falls b r d := Classical.byContradiction fun f =>
      v r q l m (tie r b q z f ▸ z)
    refine ⟨b,z,deeper z ?_,g⟩
    obtain ⟨y,lt,u,t,k⟩ := g
    obtain ⟨s,w⟩ := z.2.2.2.2.2.2.1
    exact fun guard => Nat.not_le_of_gt lt (guard (s+d) y t u (by rw [shifted,w];exact k))
  refine ⟨0,0,?_⟩
  intro r q _ _
  obtain ⟨e,o⟩ := large r q
  obtain ⟨b,z⟩ : ∃ b, Family b r := summit o (by omega)
  have g : Falls b r d := Classical.byContradiction fun f => h ⟨r,b,q,z,f⟩
  refine ⟨b,z,deeper z ?_,g⟩
  obtain ⟨y,lt,u,t,k⟩ := g
  obtain ⟨s,w⟩ := z.2.2.2.2.2.2.1
  exact fun guard => Nat.not_le_of_gt lt (guard (s+d) y t u (by rw [shifted,w];exact k))

open SummitSix SummitSixLoss
theorem four (k : Nat) :
    ∃ u v, ∀ r, Group k r → r≠u → r≠v → ∃ a, Family a r ∧ Fails a r ∧ Falls a r 34 := by
  apply many (Group k) 34 (by decide)
  · rintro r ⟨i,_,rfl⟩
    unfold idx
    omega
  · rintro r s ⟨i,l,rfl⟩ ⟨j,m,rfl⟩
    exact (sync k i l).trans (sync k j m).symm
#print axioms four
end SummitOutlet
