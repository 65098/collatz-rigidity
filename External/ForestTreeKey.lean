import ForestGridResult

namespace ForestTreeKey
open FloorVisits CrossScale Clock24

def Same (b x y : ℕ) := ∃ t z, Landing (2^b) x z t ∧ Landing (2^b) y z t ∧ odds x t=odds y t

theorem symm {b x y : ℕ} (h : Same b x y) : Same b y x := by
  obtain ⟨t,z,u,v,e⟩ := h
  exact ⟨t,z,v,u,e.symm⟩

theorem unique {B x t u z w : ℕ} (l : Landing B x z t) (r : Landing B x w u) :
    t=u ∧ z=w := by
  have e : t=u := le_antisymm
    (le_of_not_gt fun h => (l.2.2 u h).not_ge (r.1.le.trans r.2.1))
    (le_of_not_gt fun h => (r.2.2 t h).not_ge (l.1.le.trans l.2.1))
  subst u
  exact ⟨rfl,l.1.symm.trans r.1⟩

theorem trans {b x y z : ℕ} (h : Same b x y) (g : Same b y z) : Same b x z := by
  obtain ⟨t,w,p,q,e⟩ := h
  obtain ⟨u,v,r,s,d⟩ := g
  obtain ⟨rfl,rfl⟩ := unique q r
  exact ⟨_,_,p,s,e.trans d⟩

theorem lower {b c x y t z : ℕ} (le : b≤c) (h : Same c x y)
    (L : Landing (2^b) x z t) : Same b x y := by
  obtain ⟨u,w,p,q,e⟩ := h
  have a := Nat.pow_le_pow_right (by decide : 0<2) le
  have l : u≤t := le_of_not_gt fun k => (p.2.2 t k).not_ge (L.1.le.trans (L.2.1.trans a))
  have eq (j : ℕ) (m : u≤j) : run y j=run x j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le m
    rw [shifted,shifted,p.1,q.1]
  refine ⟨t,z,L,⟨(eq t l).trans L.1,L.2.1,?_⟩,?_⟩
  · intro i I
    rcases lt_or_ge i u with k|k
    · exact a.trans_lt (q.2.2 i k)
    rw [eq i k]
    exact L.2.2 i I
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds,p.1,q.1,e]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeKey.symm, #[`ForestTreeKey.Same]),
      (`ForestTreeKey.unique, #[`FloorVisits.Landing]),
      (`ForestTreeKey.trans, #[`ForestTreeKey.unique]),
      (`ForestTreeKey.lower, #[`ChargeLanding.splitOdds,``shifted,`Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTreeKey
