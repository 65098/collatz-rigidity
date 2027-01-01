import Proofs.Bridge
import Proofs.GuardSparse
import Proofs.GuardAdjacent
namespace FourIntent
open GateTest CrossScale Clock24 GuardTwo GuardSwitch GuardSparse

theorem two (a : Nat) : Four a ↔ 1<a ∧ a%3≠0 ∧ Check a 2 := by
  refine ⟨?_,fun ⟨l,u,c⟩ => band l u c⟩
  intro h
  unfold Four at h
  refine ⟨by omega,by omega,?_⟩
  intro y b u i p t q
  have e : a%2≠0 := by omega
  have f : ((3*a+1)/2)%2≠0 := by omega
  have cases (j : Nat) (k : j ≤ 2) : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases i p with rfl|rfl|rfl <;>
    rcases cases t q with rfl|rfl|rfl <;>
    simp only [run,T,if_neg e,if_neg f] <;>
    (try split)
  all_goals try split
  all_goals first | omega | (rcases (show y%3=1 ∨ y%3=2 by omega) with hu|hu <;> omega)

theorem intrinsic (a : Nat) :
    Candidates a ↔ 1<a ∧ a%3≠0 ∧ Check a a.log2 := by
  constructor
  · rintro ⟨f,c⟩
    exact ⟨((two a).mp f).1,((two a).mp f).2.1,c⟩
  rintro ⟨l,u,c⟩
  refine ⟨band l u (restrict c ?_),c⟩
  apply (Nat.le_log2 (by omega)).mpr
  apply Classical.byContradiction
  intro z
  have : a=2 := by omega
  subst a
  exact c 1 (by decide) (by decide) 0 (by decide) 1 (by decide) rfl
#print axioms two
#print axioms intrinsic
end FourIntent
namespace FourIntent
open CrossScale
theorem ordinary :
    (∀ x : Nat, 0<x → ∃ n, TriplePath.orbit x n = 1) ↔
    ∀ a : Nat, 1<a → a%3≠0 →
      (∀ y<a, y%3≠0 → ∀ i≤a.log2, ∀ t≤a.log2, run y i≠run a t) →
      ∃ y<a, y%3≠0 ∧ ∃ i t, a.log2 < max i t ∧ run y i=run a t := by
  change (∀ x : Nat, 0<x → TriplePath.hits x) ↔ _
  simp only [CollatzResearch.ordinary_iff_shortcut]
  constructor
  · intro h a l _ c
    obtain ⟨n,e⟩ := h a (by omega)
    refine ⟨1,l,by decide,0,n,?_,e.symm⟩
    exact Nat.lt_of_not_ge fun k => c 1 l (by decide) 0 (by omega) n (by omega) e.symm
  intro h
  apply GuardSparse.criterion.mpr
  intro a q
  obtain ⟨l,u,c⟩ := (intrinsic a).mp q
  obtain ⟨y,b,v,i,t,g,e⟩ := h a l u c
  exact ⟨max i t,g,fun z => z y b v i (by omega) t (by omega) e⟩
#print axioms ordinary
end FourIntent
