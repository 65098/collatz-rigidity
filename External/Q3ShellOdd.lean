-- Lean 4.30.0-rc2. Uses the integrated module Q1Retention.
import Q3ShellOrbit
import Q1Retention
namespace Q3ShellOdd
open Clock24 CrossScale Q1Retention

theorem project (x d : ℕ) : oddPart (run x d) = S^[odds x d] (oddPart x) := by
  induction d with
  | zero => simp [odds,run]
  | succ d ih =>
    rw [odds,run]
    by_cases a : run x d%2=0
    · rw [a,Nat.add_zero,←ih,T,if_pos a]
      exact (ev _).symm.trans (congrArg oddPart (show 2*(run x d/2)=run x d by omega))
    · have b : run x d%2=1 := by omega
      rw [b,Function.iterate_succ_apply',←ih,od _ b]; rfl

theorem strip (x : ℕ) (p : 0<x) : ∃ d, odds x d=0 ∧ run x d=oddPart x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases a : x%2=0
    · obtain ⟨d,v,w⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨1+d,?_⟩
      rw [ChargeLanding.splitOdds,shifted,show run x 1=x/2 by simp [run,T,a],v,w]
      exact ⟨by simp [odds,run,a],(ev _).symm.trans (congrArg oddPart (by omega))⟩
    · exact ⟨0,rfl,(od x (by omega)).symm⟩

theorem lift (z : ℕ) (a : z%2=1) (i : ℕ) : ∃ d, odds z d=i ∧ run z d=S^[i] z ∧ run z d%2=1 := by
  induction i with
  | zero => exact ⟨0,rfl,rfl,a⟩
  | succ i ih =>
    obtain ⟨d,v,w,u⟩ := ih
    have p := tpos (run z d) (by omega)
    obtain ⟨l,e,f⟩ := strip _ p
    refine ⟨d+1+l,?_⟩
    rw [ChargeLanding.splitOdds,shifted z (d+1) l,odds,show run z (d+1)=T (run z d) from rfl,e,v,u,f,Nat.add_zero]
    exact ⟨rfl,by rw [Function.iterate_succ_apply',←w];rfl,(description _ p).2.1⟩

theorem visits {z N H : ℕ} {I : Finset ℕ} (a : z%2=1)
    (w : ∀ i∈I, i≤N) (p : ∀ i∈I, S^[i] z<2^H)
    (q : ∀ i∈I, ∀ j : ℕ, 0<j → j≤N → S^[j] (S^[i] z) ≠ S^[i] z) :
    I.card ≤ 32*2^Q3ShellCount.cut H := by
  choose t b c d using lift z a
  refine Q3ShellOrbit.bound (t:=t) (z:=z) (c:=0) (N:=N)
    (fun i u => ⟨w i u,by simp [b]⟩) (fun i u => ?_) ?_
  · rw [c];exact ⟨orbitPos z (by omega) i,p i u⟩
  intro i u j _ v l e
  have r := project (run z (t i)) j
  rw [e,od _ (d i),c] at r
  rw [c] at v l
  exact q i u _ v l r.symm
#print axioms visits
end Q3ShellOdd
