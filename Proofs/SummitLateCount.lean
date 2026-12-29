import SummitRuns
import Proofs.SummitPacking

namespace SummitLateCount
open GuardSummit SummitRuns PrimitiveRoots Clock24 CrossScale

/-- Only the time on the root trajectory is bounded. -/
def Fast (a T : Nat) :=
  ∃ y<a, y%3≠0 ∧ ∃ i t, t≤T ∧ run y i=run a t

/-- A collision at or before a summit visit would put a smaller unit
in the summit basin. This applies to every visit, including returns. -/
theorem before {a n y i t j : Nat} (f : Family a n)
    (hit : run a j=3^n-1) (lt : y<a) (u : y%3≠0) (e : run y i=run a t) : j<t := by
  apply Nat.lt_of_not_ge
  intro l
  have z : run y (i+(j-t))=3^n-1 := by
    rw [shifted,e,← shifted,Nat.add_sub_of_le l,hit]
  exact Nat.not_lt_of_ge (f.2.2.2.2.2.2.2 y u ⟨_,z⟩) lt

theorem time {a n T j : Nat} (f : Family a n) (h : Fast a T)
    (hit : run a j=3^n-1) : j<T := by
  obtain ⟨y,l,u,i,t,b,e⟩ := h
  exact Nat.lt_of_lt_of_le (before f hit l u e) b

/-- Only the selected indices need satisfy the exponent lower bound. -/
theorem countOn {a T s D N : Nat} (P : Nat → Prop) (h : Fast a T)
    (g : ∀ i<N, P i → 2*D≤Index s i ∧ Family a (Index s i)) :
    tally P N ≤ T/(D+1)+1 := by
  unfold tally
  apply FloorUnion.cover _ (fun b i => 2*D≤Index s i ∧
    ∃ j, j/(D+1)=b ∧ run a j=3^(Index s i)-1)
  · intro i l p
    obtain ⟨u,f⟩ := g i l p
    obtain ⟨j,e⟩ := f.2.2.2.2.2.2.1
    have q := Nat.le_of_lt (time f h e)
    refine ⟨j/(D+1),?_,u,j,rfl,e⟩
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<D+1)).mpr
    rw [Nat.succ_mul,Nat.mul_comm]
    have := Nat.mod_add_div T (D+1)
    have := Nat.mod_lt T (by omega : 0<D+1)
    omega
  · rintro _ _ i _ k _ ⟨u,j,b,e⟩ ⟨v,t,c,f⟩
    have eq := (SummitPacking.bucket u v e f (b.trans c.symm)).2
    unfold Index at eq
    omega

theorem count {a T s D : Nat} (h : Fast a T) (lo : 2*D≤s) (N : Nat) :
    tally (fun i => Family a (Index s i)) N ≤ T/(D+1)+1 :=
  countOn _ h (fun _ _ f => ⟨by unfold Index;omega,f⟩)

theorem occurrences {a T s D N : Nat} {A : Nat → Nat} (h : Fast a T)
    (lo : 2*D≤s) (f : ∀ i<N, Family (A i) (Index s i)) :
    tally (fun i => A i=a) N ≤ T/(D+1)+1 := by
  apply countOn _ h
  intro i l e
  exact ⟨by unfold Index;omega, e ▸ f i l⟩

end SummitLateCount
