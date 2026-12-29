-- Lean 4.30.0-rc2, requires FloorRootDensity (external Mazur bridge) + CycleArms.
import AdjacentCycle
import FloorRootDensity

namespace AdjacentDensity
open AdjacentCycle PairDelay CycleArms FloorRoot OddCharge WordCover FoldShell Classical

noncomputable def mass (N M : Nat) :=
  pairs N M (fun i j => AdjacentCycle.Event (N+i) (M+j))

theorem lower {b c : Nat} (p : ∀ x y, Hits b x → Hits c y → AdjacentCycle.Event x y)
    (N M : Nat) :
    sum (indicator b) N N * sum (indicator c) M M ≤ mass N M := by
  unfold mass pairs sum
  rw [Nat.mul_comm,← TripleAverage.scale]
  apply HubVariance.mono
  intro i _
  rw [Nat.mul_comm,← TripleAverage.scale]
  apply HubVariance.mono
  intro j _
  unfold indicator bit
  split
  next g =>
    split
    next h => rw [if_pos (p _ _ g h)]
    · omega
  · omega

theorem positive (e : Exotic) :
    ∃ C L : Nat, ∀ N M, L≤N → L≤M → N*M≤C*mass N M := by
  obtain ⟨z,v,g,b,c,o,u,r,w,f⟩ := edge e
  obtain ⟨a,l,h⟩ := FloorRootDensity.shell b o u
  obtain ⟨d,k,t⟩ := FloorRootDensity.shell c r w
  have p (x y : Nat) (s : Hits b x) (q : Hits c y) : AdjacentCycle.Event x y := by
    obtain ⟨i,j,p1,p2,e1,e2⟩ := f x y s q
    exact ⟨i,j,p1,p2,by rwa [e1,e2]⟩
  refine ⟨a*d,l+k,?_⟩
  intro N M n m
  have e := Nat.mul_le_mul (h N (by omega)) (t M (by omega))
  rw [Nat.mul_mul_mul_comm] at e
  exact Nat.le_trans e (Nat.mul_le_mul_left _ (lower p N M))

theorem zero (e : ¬Exotic) (N M : Nat) (n : 1<N) (m : 1<M) : mass N M=0 := by
  have f (i j : Nat) : ¬AdjacentCycle.Event (N+i) (M+j) :=
    fun p => e (criterion (by omega) (by omega) (subset p))
  simp only [mass,pairs,bit,if_neg (f _ _),Competition.empty]

theorem equivalence :
    Exotic ↔ ∃ C L : Nat, ∀ N M, L≤N → L≤M → N*M≤C*mass N M := by
  refine ⟨positive,?_⟩
  rintro ⟨C,L,p⟩
  apply Classical.byContradiction
  intro g
  have t := p (L+2) (L+2) (by omega) (by omega)
  rw [zero g _ _ (by omega) (by omega),Nat.mul_zero] at t
  exact Nat.not_le_of_gt (Nat.mul_pos (by omega) (by omega)) t
#print axioms equivalence
end AdjacentDensity
