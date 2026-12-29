import FloorAtomTail

/-! Permanent minimum atoms characterize unbounded injective orbits
inside a single asynchronous meeting class. -/
namespace FloorLadder
open CrossScale Clock24 FloorAtomTail FloorAtom FloorMeet FloorRoot
variable {x y N : ℕ}

theorem last (a : Function.Injective (run x)) (l : x≤N) :
    ∃ i, run x i ≤ N ∧ ∀ j > i, N < run x j := by
  let A := run x ⁻¹' Set.Iic N
  have f : A.Finite := (Set.finite_Iic N).preimage a.injOn
  obtain ⟨i,p,g⟩ := f.exists_maximalFor id A (show A.Nonempty from ⟨0,l⟩)
  exact ⟨i,p,fun j q => lt_of_not_ge (fun e => q.not_ge (g e q.le))⟩

theorem next (a : Function.Injective (run x)) (l : x≤N) :
    ∃ y, N < y ∧ y ≤ (3*N+1)/2 ∧ Hits y x ∧ good y := by
  obtain ⟨i,p,g⟩ := last a l
  let z := run x (i+1)
  have t : N < z := g _ (Nat.lt_succ_self _)
  have u : z%3≠0 ∧ z ≤ (3*N+1)/2 := by
    change N < T (run x i) at t
    change T (run x i)%3≠0 ∧ T (run x i) ≤ (3*N+1)/2
    unfold T at *
    split at t <;> split <;> omega
  let j := Classical.choose (TimedMinimum.attain z)
  have e : run x (i+1+j) = FloorAtomTail.minimum z := shifted ..
  have m : FloorAtomTail.minimum z ≤ z := min_le z 0
  exact ⟨_,e ▸ g (i+1+j) (by omega),m.trans u.2,⟨_,e⟩,FloorAtomTail.unit (GateTest.unit z j u.1)⟩

def persistent (y : ℕ) := ∃ c L : ℕ, ∀ h ≥ L, 2^h ≤ c*(atom h y).card

theorem ladder (a : Function.Injective (run x)) (l : x≤N) :
    ∃ y, N < y ∧ y ≤ (3*N+1)/2 ∧ Hits y x ∧ good y ∧ persistent y := by
  obtain ⟨y,p,q,r,t⟩ := next a l
  exact ⟨y,p,q,r,t,(FloorAtomAll.classify y).mpr t⟩

theorem bounded (a : ¬Function.Injective (run x)) :
    ∃ M, ∀ y, meet x y → good y → y≤M := by
  unfold Function.Injective at a
  push Not at a
  obtain ⟨i,j,t,r⟩ := a
  obtain ⟨i,j,e,l⟩ : ∃ i j, run x i=run x j ∧ i<j := by
    rcases lt_or_gt_of_ne r with h|h
    · exact ⟨i,j,t,h⟩
    exact ⟨j,i,t.symm,h⟩
  let M := (Finset.range j).sup (run x)
  have p (k : ℕ) : run x k ≤ M := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases v : k<j
      · exact Finset.le_sup (f:=run x) (Finset.mem_range.mpr v)
      have g : run x (i+(k-j)) = run x (j+(k-j)) := by rw [shifted,shifted,e]
      rw [Nat.add_sub_of_le (by omega : j≤k)] at g
      exact g.ge.trans (ih _ (by omega))
  refine ⟨M,?_⟩
  rintro y ⟨i,j,t⟩ b
  exact (b.2.2 j).trans (t.ge.trans (p i))

theorem good_iff (x : ℕ) :
    Function.Injective (run x) ↔ ∀ M : ℕ, ∃ y > M, meet x y ∧ good y := by
  constructor
  · intro a M
    obtain ⟨y,v,_,⟨i,t⟩,p,_⟩ := ladder a (le_max_left x M)
    exact ⟨y,(le_max_right ..).trans_lt v,⟨i,0,t⟩,p⟩
  intro g
  by_contra n
  obtain ⟨M,t⟩ := bounded n
  obtain ⟨y,l,e,p⟩ := g M
  exact l.not_ge (t y e p)

theorem criterion (x : ℕ) :
    Function.Injective (run x) ↔ ∀ M : ℕ, ∃ y > M, meet x y ∧ persistent y := by
  simp only [good_iff, persistent, FloorAtomAll.classify, good]

#print axioms last
#print axioms ladder
#print axioms bounded
#print axioms good_iff
#print axioms criterion
end FloorLadder
