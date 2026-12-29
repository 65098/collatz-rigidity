import FloorExitFiber
import FloorLaw

/-! A lower barrier is crossed at a common depth among ancestors
of a fixed upper-exit row that pass through the same lower exit. -/
namespace FloorTransferHit
open Finset FloorAtomTail FloorCanonical CrossScale Clock24 Q1Retention
open EventualFloorFlow (exit)
variable {N M d z x i j : ℕ} {E : Finset ℕ}

theorem last {t : ℕ} (v : N ≤ minimum (T (run z t))) (w : minimum z<N) :
    ∃ s≤t, exit N (run z s) := by
  have high (j : ℕ) (l : t<j) : N ≤ run z j := by
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show t+1≤j by omega)
    rw [e,shifted]
    exact v.trans (min_le _ r)
  let A := (range (t+1)).filter fun j => run z j<N
  let k := Classical.choose (TimedMinimum.attain z)
  have p : k≤t := le_of_not_gt (fun h => w.not_ge (high k h))
  have b : A.Nonempty := ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),w⟩⟩
  obtain ⟨u,r⟩ := mem_filter.mp (max'_mem A b)
  refine ⟨A.max' b,Nat.le_of_lt_succ (mem_range.mp u),r,?_⟩
  suffices ∀ j, N ≤ run (T (run z (A.max' b))) j from this _
  intro j
  change N ≤ run (run z (A.max' b+1)) j
  rw [←shifted]
  by_cases h : t<A.max' b+1+j
  · exact high _ h
  by_contra! a
  have e := le_max' A (A.max' b+1+j)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩)
  omega

theorem hit (l : N≤M) (a : ∀ y ∈ E, exit M y) (o : z%2=1) (u : z%3≠0)
    (v : S^[d] z ∈ E) (w : minimum z<N) :
    ∃ i≤d, exit N (S^[i] z) ∧ S^[i] z%2=1 ∧ S^[i] z%3≠0 ∧ least (S^[i] z)=least z := by
  obtain ⟨t,r,q,_⟩ := Q3ShellOdd.lift z o d
  have h := l.trans (a _ v).2
  rw [←q] at h
  obtain ⟨s,p,e⟩ := last h w
  have f := (EventualFloorFlow.location e).2.2.1
  have b := Q3ShellOdd.project z s
  rw [od _ o,od _ f] at b
  have k : odds z s ≤ d := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [ChargeLanding.splitOdds] at r
    omega
  refine ⟨_,k,?_⟩
  rw [←b]
  refine ⟨e,f,GateTest.unit z s u,?_⟩
  exact (eq_iff (GateTest.pos z s (by omega)) (by omega)).mpr ⟨0,s,rfl⟩

theorem unique (a : ∀ y ∈ E, exit M y) (v : S^[d] z ∈ E) (w : S^[d] x ∈ E)
    (p : i≤d) (q : j≤d) (e : S^[i] z=S^[j] x) : i=j := by
  have u : S^[d-i] (S^[i] z) ∈ E := by
    rwa [←Function.iterate_add_apply,Nat.sub_add_cancel p]
  have t : S^[d-j] (S^[i] z) ∈ E := by
    rwa [e,←Function.iterate_add_apply,Nat.sub_add_cancel q]
  rcases lt_trichotomy i j with l|l|l
  · apply False.elim
    apply FloorExitFiber.separate a t (show 0<j-i by omega)
    rwa [←Function.iterate_add_apply,show d-j+(j-i)=d-i by omega]
  · exact l
  apply False.elim
  apply FloorExitFiber.separate a u (show 0 < i-j by omega)
  rwa [←Function.iterate_add_apply,show d-i+(i-j)=d-j by omega]

#print axioms last
#print axioms hit
#print axioms unique
end FloorTransferHit
