import Proofs.SummitDelayProgression

namespace SummitDelayCount
open GuardSummit GuardSparse StableEntry SummitDistinct PrimitiveRoots OddCharge WordCover
open SummitTripleLocal (idx)

/-- The progressions have disjoint exponent intervals. The drop certificates
then force distinct roots, not just distinct exponents. -/
theorem count (K D : Nat) :
    D ≤ tally (fun a => Candidates a ∧ Strong a (a.log2+3*K) ∧ ¬Guard a a)
      (2^(1889+16384*3^(68+2*K)*D)) := by
  obtain ⟨k,l,h⟩ := SummitDelayProgression.progression K
  let M := 3^(68+2*K)
  change k<M at l
  let R := fun a i => ∃ n, idx (k+M*i)≤n ∧ n≤idx (k+M*i)+4 ∧ Family a n ∧ Drop a n 16
  let Q := fun a => Candidates a ∧ Strong a (a.log2+3*K) ∧ ¬Guard a a
  have unique {a i j : Nat} (p : R a i) (q : R a j) : i=j := by
    obtain ⟨n,x,y,f,u⟩ := p
    obtain ⟨m,z,w,g,v⟩ := q
    unfold idx at x y z w
    have eq : n=m := Classical.byContradiction fun ne =>
      SummitDistinct.distinct f g ne (by omega) (by omega) u v rfl
    have e : M*i=M*j := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<M) e
  have ones (n : Nat) : tally (fun _ => True) n=n := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih => rw [bill,ih];simp [bit]
  have c := sumCover (fun _ => True) Q R D (2^(1889+16384*M*D)) 1 (by
      intro i hi _
      obtain ⟨a,n,x,y,f,u,w,g,b,_⟩ := h i
      change n≤idx (k+M*i)+4 at y
      unfold idx at y
      have t := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at t
      have bound : n ≤ 1889+16384*M*D := by rw [Nat.mul_assoc];omega
      exact ⟨a,Nat.lt_of_lt_of_le f.2.2.1 (Nat.pow_le_pow_right (by decide) bound),
        ⟨w,g,b⟩,n,x,by unfold idx;exact y,f,u⟩) (by
      intro a _ _
      unfold tally
      apply FloorUnion.cover _ (fun _ i => R a i)
      · exact fun _ _ p => ⟨0,by decide,p⟩
      · exact fun _ _ _ _ _ _ p q => unique p q)
  rw [ones,Nat.one_mul] at c
  exact c

end SummitDelayCount
