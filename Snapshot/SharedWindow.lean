-- Lean 4.19.0. SharedFloors + GatePacking.union (SharedGate).
import SharedFloors
import GatePacking
namespace SharedWindow
open SharedFloors SharedGate PrimitiveRoots PrimitiveTail ForwardFloors MobileTail
open FloorUnion FloorVisits CrossScale Clock24 OddCharge WordCover Classical

-- A short inverse history forces a high floor until just before the cut.
theorem early {B x z t H l : Nat} (p : Landing B x z t) (size : B<2^l)
    (q : ¬Long (2^l) H z) (i : Nat) (r : i+H≤t) :
    HighFloor B (run x i) := by
  intro y j _ e
  apply Nat.lt_of_not_ge
  intro b
  exact q ⟨y,by omega,j+(t-i),by omega,by rw [shifted,e,← shifted,Nat.add_sub_of_le (by omega),p.1]⟩

-- All ancestors below the cut, including those reached by an arbitrarily long
-- initial path from an anchor u, can only contribute in ONE window.
theorem window {B l H u z r : Nat} (size : B<2^l) (q : ¬Long (2^l) H z)
    (e : run u r=z) (low : z≤B) :
    ∃ s, (run u s≤B ∧ ∀ i, run u i≤B → s≤i) ∧ ∃ j<H, run u (s+j)=z := by
  obtain ⟨s,h,g⟩ := least (P:=fun s => run u s≤B) ⟨r,by simpa only [e] using low⟩
  have a := g r (by simpa only [e] using low)
  have b : run (run u s) (r-s)=z := by rw [← shifted,Nat.add_sub_of_le a,e]
  exact ⟨s,⟨h,g⟩,r-s,Nat.lt_of_not_ge (fun w => q ⟨_,by exact Nat.lt_of_le_of_lt h size,_,w,b⟩),
    by rw [shifted,b]⟩

def Reached (B n N u i : Nat) :=
  ∃ z, Arrive B n N z i ∧ ∃ r, run u r=z

theorem meet {B n N i u z t p r : Nat} (a : Landing B (N+i) z t) (s : t≤n)
    (l : p≤t) (e : run (N+i) p=run u r) : Reached B n N u i :=
  ⟨z,⟨t,s,a⟩,r+(t-p),by rw [shifted,← e,← shifted,Nat.add_sub_of_le l,a.1]⟩

theorem fiber (B n N W u l k : Nat) (cap : 2*n≤B) (size : n*(2*N)<B*W)
    (level : B<2^l) :
    tally (fun i => Reached B n N u i ∧ ¬BadCut B n N l k i) N ≤ 2*W*(n+1)*(9*k) := by
  by_cases h : ∃ s, run u s≤B
  · obtain ⟨s,v,g⟩ := least h
    apply GatePacking.union _ (fun j => Arrive B n N (run u (s+j)))
    · rintro i _ ⟨⟨z,a,r,e⟩,f⟩
      obtain ⟨t,p,b⟩ := a
      obtain ⟨s',⟨v',g'⟩,j,h',w⟩ := window level
        (H:=9*k) (fun q => f ⟨z,⟨t,p,b⟩,q⟩) e b.2.1
      have c := Nat.le_antisymm (g _ v') (g' _ v)
      exact ⟨j,h',by rw [c,w];exact ⟨t,p,b⟩⟩
    · exact fun _ _ => perTarget _ _ _ _ _ cap size
  · have v (i : Nat) : ¬Reached B n N u i := by
      rintro ⟨z,⟨_,_,a⟩,r,e⟩
      exact h ⟨r,by rw [e];exact a.2.1⟩
    simp [tally,bit,v,Competition.empty]

theorem batch (B n N W l k m : Nat) (U : Nat → Nat)
    (cap : 2*n≤B) (size : n*(2*N)<B*W) (level : B<2^l) (depth : 9*k≤l) :
    20^k*tally (fun i => ∃ j<m, Reached B n N (U j) i) N ≤
    (2*W*(n+1))*(22*(9*k+1)*(19^k*2^l))+20^k*(2*W*(n+1)*(9*k)*m) := by
  let P := fun i => ∃ j<m, Reached B n N (U j) i
  let Q := BadCut B n N l k
  have a : tally (fun i => P i ∧ ¬Q i) N ≤ 2*W*(n+1)*(9*k)*m := by
    apply GatePacking.union _ (fun j i => Reached B n N (U j) i ∧ ¬Q i)
    · rintro i _ ⟨⟨j,h,p⟩,q⟩;exact ⟨j,h,p,q⟩
    · exact fun _ _ => fiber _ _ _ _ _ _ _ cap size level
  have b : tally P N ≤ tally Q N+tally (fun i => P i ∧ ¬Q i) N := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases h : Q i <;> simp [bit,h] <;> split <;> omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  rw [Nat.mul_add]
  exact Nat.add_le_add (transfer _ _ _ _ _ _ cap size level depth) (Nat.mul_le_mul_left _ a)

#print axioms early
#print axioms window
#print axioms batch
end SharedWindow
