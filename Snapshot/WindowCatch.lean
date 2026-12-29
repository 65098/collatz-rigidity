-- Lean 4.19.0, core snapshot with DelaySchedule and ExitTransport.
import DelaySchedule
import ExitTransport

namespace WindowCatch
open CrossScale Clock24 FloorVisits InverseExit ChargeLanding SharedTrace DelaySchedule

-- A witness remains on the same listed orbit. Keep the exact signed odd-clock
-- difference as an equality of sums, without subtracting natural numbers.
theorem extend {x u i j n : Nat} (meet : run u j=run x i) (before : i≤n) :
    run u (j+(n-i))=run x n ∧
    odds u (j+(n-i))+odds x i=odds x n+odds u j := by
  have e := splitOdds x i (n-i)
  rw [Nat.add_sub_of_le before] at e
  constructor
  · rw [shifted,meet,← shifted,Nat.add_sub_of_le before]
  · rw [splitOdds,meet];omega

def Seen (x n m : Nat) (U : Nat → Nat) :=
  ∃ s≤n, Trace m U (run x s)

theorem exactTime (x n m : Nat) (U : Nat → Nat) :
    Seen x n m U ↔ Trace m U (run x n) := by
  constructor
  · rintro ⟨s,h,a,b,t,e⟩
    exact ⟨a,b,_,(extend e h).1⟩
  · exact fun h => ⟨n,Nat.le_refl _,h⟩

theorem atLabel {j N i z r k m : Nat} {U : Nat → Nat}
    (p : Landing (2^j) (N+i) z r) :
    Catch j N k m U i ↔ Trace m U (run z (9*k)) := by
  rw [← p.1,← shifted,← exactTime]
  constructor
  · rintro ⟨w,t,h,q⟩
    rw [(lowUnique p h).1];exact q
  · exact fun q => ⟨z,r,p,q⟩

-- For a chosen lower tag the undecided case is precisely whether the
-- crossing occurs before the deadline. No deadline on the listed orbit.
theorem sandwich {B C x z w r d t m : Nat} {U : Nat → Nat}
    (p : Landing B x z r) (q : Landing C z w d) :
    (d≤t ∧ Trace m U w → Seen x (r+t) m U) ∧
    (Seen x (r+t) m U → d<t ∨ Trace m U w) := by
  have a : run x (r+d)=w := by rw [shifted,p.1,q.1]
  constructor
  · rintro ⟨h,f⟩
    exact ⟨r+d,by omega,by rwa [a]⟩
  · rintro ⟨s,h,g⟩
    by_cases v : d<t
    · exact Or.inl v
    · right
      rw [← a,← exactTime];exact ⟨s,by omega,g⟩

-- If a clock offset is requested, it survives the projection without loss.
theorem upperClock {B C x z w r d t u i j : Nat}
    (p : Landing B x z r) (q : Landing C z w d)
    (slow : t≤d) (early : i≤r+t) (meet : run u j=run x i) :
    ∃ f, run u f=w ∧ odds u f+odds x i=odds x r+odds z d+odds u j := by
  obtain ⟨a,e⟩ := extend meet (show i≤r+d by omega)
  rw [shifted x,p.1,q.1] at a
  rw [splitOdds x r,p.1] at e
  exact ⟨_,a,e⟩

theorem catchAtCut {j N i C z w r d k m : Nat} {U : Nat → Nat}
    (p : Landing (2^j) (N+i) z r) (q : Landing C z w d) :
    (d≤9*k ∧ Trace m U w → Catch j N k m U i) ∧
    (Catch j N k m U i → d<9*k ∨ Trace m U w) := by
  rw [atLabel p,← p.1,← shifted,← exactTime]
  exact sandwich p q

theorem lowerList {B C x z w r d t : Nat}
    (p : Landing B x z r) (q : Landing C z w d) (pos : 0<w) (fast : d≤t) :
    Seen x (r+t) C (fun a => a+1) := by
  apply (sandwich p q).1
  exact ⟨fast,w-1,by have := q.2.1;omega,0,by simp [run,show w-1+1=w by omega]⟩

#print axioms atLabel
#print axioms upperClock
#print axioms catchAtCut
#print axioms lowerList
end WindowCatch
