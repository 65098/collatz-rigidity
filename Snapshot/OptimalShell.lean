import ClockLift
import MultiCover
namespace OptimalShell
open CrossScale Clock24 HeightGain WordCover FoldShell OddCharge
open Classical

def Won (N d x : Nat) := ∃ y, N≤y ∧ y≤2*N ∧ Safe (2*N) y ∧
  ∃ i≤d, ∃ j, run x i=run y j

theorem positive {x : Nat} (p : 0<x) (d : Nat) : 0<run x d := by
  induction d with
  | zero => exact p
  | succ d ih => rw [run]; unfold T;split <;> omega

theorem restore (N z : Nat) (p : 0<z) (h : Safe (2*N) z) (hn : 0<N) :
    ∃ v, N≤2^v*z ∧ 2^v*z≤2*N ∧ Safe (2*N) (2^v*z) := by
  suffices f : ∀ k y, 0<y → N≤y+k → Safe (2*N) y →
      ∃ v, N≤2^v*y ∧ 2^v*y≤2*N ∧ Safe (2*N) (2^v*y) by
    exact f N z p (by omega) h
  intro k
  induction k with
  | zero =>
    intro y _ g s
    exact ⟨0,by simpa using g,by simpa using ((ExitSieve.step _ _ (by omega)).mp s).1,
      by simpa using s⟩
  | succ k ih =>
    intro y t g s
    by_cases l : N≤y
    · exact ⟨0,by simpa using l,by simpa using ((ExitSieve.step _ _ (by omega)).mp s).1,
        by simpa using s⟩
    have q : Safe (2*N) (2*y) := by
      apply back _ _ (by omega)
      rw [show T (2*y)=y by unfold T;split <;> omega]
      exact s
    obtain ⟨v,a,b,c⟩ := ih (2*y) (by omega) (by omega) q
    exact ⟨v+1,by rw [Nat.pow_succ,Nat.mul_assoc];exact ⟨a,b,c⟩⟩

theorem optimal (N d x : Nat) (n : 0<N) (p : 0<x) :
    Won N d x ↔ Safe (2*N) (run x d) := by
  constructor
  · rintro ⟨y,_,_,s,i,l,j,e⟩
    have t := frontAll (by omega) s j
    rw [← e] at t
    have q := frontAll (by omega) t (d-i)
    rw [← shifted,Nat.add_sub_of_le l] at q
    exact q
  · intro s
    obtain ⟨v,a,b,c⟩ := restore N (run x d) (positive p d) s n
    exact ⟨_,a,b,c,d,Nat.le_refl _,v,(ClockLift.delay v _).1.symm⟩

theorem count (N d : Nat) (p : 0<N) :
    bill (fun i => bit (¬ Won N d (N+i))) N = MultiCover.tail N d N N := by
  have h (i : Nat) : bit (¬ Won N d (N+i)) = miss (2*N) (run (N+i) d) := by
    rw [optimal _ _ _ p (by omega)]
    by_cases a : Safe (2*N) (run (N+i) d) <;> simp [a,miss,bit]
  simp only [h,MultiCover.tail]

theorem residual (N d x : Nat) (h : 0<N) (p : 0<x) :
    (¬ Won N d x ∧ Won N (d+1) x) ↔
    2*N < run x d ∧ Safe (2*N) (run x (d+1)) := by
  rw [optimal _ _ _ h p,optimal _ _ _ h p,ExitSieve.step _ (run x d) (by omega),run]
  by_cases a : Safe (2*N) (T (run x d)) <;> simp [a]

theorem escape (N d x : Nat) (h : 0<N) (p : 0<x) (s : ∃ j, run x j=1) :
    ¬ Won N d x ↔ ∃ i, d≤i ∧ 2*N < run x i := by
  rw [optimal _ _ _ h p]
  constructor
  · intro no
    obtain ⟨i,e⟩ := (reach x d).mp s
    apply Classical.byContradiction
    intro a
    apply no
    refine ⟨i,e,?_⟩
    intro j _
    rw [← shifted]
    exact Nat.le_of_not_lt (fun w => a ⟨d+j,by omega,w⟩)
  · rintro ⟨i,l,e⟩ a
    have q := ((ExitSieve.step _ _ (by omega)).mp (frontAll (by omega) a (i-d))).1
    rw [← shifted,Nat.add_sub_of_le l] at q
    omega
#print axioms optimal
#print axioms count
#print axioms residual
#print axioms escape
end OptimalShell
