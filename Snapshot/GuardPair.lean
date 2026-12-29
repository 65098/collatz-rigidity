-- Lean 4.19 / 4.30.0-rc2. Requires SideSplit.
import SideSplit
namespace GuardPair
open CrossScale Clock24 GateTest FloorRoot StableEntry TwinMinimum CycleArms
open SpineFan SideSplit

theorem adjacent {a t : Nat} (u : a%3≠0) (l : 1<a) (g : Guard a a)
    (p : 0<t) (e : run a t=a) :
    Side a (T a) ∧ Side a (T (T a)) ∧ AdjacentCycle.Edge (T a) (T (T a)) ∧ T a≠a := by
  have b : a≤T a := g 1 _ 0 (GateTest.unit a 1 u) rfl
  have c : a≤T (T a) := g 2 _ 0 (GateTest.unit a 2 u) rfl
  have o : a%2=1 := by unfold T at b;split at b <;> omega
  have m : T a=(3*a+1)/2 := by simp [T,o]
  have r : T a%2=1 := by
    unfold T at c
    rw [if_neg (by omega : ¬a%2=0)] at c
    split at c <;> omega
  have w : T (T a)=(3*T a+1)/2 := by rw [T,if_neg (by omega : ¬T a%2=0)]
  have h : Hits a (T a) := CycleArms.reverse p e 1
  have k : Hits a (T (T a)) := CycleArms.reverse p e 2
  exact ⟨⟨⟨1,rfl⟩,h,off o rfl h⟩,
    ⟨⟨2,rfl⟩,k,off r rfl (CycleArms.trans k ⟨1,rfl⟩)⟩,⟨r,by omega⟩,by omega⟩

def Exact (a x n : Nat) := run x n=a ∧ ∀ i<n, run x i≠a

theorem firstRoot {a w x i R : Nat} (s : Side a w) (p : run x i=2*w)
    (q : Exact a w R) : Exact a x (i+1+R) := by
  have e : run x (i+1)=w := by rw [run,p];simp [T]
  refine ⟨by rw [shifted,e,q.1],?_⟩
  intro n l h
  by_cases v : n≤i
  · exact s.2.2 (CycleArms.trans s.2.1
      ⟨i-n,by rw [← h,← shifted,Nat.add_sub_of_le v,p]⟩)
  · exact q.2 (n-(i+1)) (by omega) (by rw [← e,← shifted,Nat.add_sub_of_le (by omega),h])

def Locked (a R x y : Nat) := ∃ i j, PairTrace.First x y i ∧ PairTrace.First y x j ∧
  run x i=T a ∧ run y j=T (T a) ∧ Exact a x (i+(R+1)) ∧ Exact a y (j+R)

theorem lock {a t : Nat} (u : a%3≠0) (l : 1<a) (g : Guard a a)
    (p : 0<t) (e : run a t=a) :
    ∃ R, ∀ x y, Hits (2*T a) x → Hits (2*T (T a)) y → Locked a R x y := by
  obtain ⟨s,r,h,n⟩ := adjacent u l g p e
  obtain ⟨R,b,m⟩ := FloorUnion.least (P:=fun i => run (T (T a)) i=a) r.2.1
  have q : Exact a (T (T a)) R := ⟨b,fun _ v c => Nat.not_le_of_gt v (m _ c)⟩
  have w : Exact a (T a) (R+1) := by
    refine ⟨by rw [Nat.add_comm,shifted];exact b,?_⟩
    intro i v c
    cases i with
    | zero => exact n c
    | succ i =>
      rw [Nat.add_comm,shifted] at c
      exact q.2 i (by omega) c
  refine ⟨R,?_⟩
  rintro x y ⟨i,ix⟩ ⟨j,jy⟩
  have f := CycleArms.trans r.2.1 s.1
  have z := CycleArms.trans s.2.1 r.1
  have ne := Nat.ne_of_lt h.2.2.2
  exact ⟨_,_,entry ix jy s.2.2 r.2.2 f z ne,entry jy ix r.2.2 s.2.2 z f (Ne.symm ne),
    by rw [run,ix];simp [T],by rw [run,jy];simp [T],firstRoot s ix w,firstRoot r jy q⟩
#print axioms lock
end GuardPair
