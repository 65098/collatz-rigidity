-- Lean 4.19 / 4.30.0-rc2. StablePorts + PortMinimum + PortTable.
import StablePorts
import PortMinimum
import PortTable
namespace TwinMinimum
open CrossScale Clock24 FloorRoot GateTest PrimitiveRoots CycleArms StableEntry
open PortMinimum LastOdd

-- The level indexed by j is 2^(j+1)*w. The offset removes the cycle edge.
def Side (a w : Nat) := Hits w a ∧ Hits a w ∧ ¬Hits (2*w) w

theorem free {a w : Nat} (s : Side a w) : Free (2*w) := by
  intro t l e
  cases t with
  | zero => omega
  | succ t =>
    apply s.2.2
    exact ⟨t,by rw [Nat.add_comm,shifted,show run (2*w) 1=w by simp [run,T]] at e;exact e⟩

theorem sides {a t : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a) :
    Side a (T a) ∧ Side a (T (T a)) := by
  obtain ⟨edge,_,eq,_⟩ := StablePorts.adjacent m p e
  have b : Hits a (T a) := CycleArms.reverse p e 1
  have c : Hits a (T (T a)) := CycleArms.reverse p e 2
  exact ⟨⟨⟨1,rfl⟩,b,off (by omega : a%2=1) rfl b⟩,
    ⟨⟨2,rfl⟩,c,off edge.1 rfl (CycleArms.trans c ⟨1,rfl⟩)⟩⟩

theorem atSide {a w j x : Nat} (m : Minimum a) (s : Side a w)
    (h : Min (2*w) j x) : a<x ∧ StableBasin.Base a x ∧
    ∃ i, run x i=2*w ∧ run x (i+1)=w ∧ StableEntry.First a x (i+1) := by
  obtain ⟨⟨i,g⟩,u⟩ := base h
  have b : run x (i+1)=w := by rw [run,g];simp [T]
  have q := CycleArms.trans (show Hits w x from ⟨_,b⟩) s.2.1
  have d := protect m q
  have l := d 0 x 0 h.1 rfl
  have no : ¬Hits (2*w) a := fun v => s.2.2 (CycleArms.trans s.2.1 v)
  have ne : a≠x := fun r => no ⟨i,by rw [r,g]⟩
  refine ⟨by omega,⟨q,u⟩,i,g,b,⟨by rw [b];exact s.1,d _⟩,?_⟩
  intro k r f
  exact no (CycleArms.trans f.1 ⟨i-k,by rw [← shifted,Nat.add_sub_of_le (by omega),g]⟩)

theorem cross {a t j k x y : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a)
    (h : Min (2*T a) j x) (g : Min (2*T (T a)) k y) :
    x≠y ∧ ∃ i l, PairTrace.First x y i ∧ PairTrace.First y x l ∧
      StableEntry.First a x i ∧ StableEntry.First a y l ∧
      run x i=T a ∧ run y l=T (T a) := by
  obtain ⟨s,r⟩ := sides m p e
  obtain ⟨_,_,i,b,c,d⟩ := atSide m s h
  obtain ⟨_,_,l,u,v,w⟩ := atSide m r g
  have ne := Nat.ne_of_lt (StablePorts.adjacent m p e).1.2.2.2
  have f := CycleArms.trans r.2.1 s.1
  have q := CycleArms.trans s.2.1 r.1
  have z := CycleArms.entry b u s.2.2 r.2.2 f q ne
  exact ⟨fun eq => z.2 0 (by omega) ⟨0,by rw [eq]⟩,_,_,z,
    CycleArms.entry u b r.2.2 s.2.2 q f (Ne.symm ne),d,w,c,v⟩

theorem jumpClass {w j x y : Nat} (r : w%9=2 ∨ w%9=8)
    (h : Min (2*w) j x) (g : Min (2*w) (j+1) y)
    (small : x<2^j*(2*w)) (l : x<y) :
    j%6=5 ∨ (w%9=2 ∧ j%6=1) ∨ (w%9=8 ∧ j%6=3) := by
  rcases jump h g l with b|⟨b,q,_⟩
  · omega
  have f := (PortTable.table (a:=2*w) (by omega) j).mp ⟨b,q⟩
  unfold PortTable.Row at f
  omega

#print axioms free
#print axioms cross
#print axioms jumpClass
end TwinMinimum

namespace TwinMinimum
open CrossScale Clock24 FloorRoot GateTest PrimitiveRoots CycleArms StableEntry
open PortMinimum LastOdd

theorem joint {a t j x y u v : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a)
    (h : Min (2*T a) j x) (g : Min (2*T a) (j+1) y)
    (b : Min (2*T (T a)) j u) (c : Min (2*T (T a)) (j+1) v)
    (l : x<y) (r : u<v) (s : x<2^j*(2*T a)) (q : u<2^j*(2*T (T a))) :
    (j%6=5 ∨ ((T a)%9=8 ∧ j%6=3)) ∧
    ∃ i k, Port (2*T a) j i ∧ Port (2*T (T a)) j k ∧
      Hits i x ∧ Hits k u ∧ 6*k=9*i+1+4*2^j := by
  obtain ⟨edge,rem,_⟩ := StablePorts.adjacent m p e
  have z := edge.2.2.1
  have F := jumpClass rem h g s l
  have G := jumpClass (.inr z) b c q r
  refine ⟨by omega,?_⟩
  rcases jump h g l with w|⟨i,o,d⟩
  · omega
  rcases jump b c r with w|⟨k,n,f⟩
  · omega
  refine ⟨i,k,o,n,d,f,?_⟩
  have y1 := o.2.2
  have y2 := n.2.2
  rw [edge.2.1,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm (2^j) 3,Nat.mul_assoc] at y2
  rw [← Nat.mul_assoc (2^j),Nat.mul_comm (2^j) 2,Nat.mul_assoc] at y1
  omega

theorem flee {a t : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a) (B : Nat) :
    ∃ K, ∀ j>K, ∀ x, Min (2*T a) j x ∨ Min (2*T (T a)) j x → B<x := by
  obtain ⟨s,r⟩ := sides m p e
  obtain ⟨i,b⟩ := escapes (free s) B
  obtain ⟨k,c⟩ := escapes (free r) B
  exact ⟨i+k,fun j l x h => h.elim (b j (by omega) x) (c j (by omega) x)⟩
#print axioms joint
#print axioms flee
end TwinMinimum
