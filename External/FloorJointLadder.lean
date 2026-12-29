import FloorJointAtom
import FloorRepeat
import FloorLadder

namespace FloorJointAtom
open CrossScale FloorCanonical FloorAtomTail FloorMeet GateTest
variable {x b y : ℕ}

theorem canonical (p : 0<x) : least (least x) = least x :=
  ((eq_iff p (spec p).1).mpr (spec p).2.1).symm

theorem nonempty : (∃ y, positive b y) ↔ 0<b ∧ least b=b := by
  constructor
  · rintro ⟨y,g⟩
    obtain ⟨q,rfl⟩ := criterion.mp g
    have p : 0<y := by have := q.1; omega
    exact ⟨(spec p).1,canonical p⟩
  rintro ⟨p,e⟩
  have a : FloorInvariant.invariant (fun z => least z = b) := by
    intro z d
    have m : least z = least (T z) :=
      (eq_iff d (GateTest.pos _ 1 d)).mpr ⟨1,0,rfl⟩
    exact iff_of_eq (congrArg (· = b) m)
  obtain ⟨z,o,d,v⟩ := FloorInvariant.seed a p e
  have u : 0 < z := by omega
  let i := Classical.choose (TimedMinimum.attain z)
  refine ⟨minimum z,criterion.mpr ⟨FloorAtomTail.unit (GateTest.unit _ i d),?_⟩⟩
  exact ((eq_iff (GateTest.pos z i u) u).mpr ⟨0,i,rfl⟩).trans v

theorem one (p : 0<x) : least x = 1 ↔ Converges x := by
  obtain ⟨q,m,f⟩ := spec p
  constructor
  · intro t
    rw [t] at m
    obtain ⟨i,j,g⟩ := m
    apply (WordCover.reach x i).mpr
    rw [g]
    exact (WordCover.reach 1 j).mp ⟨0,rfl⟩
  rintro ⟨i,w⟩
  exact le_antisymm (f _ (by decide : 0<1) ⟨i,0,w⟩) q

theorem shared (p : 0<x) : positive (least x) y ↔ meet x y ∧ good y := by
  rw [criterion]
  constructor
  · rintro ⟨q,e⟩
    exact ⟨(eq_iff p (by have := q.1; omega : 0<y)).mp e.symm,q⟩
  rintro ⟨m,q⟩
  exact ⟨q,((eq_iff p (by have := q.1; omega : 0<y)).mpr m).symm⟩

def unbounded (b : ℕ) : Prop := ∀ M : ℕ, ∃ y > M, positive b y
def bounded (b : ℕ) : Prop := ∃ M : ℕ, ∀ y, positive b y → y ≤ M

theorem escape (p : 0<x) :
    Function.Injective (run x) ↔ unbounded (least x) := by
  simp only [unbounded,shared p,FloorLadder.good_iff]

theorem repeats (p : 0<x) :
    ¬Function.Injective (run x) ↔ bounded (least x) := by
  rw [escape p]
  constructor
  · intro e
    unfold unbounded at e
    push Not at e
    obtain ⟨M,v⟩ := e
    exact ⟨M,fun y q => le_of_not_gt fun t => v y t q⟩
  rintro ⟨M,v⟩ e
  obtain ⟨y,t,q⟩ := e M
  exact t.not_ge (v y q)

theorem cycle (p : 0<x) : FloorRepeat.cyclic x ↔ 1 < least x ∧ bounded (least x) := by
  rw [FloorRepeat.cyclic,repeats p,←one p]
  have := (spec p).1
  rw [and_comm]
  exact and_congr (by omega) Iff.rfl

theorem escapeClass :
    (∃ x, 0<x ∧ Function.Injective (run x)) ↔ ∃ b, unbounded b := by
  constructor
  · rintro ⟨x,p,f⟩
    exact ⟨_,(escape p).mp f⟩
  rintro ⟨b,u⟩
  obtain ⟨y,_,q⟩ := u 0
  obtain ⟨p,g⟩ := nonempty.mp ⟨y,q⟩
  exact ⟨b,p,(escape p).mpr (by rwa [g])⟩

theorem cycleClass :
    (∃ x, 0<x ∧ FloorRepeat.cyclic x) ↔
    ∃ b > 1, (∃ y, positive b y) ∧ bounded b := by
  constructor
  · rintro ⟨x,p,f⟩
    obtain ⟨d,e⟩ := (cycle p).mp f
    exact ⟨_,d,nonempty.mpr ⟨(spec p).1,canonical p⟩,e⟩
  rintro ⟨b,h,n,v⟩
  obtain ⟨p,g⟩ := nonempty.mp n
  exact ⟨b,p,(cycle p).mpr (by rw [g]; exact ⟨h,v⟩)⟩

#print axioms nonempty
#print axioms one
#print axioms escape
#print axioms cycle
#print axioms escapeClass
#print axioms cycleClass
end FloorJointAtom
