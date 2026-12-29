-- Lean 4.30.0-rc2. Requires External/BranchDensity and the local BranchFrame.
import BranchDensity
import BranchFrame

namespace BranchFrameBridge
open SharedShell PrimitiveRoots BranchDensity BranchFrame StableBasin FloorRoot
open EffectiveScale FloorVisits WindowCatch WordCover OddCharge Clock24 CrossScale Classical

def plus (b M : Nat) (U : Nat → Nat) (i : Nat) := if i=M then b else U i

theorem branch {a b d B m t M x : Nat} {U : Nat → Nat}
    (p : Minimum a) (link : Hits a b) (big : a<x) (long : 3*d≤t)
    (h : Kept b d B m t (M+1) (plus b M U) x) :
    Branch a b B m d M U x ∧ ¬Seen x t M U ∧
    ∀ j, run x j=b → t<j := by
  obtain ⟨base,fall,clock,no⟩ := h
  have old : ¬Seen x t M U := by
    rintro ⟨s,l,r,v,q,e⟩
    exact no ⟨s,l,r,by omega,q,by simpa [plus,show r≠M by omega] using e⟩
  have avoid : ¬Seen x t 1 (fun _ => b) := by
    rintro ⟨s,l,_,_,q,e⟩
    exact no ⟨s,l,M,by omega,q,by simpa [plus] using e⟩
  have c : LongClear d x M U :=
    ⟨fun s l w => old ⟨s,by omega,w⟩,3*d,by omega,clock⟩
  have e : LongClear d x 1 (fun _ => b) :=
    ⟨fun s l w => avoid ⟨s,by omega,w⟩,3*d,by omega,clock⟩
  obtain ⟨ba,ca,late⟩ := StablePrefix.branch link base e
  obtain ⟨r,y⟩ := base.1
  refine ⟨⟨BranchDensity.source p big ba fall ca,c,r,late r y,y,
    fun off _ first => StablePort.splice off y first rfl⟩,old,?_⟩
  intro j g
  exact Nat.lt_of_not_ge fun a => avoid ⟨j,a,0,by decide,0,g.symm⟩

theorem mass {a b d B m t M C : Nat} {U : Nat → Nat}
    (p : Minimum a) (link : Hits a b) (big : a<2^d) (long : 3*d≤t)
    (fit : 378*(B+m)≤d+1) (cost : 704*C≤2^B)
    (base : 2^d≤2*C*shell (Base b) d)
    (loss : 8*C*shell (Loss d t (M+1) (plus b M U)) d≤2^d) :
    2^d≤4*C*shell (fun x => Branch a b B m d M U x ∧ ¬Seen x t M U ∧
      ∀ j, run x j=b → t<j) d := by
  apply Nat.le_trans (BranchFrame.retain b d B m t (M+1) C (plus b M U) fit cost base loss)
  apply Nat.mul_le_mul_left
  unfold shell tally
  apply HubVariance.mono
  intro i _
  by_cases q : Kept b d B m t (M+1) (plus b M U) (2^d+i)
  · have w := branch p link (show a<2^d+i by omega) long q
    simp only [bit,if_pos q,if_pos w,Nat.le_refl]
  · simp [bit,q]

#print axioms branch
#print axioms mass
end BranchFrameBridge
