import PrimitiveRoots
import SummitLift

namespace OrbitAnchor
open GateTest CrossScale Clock24

def factor (D p : Nat) := 3^(D-p)*2^((3^p).log2)

theorem shift (x n : Nat) : Converges (2^n*x) ↔ Converges x := by
  unfold Converges
  rw [WordCover.reach (2^n*x) n, PrimitiveRoots.halve]

theorem choose (x : Nat) (u : x%3≠0) :
    ∃ e, 2≤e ∧ e≤7 ∧ (2^e*x)%9=4 := by
  have alt : x%9=1 ∨ x%9=2 ∨ x%9=4 ∨ x%9=5 ∨ x%9=7 ∨ x%9=8 := by omega
  rcases alt with h|h|h|h|h|h
  · exact ⟨2,by decide,by decide,by rw [Nat.mul_mod,h]⟩
  · exact ⟨7,by decide,by decide,by rw [Nat.mul_mod,h]⟩
  · exact ⟨6,by decide,by decide,by rw [Nat.mul_mod,h]⟩
  · exact ⟨3,by decide,by decide,by rw [Nat.mul_mod,h]⟩
  · exact ⟨4,by decide,by decide,by rw [Nat.mul_mod,h]⟩
  · exact ⟨5,by decide,by decide,by rw [Nat.mul_mod,h]⟩

theorem step (x : Nat) (u : x%3≠0) :
    ∃ y, y%3≠0 ∧ (Converges y ↔ Converges x) ∧ 3*y≤256*x ∧ 256*x≤3*y+64 := by
  obtain ⟨e,l,h,m⟩ := choose x u
  let z := (2^e*x-1)/3
  have eq : 3*z+1=2^e*x := by unfold z;omega
  have unit : z%3≠0 := by omega
  have even : 2^e*x=2*(2^(e-1)*x) := by
    rw [← Nat.mul_assoc,← Nat.pow_succ',show (e-1).succ=e by omega]
  have go : run z e=x := by
    have a : run z 1=2^(e-1)*x := by
      change T z=_
      unfold T
      split <;> omega
    rw [show e=1+(e-1) by omega,shifted,a,PrimitiveRoots.halve]
  have conv : Converges z ↔ Converges x := by
    unfold Converges
    rw [WordCover.reach z e,go]
  have w : 2^(8-e)≤64 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8-e≤6)
  have b := congrArg (fun n => 2^(8-e)*n) eq
  change 2^(8-e)*(3*z+1)=2^(8-e)*(2^e*x) at b
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^(8-e)) 3,← Nat.mul_assoc (2^(8-e)),
    ← Nat.pow_add,Nat.sub_add_cancel (by omega)] at b
  change 3*(2^(8-e)*z)+2^(8-e)=256*x at b
  exact ⟨2^(8-e)*z,SummitLift.mulUnit (SummitLift.powUnit _) unit,
    (shift _ _).trans conv,by rw [← b];exact Nat.le_add_right _ _,by rw [← b];exact Nat.add_le_add (Nat.le_refl _) w⟩

theorem anchor (x p : Nat) (u : x%3≠0) :
    ∃ y, y%3≠0 ∧ (Converges y ↔ Converges x) ∧
      3^p*y≤2^(8*p)*x ∧ 2^(8*p)*x≤3^p*y+2^(8*p) := by
  induction p generalizing x with
  | zero => exact ⟨x,u,Iff.rfl,by simp,by simp⟩
  | succ p ih =>
    obtain ⟨z,v,c,a,b⟩ := step x u
    obtain ⟨y,w,g,h,l⟩ := ih z v
    refine ⟨y,w,g.trans c,?_⟩
    rw [Nat.mul_succ,Nat.pow_add 2 (8*p) 8,Nat.pow_succ',show 2^8=256 by decide,
      Nat.mul_assoc 3,Nat.mul_assoc (2^(8*p))]
    have r := Nat.mul_le_mul_left (2^(8*p)) a
    have s := Nat.mul_le_mul_left (2^(8*p)) b
    rw [Nat.mul_left_comm] at r
    rw [Nat.mul_add,Nat.mul_left_comm (2^(8*p)) 3,Nat.mul_comm _ 64] at s
    rw [Nat.mul_comm _ 256]
    omega

theorem normalized (x D p : Nat) (u : x%3≠0) (l : p≤D) :
    ∃ y, (Converges y ↔ Converges x) ∧
      3^D*y ≤ factor D p*2^(8*D)*x ∧
      factor D p*2^(8*D)*x ≤ 3^D*y+factor D p*2^(8*D) := by
  obtain ⟨z,_,c,a,b⟩ := anchor x p u
  let r := (3^p).log2+8*(D-p)
  let M := 3^(D-p)*2^r
  have e : M*3^p=3^D*2^r := by
    unfold M
    rw [Nat.mul_right_comm,← Nat.pow_add,Nat.sub_add_cancel l]
  have f : M*2^(8*p)=factor D p*2^(8*D) := by
    unfold M factor r
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel l,
      Nat.pow_add,Nat.mul_assoc]
  have h := Nat.mul_le_mul_left M a
  have g := Nat.mul_le_mul_left M b
  rw [← Nat.mul_assoc,e,Nat.mul_assoc,← Nat.mul_assoc M,f] at h
  rw [Nat.mul_add,← Nat.mul_assoc,f,← Nat.mul_assoc M,e,Nat.mul_assoc (3^D)] at g
  exact ⟨2^r*z,(shift _ _).trans c,h,g⟩

end OrbitAnchor
