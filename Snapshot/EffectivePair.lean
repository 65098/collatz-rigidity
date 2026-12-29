-- Lean 4.19.0. EffectiveScale, unified Proofs.JointPair, FastChain.
import EffectiveScale
import FastChain
namespace EffectiveScale
open EffectiveFee JointDelay TimelyJoint SharedShell TimedPair SharedTrace
open PrimitiveRoots CrossScale Clock24 FloorVisits OddCharge Classical

theorem scales {d C M : Nat} (b : 1120000≤d) (c : C≤d) (s : M≤d) :
    ∃ r, 100≤r ∧ 11200*r≤d ∧ d≤2^r ∧ (r=100 ∨ 2^(r-1)<d) ∧
    ∃ J, J=112*r ∧ Fits C d (64*J) J (6*J) M (45*J) (count d J) (stop d J)
      (wide d (64*J) (stop d J)) (wide d (45*J) (stop d J)) := by
  obtain ⟨r,g,l,h,u⟩ := scale d b
  exact ⟨r,g,l,h,u,_,rfl,fit g (Nat.le_trans c h) (Nat.le_trans s h) l h rfl⟩

theorem pair (P : Nat → Prop) (C d : Nat)
    (b : 1120000≤d) (c : C≤d) (pos : 2^d<2*C*shell P d) :
    ∃ r, 100≤r ∧ 11200*r≤d ∧ d≤2^r ∧ (r=100 ∨ 2^(r-1)<d) ∧
    ∃ J, J=112*r ∧ ∃ i<2^d, ∃ v<2^d, i≠v ∧
      Strong P d (64*J) J (6*J) 1 (bottom d J) (stop d J) (fun _ => 2^d+v) i ∧
      Strong P d (64*J) J (6*J) 1 (bottom d J) (stop d J) (fun _ => 2^d+i) v ∧
      Transfers (2^d+i) (2^d+v) (64*J) (6*J) (stop d J) := by
  obtain ⟨r,g,l,h,u,J,e,f⟩ := scales b c (by omega : 1≤d)
  exact ⟨r,g,l,h,u,J,e,JointPair.retain P C d _ _ _ _ _ _ _ _ pos
    f.large f.margin f.gap f.g f.start f.cut f.depth f.time f.cap f.size f.size2 f.small⟩

theorem many (P : Nat → Prop) (C d M : Nat) (U : Nat → Nat)
    (b : 1120000≤d) (c : C≤d) (s : M≤d) (pos : 2^d<2*C*shell P d) :
    ∃ J, 11200≤J ∧ 100*J≤d ∧ (J=11200 ∨ 2^(J/112-1)<d) ∧
      2^d<4*C*tally (Strong P d (64*J) J (6*J) M (bottom d J) (stop d J) U) (2^d) := by
  obtain ⟨r,g,l,h,u,J,e,f⟩ := scales b c s
  have q : J/112=r := by omega
  exact ⟨J,by omega,by omega,by rw [q];omega,TimelyJoint.retain P C d _ _ _ _ _ _ _ _ _ U pos
    f.large f.margin f.gap f.g f.start f.cut f.depth f.time f.cap f.size f.size2 f.small⟩

theorem roomy {r d J : Nat} (b : 11200000≤d) (g : 100≤r)
    (u : r=100 ∨ 2^(r-1)<d) (e : J=112*r) : 1000*J≤d := by
  have a (v : Nat) (h : 100≤v) : 112000*(v+1)≤2^v := by
    induction v with
    | zero => omega
    | succ v ih =>
      by_cases w : v+1=100
      · rw [w];decide
      have := ih (by omega)
      rw [Nat.pow_succ];omega
  rcases u with w|w
  · omega
  by_cases z : r=100
  · omega
  have := a (r-1) (by omega)
  omega

def LongClear (d x M : Nat) (U : Nat → Nat) :=
  (∀ s≤3*d, ¬Trace M U (run x s)) ∧ ∃ t≤20*d, 5*d≤4*odds x t

theorem clear {P : Nat → Prop} {d J i h0 T M : Nat} {U : Nat → Nat}
    (l : 11200≤J) (g : 1000*J≤d) (time : T≤20*d)
    (a : Strong P d (64*J) J (6*J) M h0 T U i) : LongClear d (2^d+i) M U := by
  let m := (d-1-64*J)/(16*J+24)
  have e := Nat.mod_add_div (d-1-64*J) (16*J+24)
  rw [Nat.mul_comm (16*J+24)] at e
  have u := Nat.mod_lt (d-1-64*J) (show 0<16*J+24 by omega)
  have b : 64*J+m*(16*J+24)<d := by unfold m;omega
  have c : d≤64*J+m*(16*J+24)+(16*J+24) := by unfold m;omega
  have v := Nat.mul_le_mul_left m (show 33*(16*J+24)≤10*(27*(2*J)+1) by omega)
  have w := Nat.mul_le_mul_left m (show 14*(16*J+24)≤10*(12*(2*J)+1) by omega)
  rw [Nat.mul_left_comm m 33,Nat.mul_left_comm m 10] at v
  rw [Nat.mul_left_comm m 14,Nat.mul_left_comm m 10] at w
  obtain ⟨y,r,z,t,_,_,f,_,o,q⟩ := FastChain.avoid a (by omega : 9*J≤8*(2*J)) (by omega)
    m (by unfold FastChain.height;rw [show 8*(2*J)+24=16*J+24 by omega];exact b)
  exact ⟨fun s p => q s (by omega),t,by omega,by omega⟩
#print axioms pair
#print axioms many
#print axioms clear
end EffectiveScale
