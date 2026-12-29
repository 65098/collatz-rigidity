-- Lean 4.30.0-rc2. Shared source differences and equality on every common high lift.
import GuardLinkMergeBoth
import DeepFork
namespace GuardLinkMergeShift
open ForestGateFamily GuardDualTable GuardLinkFlowReal CrossScale Clock24 GateTest
open GuardLinkMergeArm GuardLinkMergeCode GuardLinkMergeBoth
variable {n : ℕ} {D E : Data n} {t : Times n}

def offset (D : Data n) := D.y%2^cut n
theorem split (p : Ok D) (j : Fin (n+1)) (b : Bool) :
    source D j b=offset D+2^cut n*(top D%2^(D.h j+1-cut n))+(if b then 1 else 0) := by
  have s : X D j%2^cut n=offset D :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by have := (p.2 j).1.1;unfold GuardLinkMergeArm.cut;omega))
  have m := Nat.mod_add_div (X D j) (2^cut n)
  rw [s,project p j] at m
  unfold source
  rw [m]
theorem displacement (p : Ok D) (q : Ok E) (h : Together D E t) (j : Fin (n+1)) (b : Bool) :
    source D j b+offset E=source E j b+offset D := by
  rw [split p,split q,h.2.1,(h.1 j).1];omega

theorem shadow (a : 2^128≤n) (p : Ok D) (q : Ok E) (h : Together D E t)
    (j : Fin (n+1)) (b : Bool) (u : ℕ) :
    let m := clock D j b+t j b
    run (source D j b+2^(2*M n)*u) m=run (source E j b+2^(2*M n)*u) m ∧
    odds (source D j b+2^(2*M n)*u) m=odds (source E j b+2^(2*M n)*u) m := by
  intro m
  have C : clock D j b=clock E j b ∧ odds (source D j b) (clock D j b)=odds (source E j b) (clock E j b) := by
    cases b
    · exact ⟨(h.1 j).2.1,(h.1 j).2.2.2.1⟩
    exact ⟨(h.1 j).2.2.1,(h.1 j).2.2.2.2⟩
  obtain ⟨r,s,l,o⟩ := h.2.2 j b
  have L := (join a p r).1
  have R := (join a q s).1
  rw [←C.1] at R
  have eq : run (source D j b) m=run (source E j b) m := L.trans (l.trans R.symm)
  have f : odds (source D j b) m=odds (source E j b) m := by
    unfold m
    rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds (source E j b),C.2,
      (data a p j b).2.1.1,C.1,(data a q j b).2.1.1,o]
  have v : m≤2*M n := by
    have := (data a p j b).2.2.2
    have := r.1
    have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
    unfold m M height at *
    omega
  have e : 2^(2*M n)*u=2^m*(2^(2*M n-m)*u) := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le v]
  rw [e]
  have A := DeepFork.shadow (source D j b) (2^(2*M n-m)*u) m
  have B := DeepFork.shadow (source E j b) (2^(2*M n-m)*u) m
  rw [A.1,B.1,A.2,B.2,eq,f]
  exact ⟨rfl,rfl⟩

theorem transport (a : 2^128≤n) (p : Ok D) (q : Ok E) (h : Together D E t)
    (j : Fin (n+1)) (b : Bool) (u : ℕ) :
    Converges (source D j b+2^(2*M n)*u) ↔ Converges (source E j b+2^(2*M n)*u) := by
  unfold Converges
  rw [WordCover.reach _ (clock D j b+t j b),
    WordCover.reach (source E j b+2^(2*M n)*u) (clock D j b+t j b),(shadow a p q h j b u).1]
#print axioms displacement
#print axioms transport
end GuardLinkMergeShift
