-- Lean 4.19 / 4.30.0-rc2. Merged outer arms of a possible island.
import AdjacentSmall
namespace AdjacentIsland
open CrossScale Clock24 GateTest WordCover ChargeLanding AdjacentSmall

def Ends (x y d : Nat) := run x d=run y d ∧ odds x d=odds y d
theorem arms (k : Nat) :
    (run (16*k+8) 4=3*k+2 ∧ odds (16*k+8) 4=1) ∧
    (run (16*k+9) 4=27*k+17 ∧ odds (16*k+9) 4=3) ∧
    (run (16*k+10) 4=3*k+2 ∧ odds (16*k+10) 4=1) := by
  have a := DeepFork.shadow 8 k 4
  have b := DeepFork.shadow 9 k 4
  have c := DeepFork.shadow 10 k 4
  rw [show 2^4=16 by decide,Nat.add_comm 8,show odds 8 4=1 by decide,show run 8 4=2 by decide] at a
  rw [show 2^4=16 by decide,Nat.add_comm 9,show odds 9 4=3 by decide,show run 9 4=17 by decide] at b
  rw [show 2^4=16 by decide,Nat.add_comm 10,show odds 10 4=1 by decide,show run 10 4=2 by decide] at c
  omega

theorem one (k : Nat) :
    island (8*k+4) ↔ ¬(Converges (3*k+2) ↔ Converges (27*k+17)) := by
  obtain ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩⟩ := arms k
  have u : Converges (8*k+4) ↔ Converges (3*k+2) := by
    have f : run (16*k+8) 1=8*k+4 := by simp only [run];unfold T;split <;> omega
    rw [← f];unfold Converges;rw [← reach _ 1,reach _ 4,a]
  have v : Converges (8*k+4+1) ↔ Converges (3*k+2) := by
    have f : run (16*k+10) 1=8*k+4+1 := by simp only [run];unfold T;split <;> omega
    rw [← f];unfold Converges;rw [← reach _ 1,reach _ 4,c]
  have w : Converges (2*(8*k+4)+1) ↔ Converges (27*k+17) := by
    unfold Converges;rw [show 2*(8*k+4)+1=16*k+9 by omega,reach _ 4,b]
  unfold island;rw [u,v,w];simp

theorem duplicate (k j : Nat) :
    Ends (16*k+8) (16*k+10) (4+j) ∧
    gap (16*k+8) (4+j)=gap (16*k+9) (4+j) := by
  obtain ⟨⟨a,r⟩,_,⟨c,t⟩⟩ := arms k
  have v : odds (16*k+8) (4+j)=odds (16*k+10) (4+j) := by
    rw [splitOdds,splitOdds (16*k+10),a,c,r,t]
  refine ⟨⟨by rw [shifted,shifted (16*k+10),a,c],v⟩,?_⟩
  unfold gap
  rw [v,show 16*k+8+1=16*k+9 by omega,show 16*k+9+1=16*k+10 by omega,Nat.add_comm]

#print axioms arms
#print axioms one
#print axioms duplicate
end AdjacentIsland
