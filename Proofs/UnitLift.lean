import PrimitiveRoots
import FloorRoot

namespace UnitLift
open Clock24 CrossScale FloorRoot

private theorem choose (b : Nat) (u : b%3≠0) :
    ∃ i≤3, (2*(2^i*b))%9=4 ∨ (2*(2^i*b))%9=7 := by
  by_cases h : b%9=2 ∨ b%9=8
  · exact ⟨0,by decide,by simp only [Nat.pow_zero,Nat.one_mul];omega⟩
  by_cases r : b%9=1 ∨ b%9=4
  · exact ⟨1,by decide,by simp only [Nat.pow_one];omega⟩
  by_cases q : b%9=5
  · exact ⟨2,by decide,by rw [show (2:Nat)^2=4 by decide];omega⟩
  have rem : b%9≠6 := by
    intro e
    apply u
    rw [← Nat.mod_mod_of_dvd b (by decide : 3 ∣ 9),e]
  exact ⟨3,by decide,by rw [show (2:Nat)^3=8 by decide];omega⟩

theorem bounded (b : Nat) (u : b%3≠0) :
    ∃ c, c%2=1 ∧ c%3≠0 ∧ c≤6*b ∧ ∃ t≤4, run c t=b := by
  obtain ⟨i,h,r⟩ := choose b u
  let c := (2*(2^i*b)-1)/3
  have size : 2^i*b≤8*b := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) h)
  have odd : c%2=1 := by unfold c; omega
  have step : T c=2^i*b := by
    rw [T,if_neg (by omega : ¬ c%2=0)]
    unfold c
    omega
  refine ⟨c,odd,by unfold c;omega,by unfold c;omega,1+i,by omega,?_⟩
  rw [shifted,show run c 1=2^i*b from step,PrimitiveRoots.halve]

theorem lift (b : Nat) (u : b%3≠0) :
    ∃ c, c%2=1 ∧ c%3≠0 ∧ Hits b c := by
  obtain ⟨c,o,p,_,t,_,e⟩ := bounded b u
  exact ⟨c,o,p,t,e⟩

end UnitLift
