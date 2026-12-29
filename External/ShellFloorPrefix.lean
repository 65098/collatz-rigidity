import ShellFloor
import IslandPortRatioFutureDrop

/-! The parity restriction holds simultaneously at all prefix clocks. -/
namespace ShellFloor
open Finset CrossScale Clock24
open ShellSlope (width)
open ShellTarget (candidate)
open Q3ShellCount (box)
variable {y z L h i W : ℕ}

theorem upper (b : 2^i ≤ z) : 2^i*run z i < 2*3^odds z i*z := by
  have u := IslandPortRatioFutureDrop.affine z i
  have p : 0<3^odds z i := by positivity
  have v := Nat.mul_le_mul_left (3^odds z i) (show z+2^i ≤ 2*z by omega)
  rw [←mul_assoc,mul_comm _ 2] at v
  omega

theorem restriction (b : 2^i ≤ z) (s : z ≤ W*run z i) :
    2^i < 2*W*3^odds z i := by
  apply lt_of_mul_lt_mul_right _ (by omega : 0≤z)
  calc
    _ ≤ 2^i*(W*run z i) := Nat.mul_le_mul_left _ s
    _ = W*(2^i*run z i) := by ring
    _ < W*(2*3^odds z i*z) := Nat.mul_lt_mul_of_pos_left (upper b)
      (Nat.pos_of_mul_pos_right ((Nat.two_pow_pos _).trans_le (b.trans s)))
    _ = _ := by ring

theorem heavyAt (l : 0<L) (b : 2^i ≤ z) (p : ∀ j, y ≤ run y j)
    (a : candidate L y z) : 2^i ≤ 2*width L i*3^odds z i := by
  by_cases k : 2^i ≤ width L i*3^odds z i
  · rw [mul_assoc]
    omega
  obtain ⟨t,d,u,e⟩ := ShellTarget.short l a (lt_of_not_ge k)
  have m : y ≤ run z i := by
    have r := p (i-t)
    rwa [←e,←shifted,Nat.add_sub_of_le d,e] at r
  apply (restriction b _).le
  apply le_trans _ (Nat.mul_le_mul_left (width L i) m)
  apply le_of_mul_le_mul_right _ (by positivity : 0<3^odds z t)
  apply (RecordShort.tight u).1.trans
  rw [e,mul_right_comm (width L i)]
  exact Nat.mul_le_mul_right y (u t le_rfl)

theorem «prefix» (l : 0<L) (b : z ∈ box h) (p : ∀ j, y ≤ run y j)
    (a : candidate L y z) (d : i ≤ h) : 2^i ≤ 2*width L i*3^odds z i :=
  heavyAt l ((Nat.pow_le_pow_right (by decide) d).trans (mem_Ico.mp b).1) p a

theorem minimumAt (b : 2^i ≤ z) (p : z ≤ run z i) : 2^i < 2*3^odds z i := by
  simpa using restriction (W:=1) b (by simpa using p)

theorem minimum (b : z ∈ box h) (p : ∀ j, z ≤ run z j) (d : i ≤ h) :
    2^i ≤ 2*3^odds z i :=
  (minimumAt ((Nat.pow_le_pow_right (by decide) d).trans (mem_Ico.mp b).1) (p i)).le

#print axioms heavyAt
#print axioms «prefix»
#print axioms minimum
end ShellFloor
