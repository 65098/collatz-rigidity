-- 4.19 / 4.30.0-rc2. ReturnRise and Proofs.GuardRepeat.
import ReturnRise
import Proofs.GuardRepeat
namespace BasinRise
open GuardRepeat CrossScale Clock24 StableEntry FloorRoot GateTest ReverseSieve

-- c is any cycle point as in cycleMinimum, z may be a different point.
theorem floor {c b t : Nat} (p : 0<t) (r : run c t=c) (m : BasinMin c b) :
    Guard b b := GuardSwitch.pass.mpr (basinChecks p r m)

theorem start {c b t z k q : Nat} (p : 0<t) (r : run c t=c) (m : BasinMin c b)
    (s : Hits z c) (e : z+1=2^(k+2)*q) (d : run z (k+2)%4=0) :
    4*(b+1)≤3*(z+1) :=
  ReturnRise.toll (floor p r m) (CycleArms.trans m.2.1 s) e d

theorem ratio {c b t z w k h q : Nat} (p : 0<t) (r : run c t=c) (m : BasinMin c b)
    (s : Hits w c) (e : w+1=2^(k+2)*q) (d : run w (k+2)=2^(h+2)*z) :
    4*3^(k+2)*(b+1) ≤ 3*2^(k+2)*(2^(h+2)*z+1) := by
  have v : run w (k+2)%4=0 := by
    rw [d,Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_comm _ 4,Nat.mul_assoc];omega
  have y := Nat.mul_le_mul_left (3^(k+2)) (start p r m s e v)
  have g := RiseClock.climb e
  rw [d] at g
  rw [e,Nat.mul_left_comm (3^(k+2)) 3,Nat.mul_left_comm (3^(k+2)) (2^(k+2)),← g,
    Nat.mul_left_comm (3^(k+2)) 4,← Nat.mul_assoc,← Nat.mul_assoc 3] at y
  exact y

theorem price {c b t z : Nat} (p : 0<t) (r : run c t=c) (m : BasinMin c b)
    (s : Hits z c) (row : Row) (v : Valid row) (e : z%modulus row=row.residue) :
    b≤row.src+stride row*(z/modulus row) := by
  obtain ⟨u,h⟩ := ReverseSieve.lift row v (z/modulus row)
  rw [← e,Nat.mod_add_div] at u
  obtain ⟨i,y⟩ := CycleArms.trans m.2.1 s
  exact floor p r m i _ _ h (u.trans y.symm)

theorem six {c b t z w k h q : Nat} (p : 0<t) (r : run c t=c) (m : BasinMin c b)
    (s : Hits z c) (e : w+1=2^(k+2)*q) (d : run w (k+2)=2^h*z)
    (bad : h%6=0 ∨ h%6=2) : 3*b+1≤2*z := by
  have a := RiseClock.climb e
  rw [d,Nat.pow_add,show (3:Nat)^2=9 by decide,Nat.mul_comm _ 9,Nat.mul_assoc] at a
  have y : (2^h*z)%9=8 := by omega
  rw [Nat.mul_mod,PortTable.residues] at y
  have g : z%9=2 ∨ z%9=8 := by rcases bad with u|u <;> rw [u] at y <;> omega
  obtain ⟨i,f⟩ := (LastOdd.valid z 0).mpr (by simpa using g)
  obtain ⟨l,j⟩ := CycleArms.trans m.2.1 s
  have u := floor p r m l i 1 f.2.1 ((LastOdd.hit f).trans j.symm)
  have w0 := f.2.2
  rw [Nat.pow_zero,Nat.one_mul] at w0
  omega

theorem eighteen {c b t z w k h q : Nat} (p : 0<t) (r : run c t=c) (m : BasinMin c b)
    (s : Hits z c) (e : w+1=2^(k+3)*q) (d : run w (k+3)=2^h*z)
    (bad : h%18=1 ∨ h%18=13) : 9*b+5≤8*z := by
  have a := RiseClock.climb e
  rw [d,Nat.pow_add,show (3:Nat)^3=27 by decide,Nat.mul_comm _ 27,Nat.mul_assoc] at a
  have y : (2^h*z)%27=26 := by omega
  rw [Nat.mul_mod,ReturnRise.mod27] at y
  rcases bad with u|u
  · rw [u] at y
    have v : b≤11+24*(z/27) := price p r m s ⟨11,3,13,2⟩ (by decide)
      (show z%27=13 by omega)
    omega
  · rw [u,show 2^13=8192 by decide] at y
    have v : b≤19+24*(z/27) := price p r m s ⟨19,3,22,2⟩ (by decide)
      (show z%27=22 by omega)
    omega
#print axioms ratio
#print axioms six
#print axioms eighteen
end BasinRise

namespace BasinRise
open GuardRepeat CrossScale Clock24 StableEntry FloorRoot GateTest

theorem fiveThree {c b t z w q : Nat} (p : 0<t) (r : run c t=c) (m : BasinMin c b)
    (s : Hits w c) (e : w+1=2^5*q) (d : run w 5=2^3*z) :
    81*b+73≤64*z := by
  have := ratio (k:=3) (h:=1) p r m s e d
  omega
#print axioms fiveThree
end BasinRise
