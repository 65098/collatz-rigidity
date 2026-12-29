-- Lean 4.19 / 4.30.0-rc2. Extends the 2330 modulo 4096 case.
import RiseGain
namespace Rise265
open Clock24 CrossScale GuardSwitch RiseReturn RiseGain

theorem family {v n j z : Nat} (e : v=265+512*n)
    (l : 15+27*n=2^j*z) (s : 3^j*z%4=3) :
    At v (9+(j+2)) := by
  have r : Flip 265 9 15 3 := rows.2.2.2.2.1
  have p : 0<z := by by_cases b : z=0; · simp [b] at l
                     omega
  rw [e,show 512=2^9 by decide]
  apply flip r
  rw [show (3:Nat)^3=27 by decide,l]
  exact evens p (start s)

theorem twelve {v : Nat} (h : v%4096=777) : At v 12 := by
  let m := v/4096
  have g : v=777+4096*m := by unfold m;have := Nat.mod_add_div v 4096;omega
  exact family (n:=1+8*m) (j:=1) (z:=21+108*m) (by omega) (by omega) (by omega)

theorem smaller {b k q : Nat} (e : b+1=2^(k+3)*q) (h : run b (k+3)%4096=2330) :
    ∃ y, 8*(y+1)=3*(b+1) ∧ y<b ∧ y%3≠0 ∧ run y (k+12)=run b (k+3+12) := by
  have u := RiseClock.climb e
  rw [show (3:Nat)^(k+3)=3*3^(k+2) by rw [Nat.pow_succ'],Nat.mul_assoc] at u
  have v : 3^(k+2)*q%4096=777 := by omega
  exact gain (r:=1) e (twelve v).1 (by omega) (by decide)

theorem twice {v : Nat} (h : v%16384=3129) : At v 14 := by
  let m := v/16384
  have g : v=3129+16384*m := by unfold m;have := Nat.mod_add_div v 16384;omega
  have y : At (9+3^2*(48+256*m)) 8 := by
    rw [show 9+3^2*(48+256*m)=57+2^6*(6+36*m) by omega]
    exact flip (t:=2) rows.1 (start (by omega))
  rw [show v=57+2^6*(48+256*m) by omega]
  exact flip (t:=8) rows.1 y
#print axioms family
#print axioms twelve
#print axioms smaller
#print axioms twice
end Rise265
