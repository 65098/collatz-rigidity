-- Lean 4.19 / 4.30-rc2. BasinDoor, RiseGain, GuardTwelve.
import BasinDoor
import RiseGain
import GuardTwelve
namespace BasinPeak
open CrossScale Clock24 GateTest FloorRoot GuardRepeat LastOdd StableEntry BasinDoor

def Start (b i : Nat) := i=0 ∨ ∃ n, i=n+1 ∧ run b n%2=0

theorem slower {b n D : Nat} (h : n≤D) :
    2^D*(run b n+1)≤3^D*(b+1) := by
  have z := Nat.mul_le_mul_left (2^(D-n)) (RiseExact.ceiling b n)
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel h] at z
  apply Nat.le_trans z
  have t := Nat.mul_le_mul_right (3^n*(b+1)) (Nat.pow_le_pow_left (by decide : 2≤3) (D-n))
  rwa [← Nat.mul_assoc (3^(D-n)),← Nat.pow_add,Nat.sub_add_cancel h] at t

theorem delays {b i : Nat} (l : 1<b) (s : Start b i) :
    (4*(b+1)≤3*(run b i+1) → 4≤i) ∧ (32*(b+1)≤3*(run b i+1) → 9≤i) := by
  rcases s with e|⟨n,e,g⟩
  · rw [e,run];omega
  rw [e,run,T,if_pos g]
  constructor
  · intro y
    apply Nat.le_of_not_gt
    intro z
    have := slower (b:=b) (n:=n) (D:=2) (by omega)
    omega
  · intro y
    apply Nat.le_of_not_gt
    intro z
    have := slower (b:=b) (n:=n) (D:=7) (by omega)
    omega

theorem atDoor {W P s k q A : Nat} (r : W%9=2 ∨ W%9=8)
    (e : A+1=2^(k+2)*q) (h : run A (k+2)=P)
    (d : P=2^s*W) (v : P%4=2) : s=0 ∧ W%9=8 := by
  have a := RiseClock.climb e
  rw [h,Nat.pow_add,show (3:Nat)^2=9 by decide,Nat.mul_comm _ 9,Nat.mul_assoc] at a
  have l : s<2 := by
    apply Nat.lt_of_not_ge
    intro g
    obtain ⟨i,f⟩ : ∃ i,s=2+i := ⟨s-2,by omega⟩
    rw [f,Nat.pow_add,Nat.mul_assoc] at d
    omega
  by_cases w : s=0
  · rw [w,Nat.pow_zero,Nat.one_mul] at d;omega
  rw [show s=1 by omega,Nat.pow_one] at d;omega

theorem twelve {b i k q s W : Nat} (l : 1<b) (g : Guard b b) (u : Start b i)
    (r : W%9=2 ∨ W%9=8) (e : run b i+1=2^(k+2)*q)
    (d : run (run b i) (k+2)=2^s*W)
    (h : run (run b i) (k+2)%4096=2330) :
    s=0 ∧ W%9=8 ∧ 4*(b+1)≤3*(run b i+1) ∧ 4≤i := by
  obtain ⟨a,c⟩ := atDoor r e rfl d (by omega)
  obtain ⟨⟨y,v,_,o,p⟩,_⟩ := GuardTwelve.reject e h
  have z := g (i+(k+14)) y (k+12) o (by rw [shifted b i];exact p)
  exact ⟨a,c,by omega,(delays l u).1 (by omega)⟩

theorem far {b i k q s W : Nat} (l : 1<b) (g : Guard b b) (u : Start b i)
    (r : W%9=2 ∨ W%9=8) (e : run b i+1=2^(k+5)*q)
    (d : run (run b i) (k+5)=2^s*W)
    (h : run (run b i) (k+5)%16384=302 ∨ run (run b i) (k+5)%16384=2730) :
    s=0 ∧ W%9=8 ∧ 32*(b+1)≤3*(run b i+1) ∧ 9≤i := by
  obtain ⟨a,c⟩ := atDoor (k:=k+3) r e rfl d (by change run (run b i) (k+5)%4=2;omega)
  have x := RiseClock.climb e
  rw [show (3:Nat)^(k+5)=27*3^(k+2) by
        rw [show k+5=3+(k+2) by omega,Nat.pow_add],Nat.mul_assoc] at x
  have rem : (3^(k+2)*q)%2^14=7293 ∨ (3^(k+2)*q)%2^14=10417 := by omega
  have z := RiseGain.far g ⟨0,i,rfl⟩ e rem
  exact ⟨a,c,z,(delays l u).2 z⟩
#print axioms twelve
#print axioms far
end BasinPeak
