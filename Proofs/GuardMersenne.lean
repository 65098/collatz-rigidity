import RiseClock

namespace GuardMersenne
open Clock24 CrossScale GuardSwitch

theorem row : RiseClock.Row 2 8 (3^29%256) := by decide +kernel

theorem residue (m : Nat) : 3^(29+64*m)%256 = 3^29%256 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,Nat.mul_mod,ih,
      show 3^64%256=1 by decide +kernel,Nat.mul_one,Nat.mod_mod]

/-- The two ascents leave a factor of nine between their shifted heights.
The last eight steps erase that difference. -/
theorem witness {k : Nat} (lo : 5≤k) (r : 3^(k-2)%256=3^29%256) :
    let a := 2^k-1
    let y := 27*2^(k-5)-1
    y<a ∧ y%3≠0 ∧ run y (k-5+8)=run a (k+8) := by
  let a := 2^k-1
  let y := 27*2^(k-5)-1
  have p := Nat.two_pow_pos (k-5)
  have z : 2^k=32*2^(k-5) := by
    rw [show 32=(2:Nat)^5 by decide,← Nat.pow_add,Nat.add_sub_of_le lo]
  have v : a+1=2^k*1 := by unfold a;omega
  have w : y+1=2^(k-5)*27 := by unfold y;omega
  have b := RiseClock.climb v
  rw [Nat.mul_one,show 3^k=3^2*3^(k-2) by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]] at b
  have c := RiseClock.climb w
  rw [show 27=(3:Nat)^3 by decide,← Nat.pow_add,show k-5+3=k-2 by omega] at c
  refine ⟨by omega,by omega,?_⟩
  change run y (k-5+8)=run a (k+8)
  rw [shifted,shifted a,show run y (k-5)=3^(k-2)-1 by omega,
      show run a k=3^2*3^(k-2)-1 by omega]
  exact (RiseClock.extend (V:=3^(k-2)) row r).symm

theorem reject (m : Nat) :
    let k := 31+64*m
    ¬Check (2^k-1) (k+8) := by
  let k := 31+64*m
  have h : k-2=29+64*m := by unfold k;omega
  obtain ⟨l,u,e⟩ := witness (k:=k) (by unfold k;omega) (by rw [h];exact residue m)
  exact fun g => g _ l u _ (by omega) _ (Nat.le_refl _) e

end GuardMersenne
