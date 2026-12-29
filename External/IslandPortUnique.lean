-- Lean 4.30.0-rc2. Exact phase on any admissible common band.
import IslandPortGap
import StripClock
namespace IslandPortUnique
open IslandPortReuse IslandPortGap IslandPortStamp IslandPortCycle IslandPortCharge
open StripClock StripNoise IslandLadderLog GuardClockReuse Clock24 Classical Filter

def Label (n y z : ℕ) (u v : ℤ) := ∃ h x i j r, Fits h n ∧ ¬noise h x ∧ ¬noise h (x+1) ∧
  Cell h (step h) (h-(n+step h)) r 0 y i x ∧ Cell h (step h) (h-(n+step h)) r 1 z j x ∧
  i≤6*h ∧ j≤6*h ∧ u=(i:ℤ)-j ∧ v=(odds (x+1) j:ℤ)-odds x i ∧
  2^n≤2*y ∧ 2^n≤2*z ∧ span h≤n/7

theorem info {n y z : ℕ} {u v : ℤ} (p : Label n y z u v) :
    Stamp (n/7) y z u v ∧ u.natAbs≤n/7 ∧ 3≤n/7 := by
  obtain ⟨h,x,i,j,r,a,l,q,e,f,b,c,rfl,rfl,g,t,w⟩ := p
  have s := a.2.1
  have m := a.2.2
  have o : 3≤step h := by unfold step;omega
  have l1 := Nat.pow_le_pow_right (by decide : 0<2) (show 7*(n/7)≤n by omega)
  have p1 : Slot h (h-(n+step h)+step h) i :=
    place (by omega : 0<step h) e.2.1 l (by omega) e.2.2.1
  have p2 : Slot h (h-(n+step h)+step h) j :=
    place (by omega : 0<step h) f.2.1 q (by omega) f.2.2.1
  have := StripClock.gap p1 p2
  have := StripClock.gap p2 p1
  exact ⟨common (by omega) (by omega) (l1.trans g) (l1.trans t) o a.1.2 b c e f,by omega,by omega⟩

theorem unique {n y z : ℕ} {u v U V : ℤ} (p : Label n y z u v) (q : Label n y z U V) :
    u=U ∧ v=V := by
  obtain ⟨s,l,m⟩ := info p
  obtain ⟨t,r,_⟩ := info q
  have a : IslandPortRank.Change (n/7) (U-u) (V-v) :=
    ⟨y,z,u,v,s,by simpa using t⟩
  have b : Delta (n/7) 1 (U-u) (V-v) := by simpa [Delta] using IslandPortRank.bound a
  have j := Nat.pow_le_pow_right (by decide : 0<2) m
  have := IslandPortGap.gap b (by omega) (by omega)
  omega

theorem smallLog (C : ℕ) : ∀ᶠ h : ℕ in atTop, C*(h.log2+1)^3≤h := by
  have s := (summable_pow_mul_geometric_of_norm_lt_one 3
    (by norm_num : ‖(1:ℝ)/2‖<1)).mul_left (2*(C:ℝ))
  obtain ⟨N,r⟩ := eventually_atTop.mp (s.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  filter_upwards [eventually_ge_atTop (2^N)] with h l
  have u : h≠0 := by have := Nat.two_pow_pos N;omega
  have m := (Nat.le_log2 u).mpr l
  have v := r (h.log2+1) (by omega)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← mul_div_assoc,div_lt_iff₀ (by positivity),
    one_mul,pow_succ (2:ℝ)] at v
  have z : C*(h.log2+1)^3≤2^h.log2 := by
    exact_mod_cast (by linarith : (C:ℝ)*((↑(h.log2+1):ℝ)^3)≤2^h.log2)
  exact z.trans (Nat.log2_self_le u)

theorem short (C : ℕ) : ∀ᶠ h : ℕ in atTop, C*span h≤h := by
  filter_upwards [smallLog ((1127*C)^2*2),eventually_ge_atTop 1] with h l p
  let m := h.log2+1
  let s := ((h+1)*m).sqrt
  have w : 1≤s := Nat.le_sqrt.mpr (by unfold m;nlinarith)
  have g : 1≤m := by unfold m;omega
  have z : span h≤1127*m*s := by
    change 10*(8*m*(7*(s+1)))+7≤_
    nlinarith
  have q : s^2≤2*h*m := (Nat.sqrt_le' _).trans (by gcongr;omega)
  have a : (C*(1127*m*s))^2≤h^2 := by
    calc
      _ = (1127*C)^2*m^2*s^2 := by ring
      _ ≤ (1127*C)^2*m^2*(2*h*m) := Nat.mul_le_mul_left _ q
      _ = ((1127*C)^2*2*m^3)*h := by ring
      _ ≤ h^2 := by rw [pow_two h];exact Nat.mul_le_mul_right _ l
  exact (Nat.mul_le_mul_left C z).trans (le_of_pow_le_pow_left₀ (by decide : 2≠0) (by omega) a)

theorem halfReady : ∀ᶠ h : ℕ in atTop, Fits h (h/2) ∧ span h≤(h/2)/7 := by
  filter_upwards [IslandPortTower.ready,smallLog (14*32768),short 14] with h l w s
  have q : 14*step h≤h := by
    unfold step;rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<h.log2+1)
      (by decide : 1≤3) |>.trans' (le_of_eq (pow_one _).symm))) w
  exact ⟨⟨l,by omega,by omega⟩,by omega⟩

theorem witness {h n x y z i j r : ℕ} (a : Fits h n) (b : span h≤n/7)
    (l : 2^h≤x) (p : ¬noise h x) (q : ¬noise h (x+1))
    (u : i≤6*h) (v : j≤6*h)
    (e : Cell h (step h) (h-(n+step h)) r 0 y i x)
    (f : Cell h (step h) (h-(n+step h)) r 1 z j x) :
    Label n y z ((i:ℤ)-j) ((odds (x+1) j:ℤ)-odds x i) := by
  have t := a.2.2
  have m : h-(n+step h)+step h+n=h := by omega
  have bnd {w i y : ℕ} (p : 2^h≤w)
      (r : IslandRestart.First (h-(n+step h)+step h) w i) (g : CrossScale.run w i=y) :
      2^n≤2*y := by
    have z := (Nat.mul_le_mul_left (3^odds w i) p).trans
      ((OddCharge.ordered w i).trans (Nat.mul_le_mul_right (CrossScale.run w i) (IslandLadder.before r)))
    rw [g,show 2^h=2^(h-(n+step h)+step h)*2^n by rw [← pow_add,m]] at z
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds w i*2^(h-(n+step h)+step h))
    rw [← mul_assoc] at z
    exact z.trans (le_of_eq (by ring))
  exact ⟨h,x,i,j,r,a,p,q,e,f,u,v,rfl,rfl,bnd l e.2.2.1 e.2.2.2,
    bnd (by omega : 2^h≤x+1) f.2.2.1 f.2.2.2,b⟩
#print axioms unique
#print axioms halfReady
#print axioms witness
end IslandPortUnique
