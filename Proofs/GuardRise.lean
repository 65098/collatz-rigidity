import RiseExact
import Proofs.GuardSparse

namespace GuardRise
open GuardSparse GuardSwitch RiseClock

theorem positive {a : Nat} (p : Candidates a) : 1<a := by
  have u := p.1
  unfold GuardTwo.Four at u
  omega

theorem depth {a n : Nat} (p : Candidates a) (g : 3^n ∣ a-1) : n≤a.log2 := by
  have l := positive p
  apply (Nat.le_log2 (by omega : a≠0)).mpr
  exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) n)
    (Nat.le_trans (Nat.le_of_dvd (by omega) g) (Nat.sub_le _ _))

theorem residue {a h q : Nat} (p : Candidates a) (e : a+1=2^(h+2)*q)
    (o : q%2=1) (g : 3^(h+4) ∣ a-1) : (3^(h+1)*q)%4=1 :=
  (RiseExact.sharp (positive p) e o g).2.mp (restrict p.2 (depth p g))

theorem exclude {a h r d q v : Nat} (p : Candidates a) (o : 0<r)
    (e : a+1=2^(h+(r+1))*q) (c : Row r d v) (l : h+(r+1)+d≤a.log2) :
    (3^(h+1)*q)%2^d≠v :=
  fun m => (reject (h:=h) o e c m).2 (restrict p.2 l)

theorem sufficient {a h s d b : Nat} (p : Candidates a) (g : 3^(h+s+2) ∣ a-1)
    (l : b≤h) (base : 2^(b+s+d)≤3^(b+s+2)) : h+s+d≤a.log2 := by
  have w := positive p
  apply (Nat.le_log2 (by omega : a≠0)).mpr
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_of_dvd (by omega) g) (Nat.sub_le _ _))
  have v := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (h-b)) base
  rwa [← Nat.pow_add,← Nat.pow_add,show h-b+(b+s+d)=h+s+d by omega,
    show h-b+(b+s+2)=h+s+2 by omega] at v

theorem more {a h q : Nat} (p : Candidates a) (e : a+1=2^(h+2)*q)
    (g : 3^(h+4) ∣ a-1) :
    (7≤h → (3^(h+1)*q)%256≠185) ∧
    (8≤h → (3^(h+1)*q)%512≠121 ∧ (3^(h+1)*q)%512≠237) ∧
    (10≤h → (3^(h+1)*q)%1024≠473 ∧ (3^(h+1)*q)%1024≠761 ∧ (3^(h+1)*q)%1024≠877) := by
  obtain ⟨x,y,z,u,v,w⟩ := RiseClock.more
  refine ⟨fun l => exclude (h:=h) p (by decide : 0<1) e x
    (sufficient (s:=2) (d:=8) p g l (by decide)), ?_, ?_⟩
  · intro l
    have t := sufficient (s:=2) (d:=9) p g l (by decide)
    exact ⟨exclude (h:=h) p (by decide : 0<1) e y t, exclude (h:=h) p (by decide : 0<1) e z t⟩
  · intro l
    have t := sufficient (s:=2) (d:=10) p g l (by decide)
    exact ⟨exclude (h:=h) p (by decide : 0<1) e u t, exclude (h:=h) p (by decide : 0<1) e v t,
      exclude (h:=h) p (by decide : 0<1) e w t⟩

theorem far {a h q : Nat} (p : Candidates a) (e : a+1=2^(h+4)*q)
    (g : 3^(h+6) ∣ a-1) (l : 15≤h) :
    (3^(h+1)*q)%16384≠7293 ∧ (3^(h+1)*q)%16384≠10417 := by
  have t := sufficient (s:=4) (d:=14) p g l (by decide)
  exact ⟨exclude (h:=h) p (by decide : 0<3) e RiseClock.far.1 t,
    exclude (h:=h) p (by decide : 0<3) e RiseClock.far.2 t⟩

/-- Below the deadline, q is the least residue of the inverse image.
10923 inverts 3 modulo every power of two up to 16384. -/
private def test (r d v h : Nat) : Bool :=
  let inv := 10923^(h+1)
  decide ((inv * 3^(h+1)) % 2^d = 1 ∧
    (2^(h+(r+1)) * (inv*v % 2^d) - 2) % 3^(h+(r+1)+2) ≠ 0)

private theorem full {a h q r d v b : Nat} (p : Candidates a)
    (e : a+1=2^(h+(r+1))*q) (g : 3^(h+(r+1)+2) ∣ a-1)
    (pos : 0<r) (c : Row r d v)
    (base : 2^(b+(r+1)+d)≤3^(b+(r+1)+2))
    (cert : (List.range b).all (test r d v) = true) :
    (3^(h+1)*q)%2^d≠v := by
  by_cases l : h+(r+1)+d≤a.log2
  · exact exclude p pos e c l
  have small : h<b := Nat.lt_of_not_ge fun u => l (sufficient p g u base)
  have t := List.all_eq_true.mp cert h (List.mem_range.mpr small)
  simp only [test,decide_eq_true_eq] at t
  intro y
  have m : q < 2^d := by
    have a1 := positive p
    have z : a < 2^(h+(r+1)+d) := Nat.lt_of_not_ge (fun w => l ((Nat.le_log2 (by omega : a≠0)).mpr w))
    rw [Nat.pow_add _ (h+(r+1)) d] at z
    have m1 : q≤2^d := Nat.le_of_mul_le_mul_left (by rw [← e];omega) (Nat.pow_pos (by decide : 0<2) : 0<2^(h+(r+1)))
    apply Nat.lt_of_le_of_ne m1
    intro eq
    rw [eq,Nat.mul_comm,Nat.mul_mod_right] at y
    exact Nat.ne_of_gt c.1 y.symm
  have eq : 10923^(h+1)*v%2^d=q := by
    rw [← y, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, t.1,
      Nat.one_mul, Nat.mod_eq_of_lt m]
  apply t.2
  rw [eq,← e,show a+1-2=a-1 by omega]
  exact Nat.mod_eq_zero_of_dvd g

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem allMore {a h q : Nat} (p : Candidates a) (e : a+1=2^(h+2)*q)
    (g : 3^(h+4) ∣ a-1) :
    (3^(h+1)*q)%256≠185 ∧ (3^(h+1)*q)%512≠121 ∧ (3^(h+1)*q)%512≠237 ∧
    (3^(h+1)*q)%1024≠473 ∧ (3^(h+1)*q)%1024≠761 ∧ (3^(h+1)*q)%1024≠877 := by
  obtain ⟨x,y,z,u,v,w⟩ := RiseClock.more
  exact ⟨full (h:=h) (b:=7) p e g (by decide : 0<1) x (by decide) (by decide),
    full (h:=h) (b:=8) p e g (by decide : 0<1) y (by decide) (by decide),
    full (h:=h) (b:=8) p e g (by decide : 0<1) z (by decide) (by decide),
    full (h:=h) (b:=10) p e g (by decide : 0<1) u (by decide) (by decide),
    full (h:=h) (b:=10) p e g (by decide : 0<1) v (by decide) (by decide),
    full (h:=h) (b:=10) p e g (by decide : 0<1) w (by decide) (by decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem allFar {a h q : Nat} (p : Candidates a) (e : a+1=2^(h+4)*q)
    (g : 3^(h+6) ∣ a-1) :
    (3^(h+1)*q)%16384≠7293 ∧ (3^(h+1)*q)%16384≠10417 := by
  exact ⟨full (h:=h) (b:=15) p e g (by decide : 0<3) RiseClock.far.1 (by decide) (by decide),
    full (h:=h) (b:=15) p e g (by decide : 0<3) RiseClock.far.2 (by decide) (by decide)⟩

end GuardRise
