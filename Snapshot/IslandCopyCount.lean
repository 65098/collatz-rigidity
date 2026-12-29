-- Lean 4.19 / 4.30-rc2. The centre clock is unbounded.
import IslandCopyBarrier
import PrimitiveRoots
namespace IslandCopyCount
open IslandCopyBarrier CrossScale Clock24 FloorUnion PrimitiveRoots Classical

theorem clocksAt {y z i j H : Nat} (p : y<z) (r : y%2^H=z%2^H)
    (a : i≤H) (b : j≤H)
    (h : run z i + run (y+1) j = run (z+1) j + run y i) : i=j := by
  have l : 2^H∣z-y := by
    have u := Nat.mod_add_div y (2^H)
    have v := Nat.mod_add_div z (2^H)
    exact ⟨z/2^H-y/2^H,by rw [Nat.mul_sub];omega⟩
  obtain ⟨d,e⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 a) l
  obtain ⟨f,g⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 b) l
  have u := (DeepFork.shadow y d i).2
  have v := (DeepFork.shadow (y+1) f j).2
  rw [← e,show y+(z-y)=z by omega] at u
  rw [← g,show y+1+(z-y)=z+1 by omega] at v
  have q : 3^odds y i*d=3^odds (y+1) j*f := by omega
  have w : 3^odds y i*2^j=3^odds (y+1) j*2^i := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<z-y by omega)
    calc
      _ = 3^odds y i*2^j*(2^i*d) := by rw [← e]
      _ = 3^odds y i*d*(2^i*2^j) := by ac_rfl
      _ = 3^odds (y+1) j*f*(2^i*2^j) := by rw [q]
      _ = 3^odds (y+1) j*2^i*(2^j*f) := by ac_rfl
      _ = _ := by rw [← g]
  exact Nat.le_antisymm (IslandCopyBarrier.compare w.symm) (IslandCopyBarrier.compare w)

def Copy (H y : Nat) := ∃ x i j t, 0<x ∧ y≠x ∧ i≤H ∧ j≤H ∧
  Arms x y i j ∧ run (2*y+1) t=2*x+1

def Tag (H n y : Nat) := ∃ i j s, i≤H ∧ j≤H ∧ s<2 ∧
  run y i+s+ s=run (y+1) j+1 ∧ i≠j ∧
  n=((i*(H+1)+j)*2+s)*2^H+y%2^H

theorem pack {a b c d m : Nat} (u : b<m) (v : d<m) (e : a*m+b=c*m+d) :
    a=c ∧ b=d := by
  rcases Nat.lt_trichotomy a c with h|h|h
  · have z := Nat.mul_le_mul_right m h; rw [Nat.succ_mul] at z;omega
  · subst a;omega
  have z := Nat.mul_le_mul_right m h; rw [Nat.succ_mul] at z;omega

theorem inject {H n y z : Nat} (p : Tag H n y) (q : Tag H n z) : y=z := by
  obtain ⟨i,j,s,a,b,c,h,w,u⟩ := p
  obtain ⟨k,l,t,d,e,f,g,_,v⟩ := q
  obtain ⟨m,r⟩ := pack (Nat.mod_lt y (Nat.two_pow_pos H))
    (Nat.mod_lt z (Nat.two_pow_pos H)) (u.symm.trans v)
  obtain ⟨m2,rfl⟩ := pack c f m
  obtain ⟨rfl,rfl⟩ := pack (Nat.lt_succ_of_le b) (Nat.lt_succ_of_le e) m2
  rcases Nat.lt_trichotomy y z with t|t|t
  · exact False.elim (w (clocksAt t r a b (by omega)))
  · exact t
  exact False.elim (w (clocksAt t r.symm a b (by omega)))

theorem count (H N : Nat) : tally (Copy H) N ≤ ((H+1)*(H+1)*2)*2^H := by
  apply cover _ (Tag H)
  · rintro y _ ⟨x,i,j,t,l,n,a,b,h,c⟩
    have w : i≠j := by intro e;subst j;exact n (single l h c)
    obtain ⟨s,u,v⟩ : ∃ s<2, run y i+s+s=run (y+1) j+1 := by
      rcases h with h|h
      · exact ⟨1,by decide,by omega⟩
      exact ⟨0,by decide,by omega⟩
    have m := Nat.mul_le_mul_right (H+1) (Nat.lt_succ_of_le a)
    rw [Nat.succ_mul i] at m
    change i*(H+1)+(H+1)≤(H+1)*(H+1) at m
    have d := Nat.mul_le_mul_right (2^H)
      (show (i*(H+1)+j)*2+s< (H+1)*(H+1)*2 by omega)
    rw [Nat.succ_mul] at d
    have := Nat.mod_lt y (Nat.two_pow_pos H)
    exact ⟨_,by show ((i*(H+1)+j)*2+s)*2^H+y%2^H<_;omega,i,j,s,a,b,u,v,w,rfl⟩
  exact fun _ _ _ _ _ _ p q => inject p q
#print axioms count
end IslandCopyCount
