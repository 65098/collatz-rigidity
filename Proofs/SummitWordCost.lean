import SummitSharedWord
import GuardSwitch

namespace SummitWordCost
open SummitSharedWord CrossScale GuardSwitch

/-- A certified inverse word at any checked orbit point bounds the root. -/
theorem cost {C d p y z a L t N : Nat} (w : Word C d p y z)
    (g : z≤run a t)
    (h : ∃ m, 2^d*(run a t+1)=C+3^(p+(L+1))*m)
    (q : Check a N) (r : t≤N) (v : L+d≤N) :
    3^(p+L)*(a+1)+2^L*C≤2^(d+L)*(run a t+1) := by
  obtain ⟨u,b,e,f⟩ := source w g h
  have le : a≤u := Nat.le_of_not_gt fun l => q u l b (L+d) v t r e
  rw [← f]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)) _

/-- When the inverse word ends at the root, a positive constant makes
the slope test strict, including the equality case. -/
theorem reject {C d p y z a L : Nat} (w : Word C d p y z)
    (g : z≤a) (h : ∃ m, 2^d*(a+1)=C+3^(p+(L+1))*m)
    (pos : 0<C) (slope : 2^(d+L)≤3^(p+L)) : ¬Check a (L+d) := by
  intro q
  have b := cost (t:=0) w g h q (Nat.zero_le _) (Nat.le_refl _)
  rw [run] at b
  have := Nat.mul_le_mul_right (a+1) slope
  have := Nat.mul_pos (Nat.two_pow_pos L) pos
  omega

theorem uniform {C d p y z a L N R : Nat} (w : Word C d p y z) (g : z≤a)
    (h : ∃ m, 2^d*(a+1)=C+3^R*m) (pos : 0<C)
    (hp : p+(L+1)≤R) (hd : d+L≤N) (slope : 2^N≤3^L) : ¬Check a N := by
  obtain ⟨m,e⟩ := h
  obtain ⟨k,u⟩ := Nat.pow_dvd_pow 3 hp
  have c : ∃ j, 2^d*(a+1)=C+3^(p+(L+1))*j := ⟨k*m, by rw [e,u,Nat.mul_assoc]⟩
  have s := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) hd)
    (Nat.le_trans slope (Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_add_left L p)))
  intro q
  apply reject (L:=L) w g c pos s
  rw [Nat.add_comm] at hd
  exact fun u l v i b t r => q u l v i (Nat.le_trans b hd) t (Nat.le_trans r hd)

/-- One common depth suffices for all three certified word lengths. -/
theorem common {a d : Nat} (w : Common d) (large : 2^23≤a)
    (h : ∃ m, 2^d*(a+1)=120455405+3^67*m) : ¬Check a 76 := by
  obtain ⟨p,y,z,hd,hp,hz,g⟩ := w
  exact uniform (L:=50) (N:=76) (R:=67) g (Nat.le_trans (Nat.le_of_lt hz) large)
    h (by decide) (Nat.add_le_add_right hp 51) (Nat.add_le_add_right hd 50) (by decide)

end SummitWordCost
