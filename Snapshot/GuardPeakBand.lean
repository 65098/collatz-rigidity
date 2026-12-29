-- Lean 4.19 / 4.30-rc2. Uniform statement for three clocks, allowing nonunits.
import GuardPeakOuter
namespace GuardPeakBand
open Clock24 CrossScale StableEntry GuardPeakClock GuardPeakLag

theorem same {a b y r j : Nat} (big : 1<a) (p : 2≤r) (jp : 0<j)
    (g : Guard a b) (e : 3^r*(y+1)=2^j*b+1) (hit : run y j=b) : 2*a<r := by
  have ev : y%2=0 := by
    have w : 2∣2^j*b := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 jp) _
    by_cases h : y%2=0
    · exact h
    have t := Nat.dvd_mul_left_of_dvd (show 2∣y+1 by omega) (3^r)
    rw [e] at t;omega
  have s := deficit ev p e hit
  have c := GuardPeakOuter.cap g hit
  have w := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) s)
  rw [Nat.pow_succ',Nat.mul_assoc] at w
  have t := Nat.pow_le_pow_right (by decide : 0<3) p
  rw [Nat.mul_add,Nat.mul_one] at e
  have m := Nat.mul_lt_mul_of_pos_left (show 3*(3^odds y j*y)<2^j*b by omega)
    (by omega : 0<a)
  rw [Nat.mul_left_comm a 3] at m
  rw [Nat.mul_assoc 6,Nat.mul_assoc 6,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2] at c
  apply Nat.lt_of_not_ge
  intro l
  have x := Nat.mul_le_mul_right (2^j*b) (Nat.lt_of_lt_of_le s l)
  rw [Nat.succ_mul,Nat.mul_assoc 2] at x
  omega

theorem band {a b y r j i d : Nat} (big : 1<a) (p : 2≤r) (small : r≤a)
    (jp : 0<j) (g : Guard a b) (e : 3^r*(y+1)=2^j*b+1)
    (left : i≤d+1) (right : d≤i+1) (sync : run y i=run (2^j*b) d) : j<d := by
  apply Nat.lt_of_not_ge
  intro le
  have t := GuardPeakOuter.displaced (by omega : 0<r) big jp g e le sync
  have q : i=d := by omega
  subst i
  have h := align le sync
  rw [Nat.add_sub_of_le le] at h
  have := same big p jp g e h
  omega

theorem above {b z r j i d : Nat} (p : 0<r)
    (e : z+1=3^r*(2^j*b+1)) (left : i≤d+1)
    (sync : run z i=run (2^j*b) d) : j<d := by
  apply Nat.lt_of_not_ge
  intro le
  have w := scaled z (i+(j-d))
  rw [align le sync] at w
  have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<3)
    (Nat.zero_le (odds z (i+(j-d)))))
  have s := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2)
    (show i+(j-d)≤j+1 by omega))
  rw [Nat.pow_succ',Nat.mul_assoc 2] at s
  have t := Nat.mul_le_mul_right (2^j*b+1) (Nat.pow_le_pow_right (by decide : 0<3) p)
  rw [← e] at t
  omega
#print axioms band
#print axioms above
end GuardPeakBand
