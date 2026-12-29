-- Lean 4.19 / 4.30-rc2. One-step time displacement on the doubling chain.
import GuardPeakClock
import GuardHalfCharge
namespace GuardPeakLag
open CrossScale Clock24 StableEntry GuardPeakClock

theorem scaled (y i : Nat) : 3^odds y i*y ≤ 2^i*run y i := by
  induction i with
  | zero => simp [odds,run]
  | succ i h =>
    rw [odds,run,Nat.pow_succ,Nat.mul_assoc (2^i)]
    by_cases b : run y i%2=0
    · rw [b,Nat.add_zero,show 2*T (run y i)=run y i by unfold T;rw [if_pos b];omega]
      exact h
    rw [show run y i%2=1 by omega,Nat.pow_succ',Nat.mul_assoc,
      show 2*T (run y i)=3*run y i+1 by unfold T;rw [if_neg b];omega,
      Nat.mul_add,Nat.mul_left_comm (2^i)]
    omega

theorem budget {a b y i : Nat} (u : y%3≠0) (g : Guard a b) (h : run y i=b) :
    a≤y ∧ 3^odds y i*y ≤ 2^i*b ∧
    (3*a)*(2^i*b) ≤ (3*a)*(3^odds y i*y) + odds y i*(2^i*b) := by
  have l := loss (a:=a) (y:=y) i (fun t p =>
    g 0 _ (i-t) (GateTest.unit y t u) (by rw [← shifted,Nat.add_sub_of_le (by omega),h];rfl))
  have w := scaled y i
  rw [h] at l w
  exact ⟨g 0 y i u h,w,l⟩

theorem fast {a b y r i : Nat} (p : 0<r) (big : 1<a) (u : y%3≠0) (g : Guard a b)
    (e : 3^r*(y+1)=2^(i+1)*b+1) (h : run y i=b) :
    a<odds y i ∧ odds y i<r := by
  obtain ⟨l,B,c⟩ := budget u g h
  rw [Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_add,Nat.mul_one] at e
  have t := Nat.pow_le_pow_right (by decide : 0<3) p
  have pos : 0<a := by omega
  have v := Nat.mul_le_mul_left (3^r) (by omega : 1≤y)
  rw [Nat.mul_one] at v
  have s : odds y i<r := Nat.lt_of_not_ge fun ge => by
    have := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) ge)
    omega
  refine ⟨?_,s⟩
  have w := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) s)
  rw [Nat.pow_succ',Nat.mul_assoc] at w
  have q := Nat.mul_lt_mul_of_pos_left (show 3*(3^odds y i*y)<2*(2^i*b) by omega) pos
  rw [Nat.mul_left_comm a 3,Nat.mul_left_comm a 2] at q
  rw [Nat.mul_assoc 3,Nat.mul_assoc 3] at c
  apply Nat.lt_of_mul_lt_mul_right (a:=2^i*b)
  omega

theorem slow {a b y r j : Nat} (p : 0<r) (big : 1<a) (u : y%3≠0) (g : Guard a b)
    (e : 3^r*(y+1)=2^j*b+1) (h : run y (j+1)=b) :
    3*a<2*odds y (j+1) ∧ odds y (j+1)≤r := by
  obtain ⟨l,w,c⟩ := budget u g h
  rw [Nat.mul_add,Nat.mul_one] at e
  have t := Nat.pow_le_pow_right (by decide : 0<3) p
  have v := Nat.mul_le_mul_left (3^r) (by omega : 2≤y)
  rw [Nat.pow_succ',Nat.mul_assoc 2] at w c
  have s : odds y (j+1)≤r := Nat.le_of_not_gt fun gt => by
    have z := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) gt)
    rw [Nat.pow_succ',Nat.mul_assoc] at z
    omega
  refine ⟨?_,s⟩
  have m := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) s)
  have q := Nat.mul_lt_mul_of_pos_left (show 3^odds y (j+1)*y<2^j*b by omega)
    (by omega : 0<a)
  rw [Nat.mul_assoc 3,Nat.mul_assoc 3,Nat.mul_left_comm a 2,
    Nat.mul_left_comm (odds y (j+1)) 2] at c
  apply Nat.lt_of_mul_lt_mul_right (a:=2^j*b)
  rw [Nat.mul_assoc,Nat.mul_assoc 2]
  omega

theorem align {b y i j d : Nat} (le : d≤j)
    (sync : run y i=run (2^j*b) d) : run y (i+(j-d))=b := by
  rw [shifted,sync,← shifted,Nat.add_sub_of_le le,PrimitiveRoots.halve]

theorem displaced {a b y r i j d : Nat} (p : 0<r) (big : 1<a)
    (u : y%3≠0) (g : Guard a b) (e : 3^r*(y+1)=2^j*b+1)
    (le : d≤j) (sync : run y i=run (2^j*b) d) :
    (i+1=d → a<odds y (i+(j-d)) ∧ odds y (i+(j-d))<r) ∧
    (i=d+1 → 3*a<2*odds y (j+1) ∧ odds y (j+1)≤r) := by
  have h := align le sync
  constructor
  · intro q
    apply fast p big u g _ h
    rw [show i+(j-d)+1=j by omega,e]
  · intro q
    apply slow p big u g e
    rwa [show j+1=i+(j-d) by omega]

theorem orbit {a k j t i d q : Nat} (big : 1<a) (g : Guard a a)
    (e : 2^(j+2)*run a t+1=3^(k+2)*q)
    (le : d≤j+2) (sync : run (3*q-1) i=run (2^(j+2)*run a t) d) :
    3^(k+1)*(a+1)≤2^k*(2^(j+2)*run a t+1) ∧
    (i+1=d → a<k) ∧ (i=d+1 → 3*a<2*(k+1)) := by
  have pos : 0<q := by
    by_cases h : q=0
    · rw [h,Nat.mul_zero] at e;omega
    omega
  have v : Guard a (run a t) := by
    intro n y l u h
    exact g (t+n) y l u (by rw [shifted,h])
  have z : 3^(k+1)*(3*q-1+1)=2^(j+2)*run a t+1 := by
    rw [Nat.sub_add_cancel (by omega : 1≤3*q),e,Nat.pow_succ 3 (k+1),Nat.mul_assoc]
  have h := displaced (by omega : 0<k+1) big (by omega : (3*q-1)%3≠0) v z le sync
  exact ⟨GuardHalfCharge.orbit g ⟨q,e⟩,fun j => by have := h.1 j;omega,
    fun j => by have := h.2 j;omega⟩
#print axioms displaced
#print axioms orbit
end GuardPeakLag
