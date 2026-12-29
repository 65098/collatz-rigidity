import RatioMass
namespace SignedMass
open CrossScale Clock24 ChargeSeparation LandingSpread RatioMass OddCharge

theorem lock (a b u v R : Nat) (pv : 0<v) (geom : 3*u ≤ 4*v)
    (r : 4 ≤ R) (h : R*(2^b*v) ≤ (R+1)*(2^a*u)) : b ≤ a := by
  by_cases k : b ≤ a
  · exact k
  have g := Nat.pow_le_pow_right (by decide : 0<2) (show a+1 ≤ b by omega)
  rw [Nat.pow_succ] at g
  have e := Nat.le_trans (Nat.mul_le_mul_left R (Nat.mul_le_mul_right v g)) h
  rw [Nat.mul_assoc (2^a), Nat.mul_left_comm R, Nat.mul_left_comm (R+1)] at e
  have l := Nat.le_of_mul_le_mul_left e (Nat.pow_pos (by decide))
  have w := Nat.mul_le_mul_left (R+1) geom
  rw [Nat.mul_left_comm (R+1) 3,Nat.mul_left_comm (R+1) 4,Nat.succ_mul R v] at w
  have m := Nat.mul_le_mul_right v r
  rw [Nat.mul_left_comm R 2] at l
  omega

def num (x h i j : Nat) := factor i (odds (x+h) j)*(x+h)
def den (x _h i j : Nat) := factor j (odds x i)*x

theorem spread (x h d i j k l R : Nat) (hx : 0<x) (hh : h≤x) (hd : d≤x)
    (r : 4 ≤ R)
    (count : odds x i+odds (x+d+h) l=odds (x+h) j+odds (x+d) k)
    (p : R*(num x h i j * den (x+d) h k l) ≤ (R+1)*(den x h i j * num (x+d) h k l))
    (q : R*(den x h i j * num (x+d) h k l) ≤ (R+1)*(num x h i j * den (x+d) h k l)) :
    R*(h*d) ≤ x*(x+d+h) := by
  have a : num x h i j * den (x+d) h k l =
      3^(odds x i+odds (x+d+h) l)*(2^(i+l)*((x+h)*(x+d))) := by
    unfold num den factor
    rw [count,Nat.pow_add,Nat.pow_add];ac_rfl
  have b : den x h i j * num (x+d) h k l =
      3^(odds x i+odds (x+d+h) l)*(2^(j+k)*(x*(x+d+h))) := by
    unfold num den factor
    rw [Nat.pow_add,Nat.pow_add];ac_rfl
  rw [a,b,Nat.mul_left_comm R,Nat.mul_left_comm (R+1)] at p q
  have m := Nat.le_of_mul_le_mul_left p (Nat.pow_pos (by decide))
  have n := Nat.le_of_mul_le_mul_left q (Nat.pow_pos (by decide))
  have e : (x+h)*(x+d) = x*(x+d+h)+h*d := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm h x];omega
  have f : 3*(h*d) ≤ x*(x+d+h) := by
    rw [Nat.mul_add,Nat.mul_add]
    have u := Nat.mul_le_mul hh hd
    have v := Nat.mul_le_mul_right d hh
    have w := Nat.mul_le_mul_left h hd
    rw [Nat.mul_comm h x] at w
    omega
  have t := lock _ _ _ _ _ (Nat.mul_pos hx (show 0<x+d+h by omega)) (by omega) r n
  have z := Nat.le_trans m (Nat.mul_le_mul_left (R+1)
    (Nat.mul_le_mul_right (x*(x+d+h)) (Nat.pow_le_pow_right (by decide : 0<2) t)))
  rw [Nat.mul_left_comm R,Nat.mul_left_comm (R+1)] at z
  have s := Nat.le_of_mul_le_mul_left z (Nat.pow_pos (by decide))
  rw [e,Nat.mul_add,Nat.succ_mul] at s
  omega
#print axioms spread
end SignedMass

namespace SignedMass
open CrossScale Clock24 ChargeSeparation LandingSpread RatioMass OddCharge

def Near (R a b c d : Nat) :=
  R*(a*d) ≤ (R+1)*(b*c) ∧ R*(b*c) ≤ (R+1)*(a*d)

theorem transport (R a b c d e f g h : Nat)
    (p : a*f=b*e) (q : c*h=d*g) (pos : 0<b*d)
    (s : Near R a b c d) : Near R e f g h := by
  have t : b*d*(e*h) = f*h*(a*d) := by rw [Nat.mul_mul_mul_comm,← p];ac_rfl
  have u : b*d*(f*g) = f*h*(b*c) := by rw [Nat.mul_mul_mul_comm,← q];ac_rfl
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm _ R,t,Nat.mul_left_comm (b*d) (R+1),u,
        Nat.mul_left_comm R,Nat.mul_left_comm (R+1)]
    exact Nat.mul_le_mul_left _ s.1
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm _ R,u,Nat.mul_left_comm (b*d) (R+1),t,
        Nat.mul_left_comm R,Nat.mul_left_comm (R+1)]
    exact Nat.mul_le_mul_left _ s.2

def up (x h i j : Nat) := top x i * base (x+h) j
def down (x h i j : Nat) := base x i * top (x+h) j

theorem mass (A N c D L R : Nat) (f : Nat → Bool) (i j : Nat → Nat)
    (pa : 0 < A) (pn : 2 ≤ N) (pc : c < 2*A) (pd : D ≤ N)
    (pr : 4 ≤ R)
    (x : Nat → Nat) (form : ∀ a, x a = A*(N+a)+c)
    (good : ∀ a < N, f a = true →
      run (x a) (i a) = run (x a+A*D) (j a) ∧
      odds (x a) (i a) ≤ odds (x a+A*D) (j a)+L ∧
      odds (x a+A*D) (j a) ≤ odds (x a) (i a)+L)
    (same : ∀ a b, a ≤ b → b < N → f a = true → f b = true →
      Near R (up (x a) (A*D) (i a) (j a)) (down (x a) (A*D) (i a) (j a))
        (up (x b) (A*D) (i b) (j b)) (down (x b) (A*D) (i b) (j b))) :
    R*D*hits f N ≤ (2*L+1)*(R*D+16*(N*N)) := by
  let t := fun a => odds (x a) (i a) + L - odds (x a+A*D) (j a)
  apply rows f t
  · intro a ha fa
    have p := (good a ha fa).2.1
    unfold t
    omega
  intro a b ab hb fa fb eq
  obtain ⟨u,v,y⟩ := good a (by omega) fa
  obtain ⟨w,z,s⟩ := good b hb fb
  have count : odds (x a) (i a) + odds (x b+A*D) (j b) =
      odds (x a+A*D) (j a) + odds (x b) (i b) := by
    unfold t at eq
    omega
  have low := Nat.mul_pos pa (show 0<N by omega)
  have lower (k : Nat) : A*N ≤ x k := by
    rw [form k,Nat.mul_add]
    omega
  have ps (k : Nat) : 0 < down (x k) (A*D) (i k) (j k) := by
    have p := lower k
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) (pos _ _ (by omega))
  have e : Near R (num (x a) (A*D) (i a) (j a)) (den (x a) (A*D) (i a) (j a))
        (num (x b) (A*D) (i b) (j b)) (den (x b) (A*D) (i b) (j b)) :=
    transport _ _ _ _ _ _ _ _ _ (ratio _ _ _ _ u) (ratio _ _ _ _ w)
      (Nat.mul_pos (ps a) (ps b)) (same a b ab hb fa fb)
  have xb : x b = x a + A*(b-a) := by
    rw [form b,form a,show N+b=N+a+(b-a) by omega,Nat.mul_add A (N+a)]
    omega
  rw [xb] at count e
  have h := spread _ _ _ _ _ _ _ _ (Nat.lt_of_lt_of_le low (lower a))
    (Nat.le_trans (Nat.mul_le_mul_left A pd) (lower a))
    (Nat.le_trans (Nat.mul_le_mul_left A (show b-a ≤ N by omega)) (lower a))
    pr count e.1 e.2
  have big : x a + A*(b-a) + A*D ≤ A*(4*N) := by
    rw [← xb,form b]
    have k := Nat.mul_le_mul_left A (show N+b+D+2 ≤ 4*N by omega)
    rw [Nat.mul_add A (N+b+D),Nat.mul_add A (N+b),Nat.mul_comm A 2] at k
    omega
  have bound := Nat.le_trans h (Nat.mul_le_mul (show x a ≤ A*(4*N) by omega) big)
  rw [Nat.mul_mul_mul_comm A D,Nat.mul_left_comm R,Nat.mul_mul_mul_comm A (4*N),
      Nat.mul_mul_mul_comm 4] at bound
  rw [Nat.mul_assoc R D]
  exact Nat.le_of_mul_le_mul_left bound (Nat.mul_pos pa pa)
#print axioms transport
#print axioms mass
end SignedMass
