-- Lean 4.19 and 4.30-rc2. Elementary ternary lifting, no external inputs.
import Std
namespace SummitLift

theorem powUnit (n : Nat) : (2^n)%3≠0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

theorem mulUnit {a b : Nat} (h : a%3≠0) (g : b%3≠0) : a*b%3≠0 := by
  rw [Nat.mul_mod]
  have s : a%3=1 ∨ a%3=2 := by omega
  rcases s with s|s <;> rw [s] <;> omega

theorem step (k : Nat) : ∃ s u, 64 ∣ s ∧ u%3≠0 ∧ 2^s=1+3^(k+1)*u := by
  induction k with
  | zero => exact ⟨64,6148914691236517205,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨s,u,q,b,e⟩ := ih
    let v := 2^s
    let d := 3^k*u
    have r : v=1+3*d := by unfold d v;rw [e,Nat.pow_succ',Nat.mul_assoc]
    have t : v*v+v+1=3*(1+3*d+3*d*d) := by
      rw [r,Nat.add_mul,Nat.mul_add (3*d),Nat.one_mul,Nat.mul_one,← Nat.mul_assoc (3*d) 3,
        Nat.mul_right_comm (3:Nat) d 3,Nat.mul_assoc 3 3]
      rw [Nat.mul_assoc 3 (3*d) d] <;> omega
    let w := 1+3*d+3*d*d
    have c : w%3≠0 := by unfold w;rw [Nat.mul_assoc];omega
    refine ⟨s*3,u*w,Nat.dvd_mul_right_of_dvd q _,mulUnit b c,?_⟩
    rw [Nat.pow_mul,Nat.pow_succ 3 (k+1),Nat.mul_mul_mul_comm (3^(k+1)) 3 u w,← t]
    change v^3=1+3^(k+1)*u*(v*v+v+1)
    have z : v*(v*v+v+1)=v*v+v+1+3^(k+1)*u*(v*v+v+1) := by
      conv => lhs;lhs;rw [show v=1+3^(k+1)*u from e]
      rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at z
    rw [Nat.pow_succ,Nat.pow_two];omega

theorem odd (n : Nat) (p : n%2=1) : 2^n%3=2 := by
  have h (k : Nat) : (2:Nat)^(2*k+1)%3=2 := by
    rw [Nat.pow_succ,Nat.pow_mul]
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ,Nat.mul_right_comm];omega
  exact (show 2^n%3=2 by simpa [show 2*(n/2)+1=n by omega] using h (n/2))

theorem minus (k : Nat) : ∃ j, j%2=1 ∧ 3^(k+1) ∣ 2^j+1 := by
  induction k with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨j,p,q⟩ := ih
    let x := 2^j
    have r : x%3=2 := odd j p
    have v : x≤x*x := Nat.le_mul_of_pos_right x (Nat.pow_pos (by decide))
    have h : 3 ∣ x*x-x+1 := by
      have u : x*x%3=1 := by rw [Nat.mul_mod,r]
      omega
    have f : x^3+1=(x+1)*(x*x-x+1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_sub,Nat.mul_one,Nat.pow_succ,Nat.pow_two,
        ← Nat.mul_assoc]
      have := Nat.mul_le_mul_left x v
      rw [← Nat.mul_assoc] at this
      omega
    refine ⟨j*3,by omega,?_⟩
    rw [Nat.pow_mul,Nat.pow_succ 3 (k+1)]
    change _ ∣ x^3+1
    rw [f];exact Nat.mul_dvd_mul q h

def Good (j r k : Nat) := 3^(r+1) ∣ 2^j*(2^(31+64*k)-1)+1

theorem lift (j r L : Nat) (o : j%2=1) : ∃ k≥L, Good j r k := by
  induction r with
  | zero =>
    refine ⟨L,Nat.le_refl _,?_⟩
    have h := odd (31+64*L) (by omega)
    have v : 2^j*(2^(31+64*L)-1)%3=2 := by
      have : 2≤2^(31+64*L) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤31+64*L)
      rw [Nat.mul_mod,odd j o,show (2^(31+64*L)-1)%3=1 by omega]
    unfold Good;omega
  | succ r ih =>
    obtain ⟨k,b,d,e⟩ := ih
    obtain ⟨s,u,⟨i,f⟩,h,g⟩ := step r
    have shift (a c : Nat) (p : 2^j*(2^(31+64*a)-1)+1=3^(r+1)*c) :
        2^j*(2^(31+64*(a+i))-1)+1=3^(r+1)*(c+2^j*2^(31+64*a)*u) := by
      rw [Nat.mul_add 64,← Nat.add_assoc,← f,Nat.pow_add 2 _ s,g,
        Nat.mul_add (2^(31+64*a)),Nat.mul_one]
      have v : 0<2^(31+64*a) := Nat.pow_pos (by decide)
      rw [show 2^(31+64*a)+2^(31+64*a)*(3^(r+1)*u)-1=
        (2^(31+64*a)-1)+2^(31+64*a)*(3^(r+1)*u) by omega,Nat.mul_add,
        Nat.add_right_comm,p,Nat.mul_add (3^(r+1))]
      congr 1;ac_rfl
    have go (a c : Nat) (l : L≤a) (p : 2^j*(2^(31+64*a)-1)+1=3^(r+1)*c)
        (m : c%3=0) : ∃ k≥L, Good j (r+1) k := by
      refine ⟨a,l,?_⟩
      unfold Good
      rw [p,Nat.pow_succ 3 (r+1)]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) (by omega)
    let A := 2^j*2^(31+64*k)*u
    let B := 2^j*2^(31+64*(k+i))*u
    have an : A%3≠0 := mulUnit (mulUnit (powUnit _) (powUnit _)) h
    have ab : B%3=A%3 := by
      unfold A B
      rw [Nat.mul_mod,Nat.mul_mod _ u,Nat.mul_mod (2^j),Nat.mul_mod (2^j) (2^(31+64*k)),
        odd (31+64*(k+i)) (by omega),odd (31+64*k) (by omega)]
    by_cases l : d%3=0
    · exact go k d b e l
    have q := shift k d e
    by_cases m : (d+A)%3=0
    · exact go _ _ (by omega : L≤k+i) q m
    exact go _ (d+A+B) (by omega : L≤k+i+i) (shift _ _ q) (by
      rw [Nat.add_mod,ab]
      have w : d%3<3 := Nat.mod_lt _ (by decide)
      have z : A%3<3 := Nat.mod_lt _ (by decide)
      rw [Nat.add_mod] at m
      rw [Nat.add_mod d A]
      rcases (show A%3=1 ∨ A%3=2 by omega) with v|v <;> rcases (show d%3=1 ∨ d%3=2 by omega) with t|t <;> rw [v,t] at m ⊢ <;> simp at m ⊢)

theorem transfer {j r k : Nat} (u : 3^(r+1) ∣ 2^j+1) (p : Good j r k) :
    3^(r+1) ∣ 2*(2^(29+64*k)-1)+1 := by
  let M := 3^(r+1)
  let x := 2^(29+64*k)
  have z : 0<x := Nat.pow_pos (by decide)
  have f : 2^(31+64*k)=4*x := by
    unfold x;rw [show 31+64*k=2+(29+64*k) by omega,Nat.pow_add]
  unfold Good at p
  rw [f] at p
  have g := Nat.dvd_mul_right_of_dvd u (4*x-1)
  have d : M ∣ 2*(2*(x-1)+1) := by
    have q : (2^j+1)*(4*x-1)=2^j*(4*x-1)+1+2*(2*(x-1)+1) := by
      rw [Nat.add_mul,Nat.one_mul];omega
    rw [q] at g
    exact (Nat.dvd_add_iff_right p).mpr g
  have oddM (v : Nat) : 3^v%2=1 := by
    induction v with
    | zero => rfl
    | succ v ih => rw [Nat.pow_succ];omega
  obtain ⟨b,e⟩ := d
  have t : b%2=0 := by
    have y : M*b%2=0 := by omega
    rw [Nat.mul_mod,show M%2=1 from oddM _] at y;omega
  refine ⟨b/2,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  change 2*(2*(x-1)+1)=2*(M*(b/2))
  rw [e,Nat.mul_left_comm,show 2*(b/2)=b by omega]

theorem both (K L : Nat) :
    ∃ k≥L, ∃ j, 3^(2*(1+K)+1) ∣ 2*(2^(29+64*k)-1)+1 ∧
      3^(2*(j+K)+1) ∣ 2^j*(2^(31+64*k)-1)+1 := by
  obtain ⟨j,h,u⟩ := minus (2*(1+K))
  obtain ⟨k,b,v⟩ := lift j (2*(j+K)) L h
  have p : Good j (2*(1+K)) k :=
    Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 2*(1+K)+1≤2*(j+K)+1)) v
  exact ⟨k,b,j,transfer u p,v⟩
#print axioms both
end SummitLift
