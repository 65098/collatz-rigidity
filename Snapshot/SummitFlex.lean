-- Lean 4.19 / 4.30-rc2. Arbitrary successive refinements in the triple progression.
import SummitLift
namespace SummitFlex
open SummitLift
theorem step (k : Nat) : ∃ s u, 16384 ∣ s ∧ u%3≠0 ∧ 2^s=1+3^(k+1)*u := by
  induction k with
  | zero => exact ⟨16384,(2^16384-1)/3,by decide,by decide +kernel,by decide +kernel⟩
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

def Fits (A C r t : Nat) := ∃ d, A*2^t+1=C+3^(r+1)*d

theorem refineOne {A C r t : Nat} (p : A%3≠0) (b : Fits A C r t) :
    ∃ s, 16384 ∣ s ∧ Fits A C (r+1) (t+s) := by
  obtain ⟨d,e⟩ := b
  obtain ⟨s,u,q,h,g⟩ := step r
  have shift (a c : Nat) (z : A*2^a+1=C+3^(r+1)*c) :
      A*2^(a+s)+1=C+3^(r+1)*(c+A*2^a*u) := by
    rw [Nat.pow_add,g,Nat.mul_add (2^a),Nat.mul_one,Nat.mul_add,
      Nat.add_right_comm,z,Nat.mul_add (3^(r+1)),← Nat.add_assoc]
    congr 1;ac_rfl
  have go (a c : Nat) (l : 16384 ∣ a) (v : A*2^(t+a)+1=C+3^(r+1)*c)
      (m : c%3=0) : ∃ s, 16384 ∣ s ∧ Fits A C (r+1) (t+s) := by
    refine ⟨a,l,c/3,?_⟩
    rw [v,Nat.pow_succ 3 (r+1),Nat.mul_assoc,show 3*(c/3)=c by omega]
  let U := A*2^t*u
  let V := A*2^(t+s)*u
  have un : U%3≠0 := mulUnit (mulUnit p (powUnit _)) h
  have bv : V=U*2^s := by unfold V U;rw [Nat.pow_add];ac_rfl
  have ab : V%3=U%3 := by
    have w : 2^s%3=1 := by rw [g,Nat.pow_succ',Nat.mul_assoc];omega
    rw [bv,Nat.mul_mod,w,Nat.mul_one,Nat.mod_mod]
  by_cases l : d%3=0
  · exact go 0 d (Nat.dvd_zero _) e l
  have y := shift _ _ e
  by_cases m : (d+U)%3=0
  · exact go s _ q y m
  refine go (s+s) (d+U+V) (Nat.dvd_add q q) (by rw [← Nat.add_assoc];exact shift _ _ y) ?_
  rw [Nat.add_mod,ab,Nat.add_mod d U]
  have w : d%3<3 := Nat.mod_lt _ (by decide)
  have z : U%3<3 := Nat.mod_lt _ (by decide)
  rw [Nat.add_mod] at m
  rcases (show U%3=1 ∨ U%3=2 by omega) with v|v <;>
    rcases (show d%3=1 ∨ d%3=2 by omega) with j|j <;> rw [v,j] at m ⊢ <;> simp at m ⊢

theorem more {A C r : Nat} (p : A%3≠0) (b : Fits A C r 0) (v : Nat) :
    ∃ t, 16384 ∣ t ∧ Fits A C (r+v) t := by
  induction v with
  | zero => exact ⟨0,Nat.dvd_zero _,b⟩
  | succ v ih =>
    obtain ⟨t,q,g⟩ := ih
    obtain ⟨s,l,w⟩ := refineOne p g
    exact ⟨_,Nat.dvd_add q l,w⟩

theorem cancelTwo {r x : Nat} (p : 3^r ∣ 2*x) : 3^r ∣ x := by
  obtain ⟨b,e⟩ := p
  have z : 3^r%2=1 := by
    clear e
    induction r with
    | zero => rfl
    | succ r ih => rw [Nat.pow_succ];omega
  have t : b%2=0 := by
    have y : 3^r*b%2=0 := by omega
    rw [Nat.mul_mod,z] at y;omega
  refine ⟨b/2,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [e,Nat.mul_left_comm,show 2*(b/2)=b by omega]

theorem cancel (r x i : Nat) (p : 3^r ∣ 2^i*x) : 3^r ∣ x := by
  induction i with
  | zero => simpa using p
  | succ i ih => rw [Nat.pow_succ',Nat.mul_assoc] at p;exact ih (cancelTwo p)

def Paid (K r n : Nat) :=
  ∃ j, 2*(j+K)≤r ∧ 3^(2*(j+K)+1) ∣ 2^j*(2^n-1)+1

theorem keep {K r n R t : Nat} (g : Paid K r n) (l : r≤R)
    (z : 3^(r+1) ∣ 2^t-1) : Paid K R (n+t) := by
  obtain ⟨j,p,h⟩ := g
  have a := Nat.two_pow_pos n
  have b := Nat.two_pow_pos t
  have w : 2^(n+t)-1=2^n-1+2^n*(2^t-1) := by
    rw [Nat.pow_add,Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right (2^n) b;omega
  refine ⟨j,by omega,?_⟩
  rw [w,Nat.mul_add (2^j),Nat.add_right_comm (2^j*(2^n-1))]
  exact Nat.dvd_add h (Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 2*(j+K)+1≤r+1)) z) _) _)

theorem adjust (K r n : Nat) (o : n%2=1) :
    ∃ t R, 16384 ∣ t ∧ r≤R ∧ 3^(r+1) ∣ 2^t-1 ∧ Paid K R (n+t) := by
  let x := 2^n-1
  have b : 2≤2^n := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n)
  have g : x%3=1 := by unfold x;have := odd n o;omega
  have p : (2*x)%3≠0 := by omega
  have f : Fits (2*x) 0 0 0 := by
    refine ⟨(2*x+1)/3,?_⟩
    simp;omega
  obtain ⟨i,_,u,e⟩ := more p f r
  let j := i+1
  have d : 2^j*x+1=3^(r+1)*u := by
    rw [Nat.zero_add,Nat.zero_add] at e
    unfold j;rw [Nat.pow_succ, Nat.mul_comm (2^i),Nat.mul_right_comm];exact e
  have y : Fits (2^(j+n)) (2^j) r 0 := by
    refine ⟨u,?_⟩
    rw [Nat.pow_zero,Nat.mul_one,Nat.pow_add,← d]
    unfold x;rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right (2^j) (Nat.two_pow_pos n);omega
  let R := r+2*(j+K)
  obtain ⟨t,q,v,h⟩ := more (powUnit _) y (2*(j+K))
  have z : 3^(r+1) ∣ 2^t-1 := by
    apply cancel _ _ (j+n)
    obtain ⟨w,s⟩ := y
    rw [Nat.pow_zero,Nat.mul_one] at s
    have a : 3^(r+1) ∣ 3^(R+1)*v := Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 3 (by unfold R;omega)) _
    have eq : 2^(j+n)*(2^t-1)+3^(r+1)*w=3^(R+1)*v := by
      change _ = _ + 3^(R+1)*v at h
      have := Nat.le_mul_of_pos_right (2^(j+n)) (Nat.two_pow_pos t)
      rw [Nat.mul_sub,Nat.mul_one];omega
    rw [← eq] at a
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr a
  refine ⟨t,R,q,by unfold R;omega,z,j,by unfold R;omega,?_⟩
  apply Nat.dvd_trans (Nat.pow_dvd_pow 3 (by unfold R;omega : 2*(j+K)+1≤R+1))
  refine ⟨v,?_⟩
  rw [← Nat.pow_add,Nat.add_assoc,Nat.pow_add 2 j] at h
  rw [Nat.mul_sub,Nat.mul_one]
  change _=_+3^(R+1)*v at h
  have := Nat.le_mul_of_pos_right (2^j) (Nat.two_pow_pos (n+t));omega

-- Refine every odd exponent in an arbitrary finite list, preserving all old constraints.
theorem batch (K N : Nat) (b : Nat → Nat) (oddB : ∀ i, b i%2=1) :
    ∃ t R, 16384 ∣ t ∧ ∀ i<N, Paid K R (b i+t) := by
  induction N with
  | zero => exact ⟨0,0,Nat.dvd_zero _,fun _ l => by omega⟩
  | succ N ih =>
    obtain ⟨s,r,u,h⟩ := ih
    have p := oddB N
    obtain ⟨t,R,q,f,z,g⟩ := adjust K r (b N+s) (by omega)
    refine ⟨s+t,R,Nat.dvd_add u q,?_⟩
    intro i l
    rw [← Nat.add_assoc]
    by_cases w : i=N
    · subst i;exact g
    exact keep (h _ (by omega)) f z
#print axioms adjust
#print axioms batch
end SummitFlex
