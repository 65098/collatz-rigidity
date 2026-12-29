import TripleAverage
namespace TernaryEnergy
open OddCharge TripleAverage
def Per (n : Nat) (f : Nat → Nat) := ∀ i, f (i+n)=f i

theorem shift {n : Nat} {f : Nat → Nat} (p : Per n f) (b : Nat) :
    bill (fun i => f (i+b)) n = bill f n := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have e (k : Nat) : bill (fun i => f (i+(b+1))) k + f b =
        bill (fun i => f (i+b)) k + f (k+b) := by
      induction k with
      | zero => simp [bill]
      | succ k g =>
        rw [bill,bill,show k+1+b=k+(b+1) by omega]
        omega
    have := e n
    rw [Nat.add_comm n b,p b,ih] at this
    omega

theorem twice {n : Nat} {f : Nat → Nat} (p : Per n f) (o : n%2=1) :
    bill (fun i => f (2*i)) n = bill f n := by
  have h : Per n (fun i => f (2*i)) := by
    intro i
    change f (2*(i+n)) = _
    rw [show 2*(i+n)=2*i+n+n by omega,p,p]
  have t := shift h (n/2+1)
  have r : (fun i => f (2*(i+(n/2+1)))) = (fun i => f (2*i+1)) := by
    funext i;rw [show 2*(i+(n/2+1))=2*i+1+n by omega,p]
  rw [r] at t
  have g (k : Nat) : bill f (2*k) =
      bill (fun i => f (2*i)) k + bill (fun i => f (2*i+1)) k := by
    induction k with
    | zero => simp [bill]
    | succ k ih => rw [Nat.mul_succ,bill,bill,ih,bill,bill];omega
  have j (k : Nat) : bill f (n+k) = bill f n + bill f k := by
    induction k with
    | zero => simp [bill]
    | succ k ih => rw [← Nat.add_assoc,bill,ih,bill,Nat.add_comm n k,p];omega
  have u := g n
  rw [Nat.two_mul,j,t] at u
  omega

theorem stride {n : Nat} {f : Nat → Nat} (p : Per n f) (o : n%2=1) (b : Nat) :
    bill (fun i => f (2*i+b)) n = bill f n ∧
    bill (fun i => f (4*i+b)) n = bill f n := by
  have q : Per n (fun i => f (i+b)) := by
    intro i;change f (i+n+b)=_; rw [show i+n+b=i+b+n by omega,p]
  have u := (twice q o).trans (shift p b)
  have v : Per n (fun i => f (2*i+b)) := by
    intro i;change f (2*(i+n)+b)=_;rw [show 2*(i+n)+b=2*i+b+n+n by omega,p,p]
  have t := (twice v o).trans u
  simp only [← Nat.mul_assoc] at t
  exact ⟨u,t⟩

theorem cs (x y : Nat) : 2*x*y ≤ x*x+y*y := by
  by_cases z : x=y
  · subst y;rw [Nat.mul_assoc];omega
  rcases Nat.le_total x y with h|h
  · have g := Nat.mul_le_mul_right (y-x) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at g
    have w := Nat.mul_le_mul h h
    have := Nat.mul_le_mul_left x h
    rw [Nat.mul_assoc];omega
  · have g := Nat.mul_le_mul_right (x-y) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at g
    have w := Nat.mul_le_mul h h
    have := Nat.mul_le_mul_right y h
    rw [Nat.mul_assoc];omega

theorem one (a x y : Nat) (e : 4*a=2*x+y) :
    7392*(a*a) ≤ 2816*(x*x)+1344*(y*y) := by
  have t := cs (22*x) (21*y)
  rw [show 2*(22*x)*(21*y)=924*(x*y) by rw [show 924=2*22*21 by decide];ac_rfl,
      show 22*x*(22*x)=484*(x*x) by rw [show 484=22*22 by decide];ac_rfl,
      show 21*y*(21*y)=441*(y*y) by rw [show 441=21*21 by decide];ac_rfl] at t
  have u := congrArg (fun i => i*i) e
  simp only [Nat.add_mul,Nat.mul_add] at u
  rw [show 4*a*(4*a)=16*(a*a) by rw [show 16=4*4 by decide];ac_rfl,
      show 2*x*(2*x)=4*(x*x) by rw [show 4=2*2 by decide];ac_rfl,
      show 2*x*y=2*(x*y) by ac_rfl,show y*(2*x)=2*(x*y) by ac_rfl] at u
  omega

theorem two (a x y : Nat) (e : 4*a=2*x+y) :
    1344*(a*a) ≤ 352*(x*x)+1848*(y*y) := by
  have t := cs (2*x) (21*y)
  rw [show 2*(2*x)*(21*y)=84*(x*y) by rw [show 84=2*2*21 by decide];ac_rfl,
      show 2*x*(2*x)=4*(x*x) by rw [show 4=2*2 by decide];ac_rfl,
      show 21*y*(21*y)=441*(y*y) by rw [show 441=21*21 by decide];ac_rfl] at t
  have u := congrArg (fun i => i*i) e
  simp only [Nat.add_mul,Nat.mul_add] at u
  rw [show 4*a*(4*a)=16*(a*a) by rw [show 16=4*4 by decide];ac_rfl,
      show 2*x*(2*x)=4*(x*x) by rw [show 4=2*2 by decide];ac_rfl,
      show 2*x*y=2*(x*y) by ac_rfl,show y*(2*x)=2*(x*y) by ac_rfl] at u
  omega

def sq (f : Nat → Nat) (j : Nat) := f j * f j
def E (f : Nat → Nat) (n : Nat) := bill (sq f) n

theorem perSq {n : Nat} {f : Nat → Nat} (p : Per n f) : Per n (sq f) := by
  intro i;unfold sq;rw [p]

-- A0,A1,A2 are the three fibres indexed by (2u+1) mod 3.
theorem fibres (n : Nat) (o : n%2=1) (X Y A0 A1 A2 : Nat → Nat)
    (px : Per n X) (py : Per n Y) (p0 : Per n A0) (p1 : Per n A1) (p2 : Per n A2)
    (rel : ∀ i, 2*X i=Y (2*i))
    (h0 : ∀ i, 4*A0 i=A1 (4*i+2))
    (h1 : ∀ i, 4*A1 i=2*X (2*i)+A2 (4*i))
    (h2 : ∀ i, 4*A2 i=2*Y (2*i+1)+A0 (4*i+3)) :
    7*(E A0 n + E A1 n + E A2 n) ≤ 3*E Y n := by
  have eq : 4*E X n = E Y n := by
    unfold E
    rw [← scale,← twice (perSq py) o]
    apply congrArg (fun f => bill f n)
    funext i
    unfold sq
    rw [← rel,show 4=2*2 by decide];ac_rfl
  have ze : 16*E A0 n = E A1 n := by
    unfold E
    rw [← scale,← (stride (perSq p1) o 2).2]
    apply congrArg (fun f => bill f n)
    funext i
    unfold sq
    rw [← h0,show 16=4*4 by decide];ac_rfl
  have a : 7392*E A1 n ≤ 2816*E X n + 1344*E A2 n := by
    unfold E
    rw [← twice (perSq px) o,← (stride (perSq p2) o 0).2,← scale,← scale,← scale,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    exact one _ _ _ (h1 i)
  have b : 1344*E A2 n ≤ 352*E Y n + 1848*E A0 n := by
    unfold E
    rw [← (stride (perSq py) o 1).1,← (stride (perSq p0) o 3).2,← scale,← scale,← scale,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    exact two _ _ _ (h2 i)
  omega

theorem thirds (f : Nat → Nat) (n : Nat) :
    E f (3*n) = E (fun i => f (3*i)) n + E (fun i => f (3*i+1)) n +
    E (fun i => f (3*i+2)) n := by
  unfold E
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [Nat.mul_succ,bill,bill,bill,ih,bill,bill,bill]
    simp only [sq] at *
    omega

def Atom (n : Nat) (f : Nat → Nat) := Per (3*n) f ∧
  (∀ i, f (3*i)=0) ∧ ∀ i, 2*f (3*i+1)=f (6*i+2)

theorem subper {n k : Nat} {f : Nat → Nat} (p : Per (k*n) f) (b : Nat) :
    Per n (fun i => f (k*i+b)) := by
  intro i
  change f (k*(i+n)+b)=_
  rw [Nat.mul_add,Nat.add_right_comm,p]

theorem splitE {n : Nat} {f : Nat → Nat} (h : Atom n f) (o : n%2=1) :
    4*E f (3*n)=5*E (fun i => f (3*i+2)) n := by
  have z : E (fun i => f (3*i)) n=0 := by
    suffices q : ∀ j, E (fun i => f (3*i)) j=0 from q n
    intro j;unfold E
    induction j with
    | zero => rfl
    | succ j ih => rw [bill,ih];simp [sq,h.2.1]
  have e : 4*E (fun i => f (3*i+1)) n = E (fun i => f (3*i+2)) n := by
    unfold E
    rw [← scale,← twice (perSq (subper h.1 2)) o]
    apply congrArg (fun g => bill g n)
    funext i
    simp only [sq]
    rw [show 3*(2*i)+2=6*i+2 by omega,← h.2.2,show 4=2*2 by decide];ac_rfl
  rw [thirds,z];omega

theorem contraction (n : Nat) (o : n%2=1) (f g : Nat → Nat)
    (a : Atom n f) (b : Atom (3*n) g)
    (step : ∀ u, 4*g (3*u+2)=2*f (2*u+1)+g (12*u+8)) :
    7*E g (3*(3*n)) ≤ 3*E f (3*n) := by
  let y := fun i => g (3*i+2)
  have p : Per (3*n) y := subper b.1 2
  have t := fibres n o _ _ _ _ _ (subper a.1 1) (subper a.1 2)
    (subper p 1) (subper p 0) (subper p 2)
    (by intro i;rw [show 3*(2*i)+2=6*i+2 by omega];exact a.2.2 i)
    (by
      intro i
      unfold y
      rw [step,show 2*(3*i+1)+1=3*(2*i+1) by omega,a.2.1]
      simp only [Nat.mul_zero,Nat.zero_add]
      congr 1;omega)
    (by
      intro i
      unfold y
      rw [step,show 2*(3*i+0)+1=3*(2*i)+1 by omega,
        show 12*(3*i+0)+8=3*(3*(4*i)+2)+2 by omega])
    (by
      intro i
      unfold y
      rw [step,show 2*(3*i+2)+1=3*(2*i+1)+2 by omega,
        show 12*(3*i+2)+8=3*(3*(4*i+3)+1)+2 by omega])
  have r := splitE b (by omega)
  change 4*E g (3*(3*n))=5*E y (3*n) at r
  rw [thirds y] at r
  have w := splitE a o
  simp only [Nat.add_zero] at t
  omega
#print axioms fibres
#print axioms contraction
end TernaryEnergy
