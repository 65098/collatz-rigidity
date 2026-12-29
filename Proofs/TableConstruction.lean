import Proofs.PositiveEnergy

namespace Competition
open TernaryEnergy

-- Build a common denominator for each finite depth by clearing a doubling cycle.
def inputAt (f : Nat → Nat) (x : Nat) :=
  if x%3=2 then f (prev x) else 0

def cycleSum (b : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => 2^n*b x + cycleSum b n (2*x)

theorem cycleEquation (b : Nat → Nat) (n x : Nat) :
    2*cycleSum b n x + b (2^n*x) = 2^n*b x + cycleSum b n (2*x) := by
  induction n generalizing x with
  | zero => simp [cycleSum]
  | succ n ih =>
    have h := ih (2*x)
    rw [cycleSum,cycleSum,Nat.pow_succ,Nat.mul_assoc (2^n) 2 x,
      Nat.mul_comm (2^n) 2,Nat.mul_assoc 2 (2^n)]
    omega

theorem cycleLength (i : Nat) : ∃ L q : Nat, 0<L ∧ 2^L=1+3^i*q := by
  induction i with
  | zero => exact ⟨1,1,by decide,by decide⟩
  | succ i ih =>
    obtain ⟨L,q,p,e⟩ := ih
    cases i with
    | zero => exact ⟨2,1,by decide,by decide⟩
    | succ i =>
      have z : ∃ a, 2^L=1+3*a := by
        refine ⟨3^i*q,?_⟩
        rw [e,Nat.pow_succ,Nat.mul_comm (3^i),Nat.mul_assoc]
      obtain ⟨a,b⟩ := z
      have r : 2^L*2^L+2^L+1 = 3*(2^L*a+2*a+1) := by
        rw [b,Nat.add_mul, Nat.one_mul,Nat.mul_assoc 3 a,
          Nat.mul_comm a (1+3*a)]
        omega
      refine ⟨L+L+L,q*(2^L*a+2*a+1),by omega,?_⟩
      rw [Nat.pow_add,Nat.pow_add,Nat.pow_succ 3 (i+1)]
      have t : ∀ u v : Nat, u=1+v → u*u*u=1+v*(u*u+u+1) := by
        intro u v g
        have h : u*u=u+v*u := by
          conv => lhs; lhs; rw [g]
          rw [Nat.add_mul,Nat.one_mul]
        have j : u*u*u=u*u+v*(u*u) := by
          rw [Nat.mul_assoc]
          conv => lhs; lhs; rw [g]
          rw [Nat.add_mul,Nat.one_mul]
        rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
        omega
      rw [t _ _ e,r]
      ac_rfl

theorem perMultiple {m : Nat} {f : Nat → Nat} (h : Per m f) (x j : Nat) :
    f (x+m*j)=f x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

theorem inputPeriodic {m : Nat} {f : Nat → Nat} (h : Per m f) :
    Per (3*m) (inputAt f) := by
  intro x
  unfold inputAt
  by_cases p : x%3=2
  · rw [if_pos (by omega),if_pos p,show prev (x+3*m)=prev x+m*2 by unfold prev;omega,
      perMultiple h]
  · rw [if_neg (by omega),if_neg p]

theorem cyclePeriodic {m : Nat} {b : Nat → Nat} (h : Per m b) (n : Nat) :
    Per m (cycleSum b n) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [cycleSum,cycleSum,h,show 2*(x+m)=2*x+m+m by omega,ih,ih]

theorem nextLayer {i : Nat} {f : Nat → Nat} (p : Per (3^i) f) :
    ∃ c g, 0<c ∧ layer g i ∧ ∀ x, 2*g x=g (2*x)+c*inputAt f x := by
  obtain ⟨L,q,l,e⟩ := cycleLength (i+1)
  rw [Nat.pow_succ,Nat.mul_comm (3^i)] at e
  have a := inputPeriodic p
  let g := cycleSum (inputAt f) L
  have u : 1<2^L := Nat.lt_of_le_of_lt l Nat.lt_two_pow_self
  have step (x : Nat) : 2*g x=g (2*x)+(2^L-1)*inputAt f x := by
    have h := cycleEquation (inputAt f) L x
    rw [show 2^L*x=x+3*3^i*(q*x) by rw [e,Nat.add_mul,Nat.one_mul,Nat.mul_assoc],perMultiple a] at h
    have r := Nat.mul_le_mul_right (inputAt f x) (Nat.le_of_lt u)
    unfold g
    rw [Nat.sub_mul,Nat.one_mul]
    rw [Nat.one_mul] at r
    omega
  refine ⟨2^L-1,g,by omega,⟨cyclePeriodic a _,?_,?_⟩,step⟩
  · intro x
    unfold g
    clear step
    suffices ∀ n y, cycleSum (inputAt f) n (3*y)=0 from this L x
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [cycleSum,show 2*(3*y)=3*(2*y) by omega,ih]
      simp [inputAt,show 3*y%3≠2 by omega]
  · intro x
    rw [step,show 2*(3*x+1)=6*x+2 by omega]
    simp [inputAt,show (3*x+1)%3≠2 by omega]

theorem scaleLayer (i c : Nat) (f : Nat → Nat) (h : layer f i) :
    layer (fun x => c*f x) i := by
  refine ⟨fun x => congrArg (c*·) (h.1 x),?_,?_⟩
  · intro x; simp [h.2.1]
  · intro x; rw [Nat.mul_left_comm,h.2.2]

theorem finiteTables (k : Nat) :
    ∃ C F, 0<C ∧ Tables F C k ∧ ∀ i<k, layer (F (i+1)) i := by
  induction k with
  | zero =>
    exact ⟨1,fun _ _ => 1,by decide,⟨fun _ => rfl,fun _ p => by omega⟩,fun _ p => by omega⟩
  | succ k ih =>
    obtain ⟨C,F,pos,t,l⟩ := ih
    have p : Per (3^k) (F k) := by
      cases k with
      | zero => intro i; simp [t.1]
      | succ j =>
        rw [Nat.pow_succ,Nat.mul_comm]
        exact (l j (by omega)).1
    obtain ⟨c,g,h,b,r⟩ := nextLayer p
    let G := fun n x => if n=k+1 then g x else c*F n x
    have old (i : Nat) (m : i≤k) : G i = fun x => c*F i x := by
      funext x; simp [G,show i≠k+1 by omega]
    have top : G (k+1)=g := by funext x; simp [G]
    refine ⟨c*C,G,Nat.mul_pos h pos,⟨?_,?_⟩,?_⟩
    · intro a; rw [old 0 (by omega)]; simp [t.1]
    · intro i m a
      by_cases u : i=k
      · subst i
        rw [top,old k (by omega),r]
        by_cases z : a%3=2 <;> simp [inputAt,z]
      · rw [old (i+1) (by omega),old i (by omega),Nat.mul_left_comm 2 c,
          t.2 i (by omega),Nat.mul_add]
        split <;> simp
    · intro i m
      by_cases u : i=k
      · subst i;rw [top];exact b
      · rw [old _ (by omega)]
        exact scaleLayer i c _ (l i (by omega))

theorem positiveExists (k : Nat) : ∃ C F, PositiveTables F C k := by
  obtain ⟨C,F,h,t,l⟩ := finiteTables (k+1)
  exact ⟨C,F,h,t,fun i p => l i (by omega)⟩

open HeightPool HeightGain WordCover OddCharge

theorem absolutePool (k D lo : Nat) :
    let n := 3*3^k
    let M := bill (fun i => weight (n+i) lo D) (2*n)
    let K := bill (fun i => bit (¬Safe (2^(lo+1)) (n+i))) (2*n)
    9*7^k*M^2 ≤ 40*K*4^D*3^k := by
  obtain ⟨C,F,h⟩ := positiveExists k
  exact normalizedPool h D lo

theorem absoluteCut (k Y D : Nat) (cap : 2^D*(3*3^k)≤Y) :
    9*7^k*E (fun a => atom Y (k+1) a D) (3*3^k) ≤ 5*4^D*3^k := by
  obtain ⟨C,F,h⟩ := positiveExists k
  obtain ⟨p,c,e⟩ := initialScale h
  have r := cutEnergy F C k h.recurrence h.layers Y D cap
  rw [c,e,Nat.pow_two,Nat.pow_two] at r
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos p p)
  rw [show 9=3*3 by decide,show 4=2*2 by decide,Nat.mul_pow]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans r (Nat.le_of_eq (by ac_rfl)))

end Competition
