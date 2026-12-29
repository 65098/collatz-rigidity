import TripleAverage
namespace LandingLift
open CrossScale Clock24 OddCharge SiblingHub LandingSpread PhaseFork

def First (M x i b : Nat) :=
  run x i=b ∧ b≤M ∧ ∀ j<i, M<run x j

def Hits (M x b : Nat) := ∃ i, First M x i b

theorem join {M x i b c : Nat} (p : First M x i b) (g : 8≤M)
    (h : Hits 8 b c) : Hits 8 x c := by
  obtain ⟨j,e,l,u⟩ := h
  refine ⟨i+j,by rw [shifted,p.1,e],l,?_⟩
  intro k hk
  by_cases a : k<i
  · exact Nat.lt_of_le_of_lt g (p.2.2 k a)
  rw [show k=i+(k-i) by omega,shifted,p.1]
  exact u _ (by omega)

def lift : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => S (lift k x)

theorem liftOdd (x k : Nat) (o : x%2=1) : lift k x%2=1 := by
  cases k with
  | zero => exact o
  | succ k => rw [lift];unfold S;omega

theorem liftAdd (k x d : Nat) : lift k (x+d)=lift k x+4^k*d := by
  induction k with
  | zero => simp [lift]
  | succ k ih =>
    rw [lift,lift,ih,Nat.pow_succ,Nat.mul_comm (4^k) 4,Nat.mul_assoc]
    unfold S;omega

theorem liftS (k x : Nat) : lift k (S x)=S (lift k x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lift,lift,ih]

theorem liftFirst (x M b k : Nat) (o : x%2=1) (h : First M x 2 b)
    (s : odds x 2=1) :
    First M (lift k x) (2*k+2) b ∧ odds (lift k x) (2*k+2)=1 := by
  induction k with
  | zero => exact ⟨h,s⟩
  | succ k ih =>
    let w := lift k x
    have a : M<w := ih.1.2.2 0 (by omega)
    have t : M<T w := ih.1.2.2 1 (by omega)
    have ow := liftOdd x k o
    have e : T (S w)=4*T w := by
      have r : w%2=1 := ow
      unfold T S;split <;> split <;> omega
    have f : T (4*T w)=2*T w := by unfold T at *;split <;> split <;> omega
    have g := sibling w ow
    have r := weight w (S w) 2 (2*k+1) g
    rw [show 2+1+(2*k+1)=2*(k+1)+2 by omega,show 1+(2*k+1)=2*k+2 by omega] at r
    rw [lift]
    refine ⟨⟨r.1.trans ih.1.1,ih.1.2.1,?_⟩,r.2.1.trans ih.2⟩
    intro j hj
    change M<run (S w) j
    by_cases p : j<3
    · rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with l|l|l
      · rw [l,run];unfold S;omega
      · rw [l,run,run,e];omega
      · rw [l,run,run,run,e,f];omega
    rw [show j=3+(j-3) by omega,shifted,g.1,← shifted]
    exact ih.1.2.2 _ (by omega)

theorem two (x b M : Nat) (o : x%4=1) (h : M<x) (l : b≤M) (e : 3*x+1=4*b) :
    First M x 2 b ∧ odds x 2=1 := by
  have u : T x=2*b := by unfold T;split <;> omega
  have v : T (2*b)=b := by unfold T;split <;> omega
  refine ⟨⟨by simp only [run,u,v],l,?_⟩,by simp only [odds,run,u];omega⟩
  intro j hj
  rcases (show j=0 ∨ j=1 by omega) with a|a
  · rw [a,run];omega
  · rw [a,run,run,u];omega
#print axioms liftFirst
#print axioms join

def M (l : Nat) := 1152*l
def X (l a : Nat) := 48*(24*l+a)+1
def Y (l a b q : Nat) := 48*(24*l+a+b*q)+1
def W (l a d : Nat) := 12*(120*l+a+d)+1
def U (l a : Nat) := 36*(24*l+a)+1
def V (l a b q : Nat) := 36*(24*l+a+b*q)+1
def R (l a d : Nat) := 9*(120*l+a+d)+1
def step (_l b q : Nat) := 48*(b*q)
def far (l d : Nat) := 48*(96*l+d)+4

theorem geometry (l a b q d k : Nat) (ha : a<l) (hq : 0<b*q ∧ b*q<5*l) (hd : d<l) :
    let x := lift k (X l a)
    let y := lift k (Y l a b q)
    let w := lift k (W l a d)
    let z := S w
    y=x+4^k*step l b q ∧ z=x+4^k*far l d ∧
    z=y+4^k*(far l d-step l b q) ∧
    First (M l) x (2*k+2) (U l a) ∧ First (M l) y (2*k+2) (V l a b q) ∧
    First (M l) w (2*k+2) (R l a d) ∧ First (M l) z (2*(k+1)+2) (R l a d) ∧
    odds x (2*k+2)=1 ∧ odds y (2*k+2)=1 ∧
    U l a < V l a b q ∧ V l a b q < R l a d := by
  have p := two (X l a) (U l a) (M l) (by unfold X;omega)
    (by unfold X M;omega) (by unfold U M;omega) (by unfold X U;omega)
  have t := two (Y l a b q) (V l a b q) (M l) (by unfold Y;omega)
    (by unfold Y M;omega) (by unfold V M;omega) (by unfold Y V;omega)
  have u := two (W l a d) (R l a d) (M l) (by unfold W;omega)
    (by unfold W M;omega) (by unfold R M;omega) (by unfold W R;omega)
  have g := liftFirst _ _ _ k (by unfold X;omega) p.1 p.2
  have h := liftFirst _ _ _ k (by unfold Y;omega) t.1 t.2
  have i := liftFirst _ _ _ k (by unfold W;omega) u.1 u.2
  have j := liftFirst _ _ _ (k+1) (by unfold W;omega) u.1 u.2
  refine ⟨?_,?_,?_,g.1,h.1,i.1,j.1,g.2,h.2,?_,?_⟩
  · rw [← liftAdd,show Y l a b q=X l a+step l b q by unfold X Y step;omega]
  · rw [← liftS,← liftAdd,show S (W l a d)=X l a+far l d by unfold S W X far;omega]
  · rw [← liftS,← liftAdd,show S (W l a d)=Y l a b q+(far l d-step l b q) by
      unfold S W Y far step;omega]
  · unfold U V;omega
  · unfold V R;omega

def Cross (x y w z : Nat) :=
  Hits 8 x 5 ∧ Hits 8 y 7 ∧ Hits 8 w 8 ∧ Hits 8 z 8 ∧
  (∃ i, run x i=5 ∧ run x (i+1)=8) ∧
  (∃ j, run y j=5 ∧ run y (j+1)=8) ∧
  (∃ s, run w s=16 ∧ run w (s+1)=8) ∧
  (∃ t, run z t=16 ∧ run z (t+1)=8)

theorem via16 (x : Nat) (px : 8<x) (h : Hits 8 x 8) :
    ∃ s, run x s=16 ∧ run x (s+1)=8 := by
  obtain ⟨s,e,_,g⟩ := h
  cases s with
  | zero => rw [run] at e;omega
  | succ s =>
    refine ⟨s,?_,e⟩
    have a := g s (by omega)
    rw [run] at e
    unfold T at e
    split at e <;> omega

theorem cross (l a b q d k : Nat) (ha : a<l) (hq : 0<b*q ∧ b*q<5*l) (hd : d<l)
    (p : Hits 8 (U l a) 5) (g : Hits 8 (V l a b q) 7) (h : Hits 8 (R l a d) 8) :
    Cross (lift k (X l a)) (lift k (Y l a b q)) (lift k (W l a d)) (S (lift k (W l a d))) := by
  obtain ⟨_,_,_,i,j,s,t,_⟩ := geometry l a b q d k ha hq hd
  have m : 8≤M l := by unfold M;omega
  have x := join i m p
  have y := join j m g
  have w := join s m h
  have z := join t m h
  refine ⟨x,y,w,z,?_,?_,via16 _ (Nat.lt_of_le_of_lt m (s.2.2 0 (by omega))) w,
    via16 _ (Nat.lt_of_le_of_lt m (t.2.2 0 (by omega))) z⟩
  · obtain ⟨n,e,_⟩ := x
    exact ⟨n,e,by rw [run,e];decide⟩
  · obtain ⟨n,e,_⟩ := y
    refine ⟨n+7,?_,?_⟩
    · rw [shifted,e];decide
    · rw [Nat.add_assoc,shifted,e];decide
#print axioms geometry
#print axioms cross
end LandingLift
