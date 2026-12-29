import LandingMargins
namespace DeepTriple
open LandingLift TriplePhase LandingMargins TripleAverage CrossScale Clock24 OddCharge

def Coupled (x y k b : Nat) :=
  ∀ s≤2*k+2, odds y s=odds x s ∧ ∃ t, run y s=run x s+b*3^(odds x s)*t

theorem coupled (x y k b d : Nat) (e : y=x+4^k*(48*(b*d))) : Coupled x y k b := by
  intro s hs
  have g : y=x+2^s*(b*(2^(2*k+2-s)*(12*d))) := by
    have f : 2^(2*k+2)=4^k*4 := by rw [Nat.pow_add, Nat.pow_mul]
    rw [Nat.mul_left_comm b (2^_),← Nat.mul_assoc (2^s),← Nat.pow_add,Nat.add_sub_of_le hs,f,e]
    congr 1
    rw [show 48=4*12 by decide]
    ac_rfl
  rw [g,(DeepFork.shadow _ _ _).1,(DeepFork.shadow _ _ _).2]
  exact ⟨rfl,2^(2*k+2-s)*(12*d),by ac_rfl⟩

def Good (l a b q d r k : Nat) :=
  let x := lift k (X l a)
  let y := lift k (Y l a b q)
  let w := lift k (W l a d)
  let z := SiblingHub.S w
  y=x+4^k*step l b q ∧ z=x+4^k*far l d ∧ z=y+4^k*(far l d-step l b q) ∧
  Coupled x y k b ∧ Cross x y w z ∧ Outside x y z k r ∧
  First (M l) x (2*k+2) (U l a) ∧ First (M l) y (2*k+2) (V l a b q) ∧
  First (M l) w (2*k+2) (R l a d) ∧ First (M l) z (2*(k+1)+2) (R l a d) ∧
  U l a < V l a b q ∧ V l a b q < R l a d

theorem liftAll (l a b q d r : Nat) (ha : a<l) (hd : d<l)
    (pr : 0<r) (hr : r≤l) (window : 3*l ≤ r*(b*q) ∧ r*(b*q) ≤ 4*l)
    (p : Hits 8 (U l a) 5) (g : Hits 8 (V l a b q) 7) (h : Hits 8 (R l a d) 8) :
    ∀ k, Good l a b q d r k := by
  intro k
  have e := Nat.mul_le_mul_right (b*q) pr
  rw [Nat.one_mul] at e
  have pos : 0<b*q := by
    by_cases t : b*q=0
    · rw [t,Nat.mul_zero] at window;omega
    · omega
  have hq : 0<b*q ∧ b*q<5*l := by omega
  obtain ⟨t,u,v,i,j,m,n,_,_,o,s⟩ := geometry l a b q d k ha hq hd
  exact ⟨t,u,v,coupled _ _ _ _ q t,cross _ _ _ _ _ _ ha hq hd p g h,
    phase _ _ _ _ _ _ _ ha hq hd pr hr window,i,j,m,n,o,s⟩

theorem lower (P Q K r b : Nat) (pr : 0<r) (pb : 0<b)
    (x : Margin 5 P) (y : Margin 7 Q) (z : Margin 8 K) :
    ∃ J, ∀ m≥J, let n := b*m; let l := r*n
      ∃ q<m, ∃ d<n, ∃ f : Nat → Nat, n ≤ (P*Q*K)*bill f n ∧
        ∀ a<n, f a≤1 ∧ (f a=1 → ∀ k, Good l a b (3*m+q) d r k) := by
  obtain ⟨J,g⟩ := selectEvery P Q K r b pr pb x y z
  refine ⟨J+1,?_⟩
  intro m mh
  let n := b*m
  let l := r*n
  obtain ⟨q,hq,d,hd,e⟩ := g m (by omega)
  refine ⟨q,hq,d,hd,fun a => A l a*(B l b m a q*C l a d),e,?_⟩
  intro a ha
  have p := flagSpec 5 (U l a)
  have t := flagSpec 7 (V l a b (3*m+q))
  have u := flagSpec 8 (R l a d)
  change a<n at ha
  change d<n at hd
  have w : n≤l := by unfold l;simpa using Nat.mul_le_mul_right n pr
  have s : r≤l := by
    have pn : 0<n := Nat.mul_pos pb (by omega)
    unfold l;simpa using Nat.mul_le_mul_left r pn
  have bq : b*q<n := Nat.mul_lt_mul_of_pos_left hq pb
  have v : 3*l ≤ r*(b*(3*m+q)) ∧ r*(b*(3*m+q))≤4*l := by
    have v := Nat.mul_le_mul_left r (Nat.le_of_lt bq)
    rw [Nat.mul_add b, Nat.mul_left_comm b 3,Nat.mul_add r,Nat.mul_left_comm r 3]
    change 3*l ≤ 3*l+r*(b*q) ∧ 3*l+r*(b*q)≤4*l
    change r*(b*q)≤l at v
    omega
  unfold A B C
  have r1 := Nat.mul_le_mul t.1 u.1
  have r2 := Nat.mul_le_mul p.1 r1
  refine ⟨r2,?_⟩
  intro ht
  dsimp only at ht
  apply liftAll l a b (3*m+q) d r (by omega) (by omega) pr s v
  · apply p.2.mp
    by_cases h : flag 5 (U l a)=0
    · rw [h,Nat.zero_mul] at ht;omega
    omega
  · apply t.2.mp
    by_cases h : flag 7 (V l a b (3*m+q))=0
    · rw [h,Nat.zero_mul,Nat.mul_zero] at ht;omega
    omega
  · apply u.2.mp
    by_cases h : flag 8 (R l a d)=0
    · rw [h,Nat.mul_zero,Nat.mul_zero] at ht;omega
    omega
#print axioms lower
end DeepTriple
