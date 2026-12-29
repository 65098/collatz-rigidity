import JointWindow
namespace SiblingHub
open PhaseFork CrossScale Clock24 ChargeLanding OddCharge LandingSpread

def S (w : Nat) := 4*w+1
theorem sibling (w : Nat) (p : w%2=1) :
    run (S w) 3 = run w 1 ∧ odds (S w) 3 = odds w 1 := by
  have a : T (S w) = 4*T w := by unfold T S;split <;> split <;> omega
  have b : T (4*T w)=2*T w := by unfold T at *;split <;> split <;> omega
  have c : T (2*T w)=T w := by unfold T at *;split <;> split <;> omega
  simp only [run,odds,a,b,c]
  constructor;trivial;unfold S;omega

def Bridge (w z d : Nat) :=
  run z (d+1) = run w 1 ∧ odds z (d+1) = odds w 1

theorem step (w z d : Nat) (p : z%2=1) (g : Bridge w z d) : Bridge w (S z) (d+2) := by
  have ⟨a,b⟩ := sibling z p
  unfold Bridge
  rw [show d+2+1=3+d by omega,shifted,splitOdds,a,b,← shifted,← splitOdds,Nat.add_comm 1 d]
  exact g

def hub (x w : Nat) :=
  if (S w)%3 ≠ 0 ∧ (S w)%3 ≠ x%3 then S w
  else if (S (S w))%3 ≠ 0 ∧ (S (S w))%3 ≠ x%3 then S (S w)
  else S (S (S w))

theorem valid (x w : Nat) (ow : w%2=1) :
    4*w+1 ≤ hub x w ∧ hub x w ≤ 64*w+21 ∧ hub x w%2=1 ∧ hub x w%3 ≠ 0 ∧
    hub x w%3 ≠ x%3 ∧ ∃ d, (d=2 ∨ d=4 ∨ d=6) ∧ Bridge w (hub x w) d := by
  have a : Bridge w (S w) 2 := sibling w ow
  have b := step _ _ _ (by unfold S;omega) a
  have c := step _ _ _ (by unfold S;omega) b
  unfold hub
  split
  · refine ⟨?_,?_,?_,?_,?_,2,by decide,a⟩ <;> unfold S at * <;> omega
  split
  · refine ⟨?_,?_,?_,?_,?_,4,by decide,b⟩ <;> unfold S at * <;> omega
  · refine ⟨?_,?_,?_,?_,?_,6,by decide,c⟩ <;> unfold S at * <;> omega

theorem weight (w z d i : Nat) (h : Bridge w z d) :
    run z (d+1+i) = run w (1+i) ∧ odds z (d+1+i) = odds w (1+i) ∧
    top z (d+1+i) = 2^d * top w (1+i) := by
  unfold top
  rw [shifted,shifted w,splitOdds,splitOdds w,h.1,h.2,
      show d+1+i=d+(1+i) by omega,Nat.pow_add 2 d,Nat.mul_assoc]
  exact ⟨rfl,rfl,rfl⟩

def Gap (N r : Nat) := 6*((N+48*r-1)/(48*r))

theorem spacing (N r : Nat) (pr : 0<r) (pn : 48*r≤N) :
    0<Gap N r ∧ Gap N r%6=0 ∧ N≤8*r*Gap N r ∧ 4*r*Gap N r≤N ∧ 4*Gap N r≤N := by
  let k := (N+48*r-1)/(48*r)
  have a : k*(48*r) ≤ N+48*r-1 := Nat.div_mul_le_self _ _
  have b : N+48*r-1 < (k+1)*(48*r) := by
    have m := Nat.mod_add_div (N+48*r-1) (48*r)
    have n := Nat.mod_lt (N+48*r-1) (show 0<48*r by omega)
    rw [Nat.mul_comm (48*r)] at m
    change (N+48*r-1)%(48*r)+k*(48*r) = _ at m
    rw [Nat.add_mul k 1,Nat.one_mul];omega
  rw [Nat.add_mul k 1,Nat.one_mul] at b
  have e : 8*r*Gap N r = k*(48*r) := by
    change 8*r*(6*k)=_
    rw [Nat.mul_left_comm (8*r),← Nat.mul_assoc 6 (8*r),← Nat.mul_assoc 6 8,Nat.mul_comm _ k]
  have f : 2*(4*r*Gap N r) = 8*r*Gap N r := by rw [← Nat.mul_assoc,← Nat.mul_assoc]
  have g := Nat.mul_le_mul_right (Gap N r) pr
  rw [Nat.one_mul] at g
  have u : Gap N r%6=0 := by unfold Gap;omega
  have t : 0<Gap N r := by
    by_cases h : 0<Gap N r
    · exact h
    rw [show Gap N r=0 by omega,Nat.mul_zero] at e
    omega
  rw [Nat.mul_assoc 4] at f
  rw [Nat.mul_assoc 4]
  omega

def Hit (i j : Nat → Nat) (w r u v M H x : Nat) :=
  Prefix x (i x) M H ∧ ∃ k l, Edge x (i x) k (hub x w) (j (hub x w)) l r u v

theorem exclude (i j : Nat → Nat) (N w r u v M H x : Nat)
    (ow : w%2=1) (pu : 0<u) (pv : 0<v) (pr : 0<r) (pn : 48*r≤N)
    (cap : (128*r+1)*H ≤ 3*M+4) (low : N≤x) (high : x<2*N)
    (a : Hit i j w r u v M H x) (b : Hit i j w r u v M H (x+Gap N r)) : False := by
  obtain ⟨_,g,p,q,_⟩ := spacing N r pr pn
  have e : hub (x+Gap N r) w = hub x w := by
    unfold hub;rw [show (x+Gap N r)%3=x%3 by omega]
  obtain ⟨cx,k,m,ex⟩ := a
  obtain ⟨cy,l,n,ey⟩ := b
  rw [e] at ey
  have t := (valid x w ow).1
  apply jointFork x (x+Gap N r) (hub x w) _ _ _ _ _ _ _ r u v M H
    (by omega) (by omega) pu pv pr (by omega) _ _ cx cy cap ex ey
  · rw [Nat.add_sub_cancel_left,show 16*r=2*(8*r) by omega,Nat.mul_assoc];omega
  · rw [Nat.add_sub_cancel_left];omega
#print axioms weight
#print axioms valid
#print axioms exclude
end SiblingHub

namespace SiblingHub
open OddCharge
theorem block (f : Nat → Nat) (n t : Nat) :
    bill f (t+n) = bill f t + bill (fun i => f (i+t)) n := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [← Nat.add_assoc,bill,ih,bill,Nat.add_assoc,Nat.add_comm t n]

theorem pack (f : Nat → Nat) (n t : Nat) (p : 4*t≤n)
    (one : ∀ i<n, f i ≤ 1)
    (pair : ∀ i, i+t<n → f i+f (i+t)≤1) : 8*bill f n ≤ 5*n := by
  have s : ∀ m ≤ n, bill f m ≤ m := by
    intro m
    induction m with
    | zero => simp [bill]
    | succ m ih =>
      intro h
      rw [bill]
      exact Nat.add_le_add (ih (by omega)) (one m h)
  have h : ∀ m, t+m ≤ n → bill f m + bill (fun i => f (i+t)) m ≤ m := by
    intro m
    induction m with
    | zero => simp [bill]
    | succ m ih =>
      intro g
      rw [bill,bill]
      have := pair m (by omega)
      have := ih (by omega)
      omega
  have a := block f (n-t) t
  have b := block f t (n-t)
  rw [show t+(n-t)=n by omega] at a
  rw [show n-t+t=n by omega] at b
  have c := h (n-t) (by omega)
  have d := s t (by omega)
  have e : ∀ m≤t, bill (fun i => f (i+(n-t))) m ≤ m := by
    intro m
    induction m with
    | zero => simp [bill]
    | succ m ih =>
      intro g
      rw [bill]
      exact Nat.add_le_add (ih (by omega)) (one _ (by omega))
  have := e t (by omega)
  omega

theorem fiveEighths (i j : Nat → Nat) (n w r u v M H : Nat)
    (ow : w%2=1) (pu : 0<u) (pv : 0<v) (pr : 0<r) (pn : 48*r≤2*n)
    (cap : (128*r+1)*H ≤ 3*M+4) (f : Nat → Nat)
    (cert : ∀ a<n, f a ≤ 1 ∧ (f a=1 → Hit i j w r u v M H (2*n+2*a+1))) :
    8*bill f n ≤ 5*n := by
  have ⟨_,p,_,_,g⟩ := spacing _ _ pr pn
  apply pack f n (Gap (2*n) r / 2) (by omega) (fun a ha => (cert a ha).1)
  intro a ha
  obtain ⟨c,d⟩ := cert a (by omega)
  obtain ⟨e,h⟩ := cert _ ha
  by_cases k : f a + f (a+Gap (2*n) r/2) ≤ 1
  · exact k
  have l := h (by omega)
  rw [show 2*n+2*(a+Gap (2*n) r/2)+1=2*n+2*a+1+Gap (2*n) r by omega] at l
  exact False.elim (exclude i j (2*n) w r u v M H _ ow pu pv pr pn cap
    (by omega) (by omega) (d (by omega)) l)
#print axioms fiveEighths
end SiblingHub
