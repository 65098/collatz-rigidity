import HubVariance
namespace TwoShifts
open LandingSpread SiblingHub PhaseFork CrossScale Clock24 OddCharge

def X (m a : Nat) := 192*m+48*a+43
def W (m a : Nat) := 192*m+12*a+13
def D (m : Nat) := 3*(192*m)+10

theorem spine (m a : Nat) :
    8*(run (X m a) 3+5)=9*(X m a+5) ∧ odds (X m a) 3=2 ∧
    run (X m a) 3%2=1 := by
  let f := 288*m+72*a+65
  let g := 432*m+108*a+98
  have h : T (X m a)=f := by unfold T X f;split <;> omega
  have i : T f=g := by unfold T f g;split <;> omega
  have j : T g=216*m+54*a+49 := by unfold T g;split <;> omega
  simp only [odds,run,h,i,j]
  unfold f g X
  omega

theorem design (m a r : Nat) (pr : 0<r) (pn : 48*r≤192*m) (ha : a<3*m) :
    let x := X m a
    let y := x+Gap (192*m) r
    let w := W m a
    let z := S w
    192*m≤x ∧ x<y ∧ y<384*m ∧ 192*m≤w ∧ w<384*m ∧
    x%2=1 ∧ y%2=1 ∧ w%2=1 ∧ x%3=1 ∧ y%3=1 ∧ w%3=1 ∧ z%3=2 ∧
    z=x+D m ∧ z=y+(D m-Gap (192*m) r) ∧
    D m%3=1 ∧ (D m-Gap (192*m) r)%3=1 ∧
    2*(192*m)≤D m-Gap (192*m) r ∧
    hub x w=z ∧ hub y w=z := by
  have ⟨p,q,_,_,b⟩ := spacing _ _ pr pn
  dsimp only
  have h : hub (X m a) (W m a)=S (W m a) := by
    unfold hub;rw [if_pos (by unfold S W X;omega)]
  have g : hub (X m a+Gap (192*m) r) (W m a)=S (W m a) := by
    unfold hub;rw [if_pos (by unfold S W X;omega)]
  rw [h,g]
  unfold S D X W
  omega

def Inside (i j : Nat → Nat) (x d r u v M H : Nat) :=
  Prefix x (i x) M H ∧ ∃ k l, Edge x (i x) k (x+d) (j (x+d)) l r u v

theorem two (i j : Nat → Nat) (m a r u v M H : Nat)
    (pr : 0<r) (pn : 48*r≤192*m) (ha : a<3*m) (pu : 0<u) (pv : 0<v)
    (cap : (128*r+1)*H ≤ 3*M+4)
    (e : Inside i j (X m a) (D m) r u v M H)
    (f : Inside i j (X m a+Gap (192*m) r) (D m-Gap (192*m) r) r u v M H) :
    False := by
  obtain ⟨b,c,d,_,_,_,_,ow,_,_,_,_,k,l,_,_,_,h,g⟩ := design m a r pr pn ha
  unfold Inside at e f
  rw [← k,← h] at e
  rw [← l,← g] at f
  exact exclude i j (192*m) (W m a) r u v M H _ ow pu pv pr pn cap b (by omega) e f

theorem half (i j : Nat → Nat) (m r M H : Nat) (u v f g : Nat → Nat)
    (pr : 0<r) (pn : 48*r≤192*m) (cap : (128*r+1)*H ≤ 3*M+4)
    (cert : ∀ a<3*m, 0<u a ∧ 0<v a ∧ f a ≤ 1 ∧ g a ≤ 1 ∧
      (f a=1 → Inside i j (X m a) (D m) r (u a) (v a) M H) ∧
      (g a=1 → Inside i j (X m a+Gap (192*m) r) (D m-Gap (192*m) r) r (u a) (v a) M H)) :
    bill f (3*m)+bill g (3*m)≤3*m := by
  have p : ∀ n≤3*m, bill f n+bill g n≤n := by
    intro n
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      intro h
      obtain ⟨s,t,b,c,e,d⟩ := cert n h
      have z : f n+g n≤1 := by
        by_cases w : f n+g n≤1
        · exact w
        exact False.elim (two i j m n r _ _ _ _ pr pn h s t cap (e (by omega)) (d (by omega)))
      have := ih (by omega)
      rw [bill,bill];omega
  exact p _ (by omega)
#print axioms spine
#print axioms design
#print axioms half
end TwoShifts
