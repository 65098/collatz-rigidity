-- Lean 4.19.0, core InverseExit and Proofs.ReverseExact.
import InverseExit
import Proofs.ReverseExact
namespace MobileSuffix
open CrossScale Clock24 FloorVisits InverseExit ChargeLanding FloorRoot

-- First crossing of a dyadic threshold from above; z is its landing.
def Cut (y j z t : Nat) := 2^j<y ∧ Landing (2^j) y z t

theorem band {y j z t : Nat} (p : Cut y j z t) : z≤2^j ∧ 2^j<2*z := by
  refine ⟨p.2.2.1,?_⟩
  cases t with
  | zero => have := p.2.1;rw [run] at this;have := p.1;omega
  | succ t =>
    have a := p.2.2.2 t (by omega)
    have b := p.2.1
    rw [run] at b
    unfold T at b
    split at b <;> omega

theorem power {x y i j : Nat} (p : run y i=x)
    (t : i≤j) (e : odds y i=odds y j) : x=2^(j-i)*run y j := by
  have w : ∀ n, odds y i=odds y (i+n) → x=2^n*run y (i+n) := by
    intro n
    induction n with
    | zero => simp [p]
    | succ n ih =>
      intro h
      have l := splitOdds y i n
      rw [← Nat.add_assoc,odds] at h
      have m := ih (by omega)
      have k : 2*run y (i+n+1)=run y (i+n) := by
        rw [run];unfold T;split <;> omega
      rw [← Nat.add_assoc,Nat.pow_succ,Nat.mul_assoc,k]
      exact m
  have r := w (j-i)
  rw [Nat.add_sub_of_le t] at r
  exact r e

theorem distance {y j k z v i t : Nat} (p : Cut y j z i) (q : Cut y k v t)
    (s : k≤j) (e : odds y i=odds y t) :
    i≤t ∧ t-i=j-k ∧ z=2^(j-k)*v := by
  have h : i≤t := by
    apply Nat.le_of_not_gt
    intro u
    have a := p.2.2.2 t u
    rw [q.2.1] at a
    exact Nat.not_le_of_gt a (Nat.le_trans q.2.2.1 (Nat.pow_le_pow_right (by decide) s))
  have r := power p.2.1 h e
  rw [q.2.1] at r
  obtain ⟨b,c⟩ := band p
  obtain ⟨f,g⟩ := band q
  have a := Nat.mul_le_mul_left (2^(t-i)) f
  rw [← r,← Nat.pow_add] at a
  have u := Nat.mul_lt_mul_of_pos_left g (Nat.pow_pos (by decide : 0<2) (n:=t-i))
  rw [← Nat.pow_add,Nat.mul_left_comm,← r] at u
  have m : t-i+k=j := by
    rcases Nat.lt_trichotomy (t-i+k) j with l|l|l
    · have w := Nat.pow_le_pow_right (by decide : 0<2) (show t-i+k+1≤j by omega)
      rw [Nat.pow_succ] at w;omega
    · exact l
    · have w := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤t-i+k by omega)
      rw [Nat.pow_succ] at w;omega
  have l : t-i=j-k := by omega
  exact ⟨h,l,by rwa [← l]⟩

theorem exitDistance {y j k z v i t L A K a b : Nat}
    (p : Cut y j z i) (q : Cut y k v t) (s : k≤j) (l : L<z) (r : L<v)
    (f : Bill L A K z a) (g : Bill L A K v b) :
    z=2^(j-k)*v ∧ a=b ∧ t-i=j-k := by
  have c : Landing z y z i := ⟨p.2.1,Nat.le_refl _,fun u h =>
    Nat.lt_of_le_of_lt (band p).1 (p.2.2.2 u h)⟩
  have d : Landing v y v t := ⟨q.2.1,Nat.le_refl _,fun u h =>
    Nat.lt_of_le_of_lt (band q).1 (q.2.2.2 u h)⟩
  have h := billUnique (InverseExit.lift l c f) (InverseExit.lift r d g)
  have e := distance p q s (Nat.add_right_cancel h.1)
  exact ⟨e.2.2,h.2,e.2.1⟩

def RootCut (y a K j z i : Nat) := Cut y j z i ∧ a<z ∧
  ∃ n, Landing a z a n ∧ odds z n=K

theorem joinRoot {y a K j z i : Nat} (p : RootCut y a K j z i) :
    ∃ t, Landing a y a t ∧ odds y t=odds y i+K := by
  obtain ⟨p,g,n,l,r⟩ := p
  refine ⟨i+n,⟨by rw [shifted,p.2.1,l.1],Nat.le_refl _,?_⟩,by rw [splitOdds,p.2.1,r]⟩
  intro u h
  by_cases w : u<i
  · exact Nat.lt_trans g (Nat.lt_of_le_of_lt p.2.2.1 (p.2.2.2 u w))
  · have v := l.2.2 (u-i) (by omega)
    rwa [← p.2.1,← shifted,Nat.add_sub_of_le (by omega)] at v

theorem rootDistance {y a K j k z v i t : Nat}
    (p : RootCut y a K j z i) (q : RootCut y a K k v t) (s : k≤j) :
    i≤t ∧ t-i=j-k ∧ z=2^(j-k)*v := by
  obtain ⟨m,w,h⟩ := joinRoot p
  obtain ⟨n,r,e⟩ := joinRoot q
  have g := (lowUnique w r).1
  subst n
  exact distance p.1 q.1 s (by omega)

theorem suffix {a z n K : Nat} (m : Minimum a) (u : z%3≠0)
    (h : Landing a z a n) (k : odds z n=K) (j : Nat) (l : j≤n) :
    3^K ≤ 3^odds z j * 2^(n-j) := by
  rw [← k]
  exact ReverseSieve.suffix m u h.1 j l

open OddCharge WordCover Classical
theorem multiplicity (y a K L H : Nat) :
    bill (fun j => bit (∃ z i, RootCut y a K j z i ∧ ¬2^H ∣ z)) L ≤ H := by
  let P := fun j => ∃ z i, RootCut y a K j z i ∧ ¬2^H ∣ z
  by_cases w : ∃ j, P j
  · obtain ⟨k,⟨v,t,q,_⟩,e⟩ := FloorUnion.least w
    apply FloorUnion.cover _ (fun r j => j=k+r)
    · intro j _ p
      have h := e j p
      obtain ⟨z,i,r,g⟩ := p
      have s := (rootDistance r q h).2.2
      have l : j-k<H := by
        apply Nat.lt_of_not_ge
        intro b
        apply g
        rw [s]
        obtain ⟨c,u⟩ := Nat.pow_dvd_pow 2 b
        exact ⟨c*v,by rw [u,Nat.mul_assoc]⟩
      exact ⟨j-k,l,by omega⟩
    · intros;omega
  · have z (j : Nat) : ¬P j := fun g => w ⟨j,g⟩
    change bill (fun j => bit (P j)) L ≤ H
    simp only [bit,if_neg (z _),Competition.empty,Nat.zero_le]
#print axioms exitDistance
#print axioms suffix
#print axioms multiplicity
end MobileSuffix
