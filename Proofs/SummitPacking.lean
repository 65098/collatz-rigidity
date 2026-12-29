import SummitGap
import FloorUnion

namespace SummitPacking
open CrossScale Clock24 WordCover OddCharge

/-- A later summit is separated even if it is lower, or has the same exponent. -/
theorem distance {a i j n m : Nat} (l : i<j)
    (e : run a i=3^n-1) (f : run a j=3^m-1) : 3*n<4*(j-i) := by
  have w : run (3^n-1) (j-i)=3^m-1 := by
    rw [← e,← shifted,Nat.add_sub_of_le (by omega),f]
  obtain ⟨p,h,_,q,_,_,s⟩ := SummitGap.gap (by omega) w
  have v : 2^(3*n)<2^((j-i+h)*2) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2^3≤3^2) n)
    rw [← Nat.pow_mul,Nat.mul_comm 2,Nat.pow_mul]
    exact Nat.pow_lt_pow_left s (by decide)
  have := SummitGap.exp (by decide) v
  omega

theorem window {a D L i j n m : Nat} (h : 2*D≤n) (g : 2*D≤m)
    (u : L≤i) (v : i≤L+D) (w : L≤j) (r : j≤L+D)
    (e : run a i=3^n-1) (f : run a j=3^m-1) : i=j ∧ n=m := by
  have t : i=j := by
    rcases Nat.lt_trichotomy i j with l|l|l
    · have := distance l e f; omega
    · exact l
    · have := distance l f e; omega
  subst j
  have p : 0<3^n := Nat.pow_pos (by decide)
  have q : 0<3^m := Nat.pow_pos (by decide)
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy n m with l|l|l
  · have b := Nat.pow_le_pow_right (by decide : 0<3) l
    rw [Nat.pow_succ] at b;omega
  · exact l
  · have b := Nat.pow_le_pow_right (by decide : 0<3) l
    rw [Nat.pow_succ] at b;omega

theorem bucket {a D i j n m : Nat} (h : 2*D≤n) (g : 2*D≤m)
    (e : run a i=3^n-1) (f : run a j=3^m-1)
    (b : i/(D+1)=j/(D+1)) : i=j ∧ n=m := by
  have l := Nat.mod_add_div i (D+1)
  have r := Nat.mod_add_div j (D+1)
  rw [b] at l
  have u := Nat.mod_lt i (by omega : 0<D+1)
  have v := Nat.mod_lt j (by omega : 0<D+1)
  exact window (L:=(D+1)*(j/(D+1))) h g (by omega) (by omega) (by omega) (by omega) e f

theorem count (a D T : Nat) :
    bill (fun t => bit (∃ n, 2*D≤n ∧ run a t=3^n-1)) (T+1) ≤ T/(D+1)+1 := by
  apply FloorUnion.cover _ (fun b t => t/(D+1)=b ∧ ∃ n, 2*D≤n ∧ run a t=3^n-1)
  · intro i l h
    refine ⟨i/(D+1),?_,rfl,h⟩
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<D+1)).mpr
    rw [Nat.succ_mul,Nat.mul_comm]
    have := Nat.mod_add_div T (D+1)
    have := Nat.mod_lt T (by omega : 0<D+1)
    omega
  · rintro _ _ i _ j _ ⟨u,n,h,e⟩ ⟨v,m,g,f⟩
    exact (bucket h g e f (u.trans v.symm)).1

theorem unique {a D n m i j : Nat} (hn : 2*D≤n) (hm : 2*D≤m)
    (p : run a i=3^n-1) (q : run a j=3^m-1) (e : i/(D+1)=j/(D+1)) : n=m :=
  (bucket hn hm p q e).2

end SummitPacking
