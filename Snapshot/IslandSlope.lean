-- Lean 4.19 / 4.30-rc2. No dependence on the modulus in the multiplicity.
import OrbitBirth
namespace IslandSlope
open OrbitBirth PrimitiveRoots Classical FloorUnion

def Fits (E p x y : Nat) := p*x≤9*y+p*E ∧ 9*y≤p*(x+E)
def Link (L E : Nat) (P : Nat → Nat) (y x : Nat) := ∃ i<L, Fits E (P i) x y

theorem lift {d r b p k E : Nat} (h : Fits E p b r) :
    Fits E p (9*d*k+b) (p*d*k+r) := by
  unfold Fits at *
  rw [Nat.mul_add p,Nat.mul_add 9,show p*(9*d*k)=9*(p*d*k) by ac_rfl,
      Nat.add_assoc (9*d*k),Nat.mul_add p (9*d*k),show p*(9*d*k)=9*(p*d*k) by ac_rfl]
  omega

theorem interval {p E x y z : Nat} (pos : 0<p) (f : Fits E p x y) (g : Fits E p z y) :
    x≤z+2*E := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add,Nat.mul_left_comm p 2]
  have a := f.1
  have b := g.2
  rw [Nat.mul_add] at b
  omega

theorem budget {L E : Nat} {P : Nat → Nat} (pos : ∀ i<L, 0<P i) (y A : Nat) :
    tally (Link L E P y) A≤L*(2*E+1) := by
  apply cover _ (fun j x => ∃ i<L, Fits E (P i) x y ∧ j=i*(2*E+1)+x%(2*E+1))
  · rintro x _ ⟨i,l,f⟩
    have h := Nat.mul_le_mul_right (2*E+1) l
    rw [Nat.succ_mul] at h
    have := Nat.mod_lt x (by omega : 0<2*E+1)
    exact ⟨_,by show i*(2*E+1)+x%(2*E+1)<_;omega,i,l,f,rfl⟩
  rintro j _ x _ z _ ⟨i,l,f,a⟩ ⟨u,m,g,b⟩
  have w : 0<2*E+1 := by omega
  have d := Nat.mod_lt x w
  have e := Nat.mod_lt z w
  have t : i=u := by
    rcases Nat.lt_trichotomy i u with h|h|h
    · have q := Nat.mul_le_mul_right (2*E+1) h
      rw [Nat.succ_mul] at q;omega
    · exact h
    have q := Nat.mul_le_mul_right (2*E+1) h
    rw [Nat.succ_mul] at q;omega
  subst u
  have t1 := interval (pos i l) f g
  have t2 := interval (pos i l) g f
  have xq := Nat.mod_add_div x (2*E+1)
  have zq := Nat.mod_add_div z (2*E+1)
  rcases Nat.lt_trichotomy (x/(2*E+1)) (z/(2*E+1)) with h|h|h
  · have q := Nat.mul_le_mul_left (2*E+1) h
    rw [Nat.mul_succ] at q;omega
  · rw [h] at xq;omega
  have q := Nat.mul_le_mul_left (2*E+1) h
  rw [Nat.mul_succ] at q;omega

theorem bound {L E b N : Nat} {P : Nat → Nat} {Q : Nat → Prop}
    (pos : ∀ i<L, 0<P i ∧ P i≤2^b) (large : E≤N)
    (route : ∀ x, 16*N≤x → x<32*N → Island x → ∃ y, Q y ∧ Link L E P y x) :
    islands (16*N) ≤ L*(2*E+1)*tally (fun y => N≤y ∧ Q y) (4*(2^b*N)) := by
  apply sumCover _ _ (Link L E P)
  · intro x l h
    obtain ⟨y,v,i,m,f⟩ := route x h.1 (by omega) h.2
    obtain ⟨p,t⟩ := pos i m
    have r := Nat.mul_le_mul_left (P i) (show E+9*N≤x by have := h.1;omega)
    rw [Nat.mul_add] at r
    have w := Nat.le_mul_of_pos_left (9*N) p
    have a := Nat.mul_le_mul t (show x+E≤33*N by omega)
    rw [Nat.mul_left_comm (2^b) 33] at a
    unfold Fits at f
    exact ⟨y,by omega,⟨by omega,v⟩,i,m,f⟩
  exact fun y _ _ => budget (fun i l => (pos i l).1) _ _
#print axioms bound
end IslandSlope
