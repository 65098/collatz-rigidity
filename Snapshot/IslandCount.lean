-- Lean 4.19 / 4.30-rc2. Push the full mass to a seventeen-shell window.
import IslandCert
namespace IslandCount
open OrbitBirth IslandRules PrimitiveRoots FloorUnion Classical

theorem move {x : Nat} (p : Island x) : Reach (x/288) := by
  have z : 288*(x/288)+x%288=x := by omega
  by_cases w : x%288%8=4 ∨ x%288%32=5
  · exact IslandCert.rows _ _ (by omega) w (by rwa [z])
  exact ⟨288,x%288,by decide,by omega,by rw [z];exact ⟨p,by omega,by omega⟩⟩

def Rel (y x : Nat) := ∃ a, 0<a ∧ a≤32768 ∧ y/a=x/288

theorem transport (N : Nat) :
    islands (512*N) ≤ (32768*288) * tally (fun y => N≤y ∧ Clean y) (131072*N) := by
  apply sumCover _ _ Rel
  · intro x l p
    obtain ⟨a,b,u,v,t⟩ := move p.2
    have w := p.1
    have j : N≤x/288 := by omega
    have e : x/288+1≤4*N := by omega
    have lo := Nat.le_trans j (Nat.le_mul_of_pos_left (x/288) (by omega : 0<a))
    have hi := Nat.mul_le_mul u e
    rw [Nat.mul_succ] at hi
    have f : (a*(x/288)+b)/a=x/288 := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0<a),Nat.div_eq_of_lt v,Nat.zero_add]
    exact ⟨_,by show a*(x/288)+b<131072*N;omega,⟨by omega,t⟩,a,by omega,u,f⟩
  intro y _ _
  apply cover _ (fun j x => ∃ a, 0<a ∧ a≤32768 ∧ y/a=x/288 ∧ j=(a-1)*288+x%288)
  · rintro x _ ⟨a,p,q,e⟩
    exact ⟨_,by show (a-1)*288+x%288<32768*288;omega,a,p,q,e,rfl⟩
  rintro j _ x _ z _ ⟨a,p,q,e,w⟩ ⟨b,u,v,g,h⟩
  have : a=b := by omega
  subst b
  omega

theorem bound (h : Nat) :
    islands (2^(h+9)) ≤ (32768*288)*tally (fun y => 2^h≤y ∧ Clean y) (2^(h+17)) := by
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (2^h) (2^9),Nat.mul_comm (2^h) (2^17)]
  exact transport _
#print axioms bound
end IslandCount
