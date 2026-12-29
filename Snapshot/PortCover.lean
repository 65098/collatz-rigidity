-- Lean 4.19.0 / 4.30.0-rc2. No unit assumption on the original source.
import LastOdd
namespace PortCover
open LastOdd CrossScale Clock24 FloorRoot PrimitiveRoots FloorUnion WordCover OddCharge Classical

def Single (a i j x : Nat) :=
  ∃ b, x=2^i*b ∧ b%2=1 ∧ b%3=0 ∧ 3*b+1=2*(2^j*a)

theorem all {a x n : Nat} (e : run x n=a) :
    x=2^n*a ∨ (∃ j b, At a x n j b) ∨
      ∃ i j, n=i+1+j ∧ Single a i j x := by
  rcases PrimitiveRoots.strip n x with ⟨z,r,l,b,h,o,w⟩|⟨b,h⟩
  · have u : run x (r+1)=z := by rw [run,h,PrimitiveRoots.halve,w]
    have y : z=(3*b+1)/2 := by rw [← w];simp [T,o]
    have f : run z (n-(r+1))=a := by rw [← u,← shifted,Nat.add_sub_of_le l,e]
    right
    rcases LastOdd.split (by omega) f with q|⟨j,c,p,i,v,g⟩
    · by_cases t : b%3=0
      · exact .inr ⟨r,n-(r+1),by omega,b,h,o,t,by omega⟩
      · exact .inl ⟨n-(r+1),b,⟨o,t,by omega⟩,r,by rw [h,PrimitiveRoots.halve],by omega⟩
    · exact .inl ⟨j,c,p,r+1+i,by rw [shifted,u,v],by omega⟩
  · rw [h,PrimitiveRoots.halve] at e
    exact .inl (by rw [h,e])

def Miss (a x : Nat) := Hits a x ∧ ¬∃ j b, Port a j b ∧ Hits b x

theorem count (a d : Nat) (p : 0<a) :
    tally (Miss a) (2^d) ≤ (d+2)*d := by
  let R := fun i x => x=2^i*a ∨ ∃ j<d+1, Single a i j x
  have t (m : Nat) : tally (fun _ => True) m=m := by
    unfold tally
    induction m with
    | zero => simp [bill]
    | succ m ih => rw [bill,ih];simp [bit]
  have b {r v : Nat} (l : 2^r*v<2^d) (h : 0<v) : r<d := by
    apply Nat.lt_of_not_ge
    intro e
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) e)
      (Nat.le_mul_of_pos_right _ h)) l
  conv => rhs;rhs;rw [← t d]
  apply sumCover _ _ R
  · rintro x l ⟨⟨n,e⟩,w⟩
    rcases all e with h|⟨j,c,y,i,u,r⟩|⟨i,j,_,v⟩
    · exact ⟨n,b (by rwa [← h]) p,trivial,.inl h⟩
    · exact False.elim (w ⟨j,c,y,i,u⟩)
    · obtain ⟨c,g,o,non,m⟩ := v
      have y := Nat.le_mul_of_pos_left c (Nat.pow_pos (by decide : 0<2) : 0<2^i)
      have z : j<d+1 := by
        apply Nat.lt_of_not_ge
        intro q
        have r := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) q)
          (Nat.le_mul_of_pos_right _ p)
        rw [Nat.pow_succ] at r
        omega
      exact ⟨i,b (v:=c) (by rwa [← g]) (by omega),trivial,.inr ⟨j,z,c,g,o,non,m⟩⟩
  · intro i _ _
    apply cover _ (fun j x => x=2^i*a ∧ j=d+1 ∨ j<d+1 ∧ Single a i j x)
    · intro x _ h
      rcases h with w|⟨j,l,u⟩
      · exact ⟨d+1,by omega,.inl ⟨w,rfl⟩⟩
      · exact ⟨j,by omega,.inr ⟨l,u⟩⟩
    · intro j _ x _ y _ h g
      rcases h with ⟨e,f⟩|⟨u,c,b,_,_,v⟩ <;>
        rcases g with ⟨k,l⟩|⟨z,r,s,_,_,w⟩ <;> try omega
      rw [b,s,show c=r by omega]
#print axioms all
#print axioms count
end PortCover
