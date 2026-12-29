-- Lean 4.30.0-rc2. Arithmetic rigidity of an approximate equality of slope quotients.
import AdjacentRectangle
import ForestCoreGap
import GuardLinkScale
namespace GuardLinkRigid
theorem one {a b c d X W : ℕ} (o : a≤c) (h : 3^(c-a)*W<X)
    (r : 3^a*2^b*X≤3^c*2^d*(X+W)) (s : 3^c*2^d*X≤3^a*2^b*(X+W)) :
    a=c ∧ b=d := by
  let m := min b d
  let P := 2^(b-m)
  let Q := 3^(c-a)*2^(d-m)
  have l : 3^a*2^b=3^a*2^m*P := by
    unfold P;rw [mul_assoc,← pow_add,Nat.add_sub_of_le (min_le_left b d)]
  have t : 3^c*2^d=3^a*2^m*Q := by
    unfold Q;rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.add_sub_of_le o,
      Nat.add_sub_of_le (min_le_right b d)]
  rw [l,t,mul_assoc,mul_assoc (3^a*2^m)] at r s
  have u := Nat.le_of_mul_le_mul_left r (by positivity : 0<3^a*2^m)
  have v := Nat.le_of_mul_le_mul_left s (by positivity : 0<3^a*2^m)
  have z : P=Q := by
    rcases le_total d b with k|k
    · have p : Q*W<X := by simpa [Q,m,min_eq_right k] using h
      exact AdjacentRectangle.rational p u v
    have p : P*W<X := by
      simp [P,m,min_eq_left k]
      exact (Nat.le_mul_of_pos_left W (by positivity : 0<3^(c-a))).trans_lt h
    exact (AdjacentRectangle.rational p v u).symm
  rcases le_total d b with k|k
  · have q : 2^(b-d)=3^(c-a) := by simpa [P,Q,m,min_eq_right k] using z
    have p : b=d := by
      by_contra r
      have y : 3^(c-a)%2=1 := by rw [Nat.pow_mod];simp
      rw [← q,show b-d=b-d-1+1 by omega,pow_succ,Nat.mul_mod_left] at y
      contradiction
    rw [p,Nat.sub_self,pow_zero] at q
    have := Nat.pow_right_injective (by decide : 1<3) (show 3^0=3^(c-a) from q)
    omega
  have q : 1=3^(c-a)*2^(d-b) := by simpa [P,Q,m,min_eq_left k] using z
  have p := Nat.eq_one_of_dvd_one (show 3^(c-a)∣1 from ⟨_,q⟩)
  rw [p,one_mul] at q
  have := Nat.pow_right_injective (by decide : 1<3) (show 3^(c-a)=3^0 from p)
  have := Nat.pow_right_injective (by decide : 1<2) (show 2^0=2^(d-b) from q)
  omega
theorem rigid {a b c d x y : ℕ}
    (h : 8*3^(a-c+(c-a))+1<x) (k : 8*3^(a-c+(c-a))+1<y)
    (r : 3^a*2^b*((x-1)*(y-1))≤3^c*2^d*((x+1)*(y+1)))
    (s : 3^c*2^d*((x-1)*(y-1))≤3^a*2^b*((x+1)*(y+1))) :
    a=c ∧ b=d := by
  let W := 2*(x+y)
  have p : x-1+1=x := by omega
  have t : y-1+1=y := by omega
  have e : (x+1)*(y+1)=(x-1)*(y-1)+W := by
    unfold W
    generalize x-1=X at *
    generalize y-1=Y at *
    subst x;subst y;ring
  have z : 3^(a-c+(c-a))*W<(x-1)*(y-1) := by
    have f : 1<x := by omega
    have g : 1<y := by omega
    let M := 3^(a-c+(c-a))
    have u : 8*M+1≤x-1 := by unfold M;omega
    have v : 8*M+1≤y-1 := by unfold M;omega
    unfold W
    change M* _<_
    linarith only [Nat.mul_le_mul_right (y-1) u,Nat.mul_le_mul_right (x-1) v,
      Nat.mul_le_mul_left M (show x≤2*(x-1) by omega),
      Nat.mul_le_mul_left M (show y≤2*(y-1) by omega),show 0<x-1 by omega,show 0<y-1 by omega]
  rw [e] at r s
  rcases le_total a c with u|u
  · rw [Nat.sub_eq_zero_of_le u,zero_add] at z
    exact one u z r s
  rw [Nat.sub_eq_zero_of_le u,add_zero] at z
  obtain ⟨v,w⟩ := one u z s r
  exact ⟨v.symm,w.symm⟩
#print axioms rigid
end GuardLinkRigid
