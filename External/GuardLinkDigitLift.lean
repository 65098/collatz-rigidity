-- Lean 4.30.0-rc2. Genuine monotone inverse odd blocks with 3 to 6 steps per odd.
import ForestLotDigits
namespace GuardLinkDigitLift
open CrossScale Clock24 FloorVisits GuardLinkOrbitTail ForestGateFamily
variable {H z x t : ℕ}

theorem jump (v : z%3≠0) :
    ∃ j y : ℕ,3≤j ∧ j≤6 ∧ y%3≠0 ∧ y%2=1 ∧ 3*y+1=2^j*z := by
  have m := Nat.mod_add_div z 9
  have h : z%9=1 ∨ z%9=2 ∨ z%9=4 ∨ z%9=5 ∨ z%9=7 ∨ z%9=8 := by omega
  rcases h with h|h|h|h|h|h
  · refine ⟨4,48*(z/9)+5,by decide,by decide,?_,?_,?_⟩ <;> norm_num <;> omega
  · refine ⟨3,24*(z/9)+5,by decide,by decide,?_,?_,?_⟩ <;> norm_num <;> omega
  · refine ⟨6,192*(z/9)+85,by decide,by decide,?_,?_,?_⟩ <;> norm_num <;> omega
  · refine ⟨3,24*(z/9)+13,by decide,by decide,?_,?_,?_⟩ <;> norm_num <;> omega
  · refine ⟨4,48*(z/9)+37,by decide,by decide,?_,?_,?_⟩ <;> norm_num <;> omega
  · refine ⟨5,96*(z/9)+85,by decide,by decide,?_,?_,?_⟩ <;> norm_num <;> omega

theorem prepend (L : Landing H x z t) {y : ℕ} (p : H<y) (e : T y=x) :
    Landing H y z (1+t) ∧ odds y (1+t)=y%2+odds x t := by
  have r : run y 1=x := e
  refine ⟨⟨by rw [shifted,r,L.1],L.2.1,?_⟩,by rw [ChargeLanding.splitOdds,r];simp [odds,run]⟩
  rintro (_|j) b
  · exact p
  rw [Nat.add_comm j 1,shifted,r]
  exact L.2.2 j (by omega)

theorem evenSteps (L : Landing H x z t) (p : H<2*x) (j : ℕ) :
    Landing H (2^j*x) z (j+t) ∧ odds (2^j*x) (j+t)=odds x t := by
  induction j with
  | zero => simp [L]
  | succ j ih =>
    have h := Nat.le_mul_of_pos_left x (Nat.two_pow_pos j)
    have q := prepend ih.1 (y:=2*(2^j*x)) (by omega) (by unfold T;split <;>omega)
    rw [pow_succ',mul_assoc,show j+1+t=1+(j+t) by omega]
    exact ⟨q.1,by rw [q.2,ih.2];omega⟩

theorem lift (u : z%3≠0) (h : H<2*z) (s : z≤H) (k : ℕ) :
    ∃ x d,Landing H x z d ∧ odds x d=k ∧ x%3≠0 ∧ (0<k → x%2=1) ∧
      3*k≤d ∧ d≤6*k ∧ H<2*x := by
  induction k with
  | zero => exact ⟨z,0,⟨rfl,s,by omega⟩,rfl,u,by omega,by omega,by omega,h⟩
  | succ k ih =>
    obtain ⟨x,d,L,o,v,_,l,b,m⟩ := ih
    obtain ⟨j,y,a,c,f,g,e⟩ := jump v
    have w : 8*x≤2^j*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) a)
    have r := evenSteps L m (j-1)
    have E : T y=2^(j-1)*x := by
      unfold T
      rw [if_neg (by omega),e,show 2^j=2*2^(j-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤j)],mul_assoc]
      omega
    obtain ⟨q,t⟩ := prepend r.1 (by omega : H<y) E
    exact ⟨y,_,q,by rw [t,r.2,o,g];omega,f,fun _ => g,by omega,by omega,by omega⟩
#print axioms lift
end GuardLinkDigitLift
