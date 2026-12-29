import SummitFlex

namespace SummitFlexPeriod
open SummitFlex

theorem ternary (r : Nat) : ∃ u, 2^(2*3^r)=1+3^(r+1)*u := by
  induction r with
  | zero => exact ⟨1,rfl⟩
  | succ r ih =>
    obtain ⟨u,e⟩ := ih
    let v := 2^(2*3^r)
    let d := 3^r*u
    have p : v=1+3*d := by unfold d v;rw [e,Nat.pow_succ',Nat.mul_assoc]
    have t : v*v+v+1=3*(1+3*d+3*d*d) := by
      rw [p,Nat.add_mul,Nat.mul_add (3*d),Nat.one_mul,Nat.mul_one,← Nat.mul_assoc (3*d) 3,
        Nat.mul_right_comm (3:Nat) d 3,Nat.mul_assoc 3 3]
      rw [Nat.mul_assoc 3 (3*d) d] <;> omega
    refine ⟨u*(1+3*d+3*d*d),?_⟩
    rw [Nat.pow_succ 3 r,← Nat.mul_assoc,Nat.pow_mul,Nat.pow_succ 3 (r+1),
      Nat.mul_mul_mul_comm (3^(r+1)) 3 u _,← t]
    change v^3=1+3^(r+1)*u*(v*v+v+1)
    have z : v*(v*v+v+1)=v*v+v+1+3^(r+1)*u*(v*v+v+1) := by
      conv => lhs;lhs;rw [show v=1+3^(r+1)*u from e]
      rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at z
    rw [Nat.pow_succ,Nat.pow_two];omega

theorem period (r m : Nat) : 3^(r+1) ∣ 2^(2^(m+1)*3^r)-1 := by
  have aux (n : Nat) : ∃ u, 2^(2^(n+1)*3^r)=1+3^(r+1)*u := by
    induction n with
    | zero => exact ternary r
    | succ n ih =>
      obtain ⟨u,e⟩ := ih
      let v := 2^(2^(n+1)*3^r)
      refine ⟨u*(v+1),?_⟩
      rw [Nat.pow_succ 2 (n+1),Nat.mul_right_comm, Nat.pow_mul,Nat.pow_two,← Nat.mul_assoc]
      change v*v=1+3^(r+1)*u*(v+1)
      conv => lhs; lhs;rw [show v=1+3^(r+1)*u from e]
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add _ v,Nat.mul_one]
      change v=1+3^(r+1)*u at e
      omega
  obtain ⟨u,e⟩ := aux m
  exact ⟨u,by omega⟩

/-- Each additional bit requires at most one common shift, preserving
all divisibility witnesses at the same ternary precision R. -/
theorem batch (K N m : Nat) (b : Nat → Nat) (oddB : ∀ i, b i%2=1) :
    ∃ t R, 2^(14+m) ∣ t ∧ ∀ i<N, Paid K R (b i+t) := by
  induction m with
  | zero => exact SummitFlex.batch K N b oddB
  | succ m ih =>
    obtain ⟨t,R,⟨w,e⟩,g⟩ := ih
    by_cases p : w%2=0
    · exact ⟨t,R,⟨w/2,by rw [e,← Nat.add_assoc,Nat.pow_succ,Nat.mul_assoc,
        show 2*(w/2)=w by omega]⟩,g⟩
    have odd (n : Nat) : 3^n%2=1 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.pow_succ];omega
    have := odd R
    refine ⟨t+2^(14+m)*3^R,R,⟨(w+3^R)/2,?_⟩,?_⟩
    · rw [e,← Nat.mul_add,← Nat.add_assoc,Nat.pow_succ,Nat.mul_assoc,
        show 2*((w+3^R)/2)=w+3^R by omega]
    · intro i hi
      rw [← Nat.add_assoc]
      exact keep (g i hi) (Nat.le_refl _) (by
        rw [show 14+m=13+m+1 by omega];exact period R (13+m))

end SummitFlexPeriod
