import FloorTernary
namespace FloorVisits
open CrossScale Clock24 ChargeLanding FloorUnion FloorBand OddCharge WordCover
open Classical

def Hit (Y n x z : Nat) := Core Y n z ∧ ∃ i, run x i=z

theorem visits (Y n x b N : Nat) :
    bill (fun i => bit (Hit Y n x (b+i))) N ≤ n := by
  by_cases g : ∃ i, Core Y n (run x i)
  · obtain ⟨a,p,q⟩ := least g
    apply cover _ (fun j i => run x (a+j)=b+i)
    · intro i _ h
      obtain ⟨c,t,r⟩ := h
      rw [← r] at c
      have u := q t c
      have z := span p c u
      exact ⟨t-a,by omega,by rwa [Nat.add_sub_of_le u]⟩
    · intro j _ i _ k _ a1 a2
      exact Nat.add_left_cancel (a1.symm.trans a2)
  · have h (i : Nat) : ¬Hit Y n x (b+i) := by
      rintro ⟨p,j,e⟩
      exact g ⟨j,by rwa [e]⟩
    simp only [bit,if_neg (h _),Competition.empty,Nat.zero_le]

-- Fixed number of odd inputs on the way to a common target.
theorem incomparable {Y n z u v i a b : Nat}
    (p : Core Y n z) (o : u%2=1) (e : run u a=z) (f : run v b=z)
    (r : odds u a=odds v b) (g : run u i=v) : i=0 := by
  have q : run u (i+b)=z := by rw [shifted,g,f]
  have t : ∀ j k, run u j=z → run u k=z → j≤k → j=k := by
    intro j k hj hk l
    have b1 : run z (k-j)=z := by rw [← hj,← shifted,Nat.add_sub_of_le l,hk,hj]
    have := noReturn p _ b1
    omega
  have k : a=i+b := by
    rcases Nat.le_total a (i+b) with l|l
    · exact t _ _ e q l
    · exact (t _ _ q e l).symm
  rw [k,splitOdds,g] at r
  cases i with
  | zero => rfl
  | succ i =>
    have pos (j : Nat) : 0<odds u (j+1) := by
      induction j with
      | zero => simp [odds,run,o]
      | succ j ih => rw [odds];omega
    have := pos i
    omega

def Landing (B b z t : Nat) :=
  run b t=z ∧ z≤B ∧ ∀ j<t, B<run b j

-- Both sides of a moving first-landing label are deterministic once cut.
theorem label {B b z t r n : Nat} (e : Landing B b z t) (p : n≤t) :
    Landing B (run b n) z (t-n) ∧
    odds b t+r=odds (run b n) (t-n)+(r+odds b n) := by
  have a := splitOdds b n (t-n)
  rw [Nat.add_sub_of_le p] at a
  refine ⟨⟨?_,e.2.1,?_⟩,by omega⟩
  · rw [← shifted,Nat.add_sub_of_le p,e.1]
  · intro j h
    rw [← shifted];exact e.2.2 _ (by omega)

theorem early {x d i : Nat} (h : 2^d≤x) (p : i≤d) : 2^odds x d ≤ run x i := by
  have b := Competition.oddsBound (run x i) (d-i)
  have a := splitOdds x i (d-i)
  rw [Nat.add_sub_of_le p] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) : 0<2^i)
  rw [← Nat.pow_add]
  have q : i+odds x d ≤ odds x i+d := by omega
  have u := Nat.pow_le_pow_right (by decide : 0<2) q
  rw [Nat.pow_add 2 (odds x i)] at u
  exact Nat.le_trans u (Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) _) h)
    (OddCharge.ordered x i))

#print axioms visits
#print axioms incomparable
#print axioms label
#print axioms early
end FloorVisits
