-- Lean 4.30.0-rc2. Buy at most five binary decisions per unit of odd-clock discrepancy.
import GuardWalkMass
namespace GuardWalkLead
open GuardWalkMass GuardRankReal GuardRankFuel ActiveWalk SummitTree Classical
noncomputable section

def fee (s : S) := GuardRankRoute.charge s.1 s.2
theorem cost (s : S) : fee s≤5*s.1 := by
  unfold fee GuardRankRoute.charge
  rcases s with ⟨_|n,c⟩
  · have := cap 0 c;have := GuardRankFuel.bound 0;simp only [Nat.zero_sub];omega
  have := bank n c;have := GuardRankFuel.bound (n+1);simp only [Nat.add_sub_cancel];omega

theorem buy {s : S} (p : 0<s.1) : fee (L s)<fee s ∨ fee (R s)<fee s := by
  rcases s with ⟨_|h,c⟩
  · exact (lt_irrefl 0 p).elim
  unfold fee GuardRankRoute.charge
  by_cases e : c%2=0
  · have u := fall (h:=h+1) (by omega) e
    simp only [L,R,e,if_true];omega
  right
  simp only [R,e,if_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
  cases h with
  | zero => have := cap 0 ((c-3^(0:ℕ))/2);simp only [Nat.zero_sub] at *;omega
  | succ j => have := bank j ((c-3^(j+1))/2);simp only [Nat.add_sub_cancel] at *;omega

theorem stepWins (a b : Arm) {d : ℕ} (p : d<2) (t : ℕ) :
    (wins (step a d) (step b d) t).card≤(wins a b (t+1)).card := by
  apply Finset.card_le_card_of_injOn (fun i => 2*i+d)
  · intro i e
    obtain ⟨l,u⟩ := Finset.mem_filter.mp e
    have := Finset.mem_range.mp l
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp;rw [pow_succ];omega),
      mt (branch a b t i d).mp u⟩
  intro i _ j _ e
  dsimp at e;omega

theorem steer {M t u : ℕ} (f : ∀ s, GuardRankReal.small M s → s.1≤u → tree live t s≤1/2)
    {k n : ℕ} {a b : Arm} {s : S} (p : MatchState a b s) (q : GuardRankReal.small n s)
    (v : fee s≤k) (w : n+k≤M) :
    ∃ j≤k, 2^(t+j)≤2^(j+1)*(wins a b (t+j)).card := by
  induction k using Nat.strong_induction_on generalizing a b s n with
  | h k ih =>
    by_cases l : s.1≤u
    · have z : GuardRankReal.small M s := by
        have h := pow_le_pow_right₀ (by decide : (1:ℤ)≤4) (show n≤M by omega)
        exact ⟨by have := q.1;omega,by have := q.2.1;omega,by have := q.2.2;omega⟩
      exact ⟨0,Nat.zero_le _,by simpa using cover p (f s z l)⟩
    have z : ∃ d<2, ∃ r, MatchState (step a d) (step b d) r ∧
        GuardRankReal.small (n+1) r ∧ fee r<k := by
      rcases buy (show 0<s.1 by omega) with y|y
      · obtain ⟨d,i,e⟩ := chooseDigit p L (.inl rfl)
        exact ⟨d,i,_,e,(stay q).1,y.trans_le v⟩
      obtain ⟨d,i,e⟩ := chooseDigit p R (.inr rfl)
      exact ⟨d,i,_,e,(stay q).2,y.trans_le v⟩
    obtain ⟨d,i,r,e,y,g⟩ := z
    obtain ⟨j,bj,c⟩ := ih (fee r) g e y le_rfl (by omega)
    refine ⟨j+1,by omega,?_⟩
    rw [← add_assoc,pow_succ' 2 (t+j),pow_succ' 2 (j+1),mul_assoc]
    exact Nat.mul_le_mul_left _ (c.trans (Nat.mul_le_mul_left _ (stepWins a b i _)))
#print axioms steer
end
end GuardWalkLead
