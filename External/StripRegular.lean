-- Lean 4.30.0-rc2. Summable loss of the full intercept potential, with no growing threshold.
import StripCubic
namespace StripRegular
open ActiveWalk SummitTree PrimitiveRoots Classical FloorUnion WordCover CrossScale Clock24 ChargeLanding
noncomputable section

def fee (s : S) := psi s + price s

theorem pos (s : S) : 0≤fee s := by
  refine add_nonneg (ampPos s) ?_
  unfold price
  split
  · exact le_rfl
  exact (pow_pos rp _).le

theorem spent (s : S) : Summable (fun n => tree fee n s) := by
  obtain ⟨V,h⟩ := capital
  let A (t : S) := 50*psi t+101*V t
  have bill (t : S) : mean A t+fee t≤A t := by
    have c : mean psi t≤0.98*psi t+2*price t := by
      by_cases v : t=dead
      · subst t;norm_num [mean,show L dead=dead by decide,show R dead=dead by decide,price,psi,dead,amp,L,R]
      rw [mean,price,if_neg v];linarith [drift t]
    have b := (h t).2
    unfold mean at *
    unfold A fee
    linarith only [c,b]
  apply summable_of_sum_range_le (c:=A s) (fun n => nonneg pos n s)
  intro n
  induction n generalizing s with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    unfold A;linarith [ampPos s,(h s).1]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [tree,mean,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    rw [← div_eq_mul_inv]
    have a := bill s
    unfold mean at a
    linarith [ih (L s),ih (R s)]

def endArm (a : Arm) (n i : ℕ) : Arm := ⟨run (val a i) n,index a n i⟩
def good (a b : Arm) := ∃ s, MatchState a b s ∧ psi s≤1 ∧ (s=dead ∨ 0<s.1)
def irregular (a b : Arm) (n i : ℕ) := ¬good (endArm a n i) (endArm b n i)
def cost (a b : Arm) (n : ℕ) := (tally (irregular a b n) (2^n):ℝ)/2^n

theorem armStep (a : Arm) (n i d : ℕ) :
    endArm a (n+1) (2*i+d)=endArm (step a d) n i := by
  unfold endArm index
  rw [Nat.add_comm n 1,shifted,splitOdds]
  simp only [run,odds,Nat.zero_add,(valStep a i d).1,(valStep a i d).2,step,add_assoc]

theorem splitCost (a b : Arm) (n : ℕ) :
    cost a b (n+1)=(cost (step a 0) (step b 0) n+cost (step a 1) (step b 1) n)/2 := by
  have e (d : ℕ) : (fun i => irregular a b (n+1) (2*i+d))=
      irregular (step a d) (step b d) n := by funext i;simp only [irregular,armStep]
  unfold cost;rw [Nat.pow_succ',interleave,e,e,Nat.cast_add,pow_succ,← div_div,add_div]

theorem stepPair (a b : Arm) (s : S) (p : MatchState a b s) :
    ∃ u v, MatchState (step a 0) (step b 0) u ∧ MatchState (step a 1) (step b 1) v ∧
      ((u=L s ∧ v=R s) ∨ (u=R s ∧ v=L s)) := by
  have w {x y : Arm} (q : Rep x y s) :
      ∃ u v, MatchState (step x 0) (step y 0) u ∧ MatchState (step x 1) (step y 1) v ∧
        ((u=L s ∧ v=R s) ∨ (u=R s ∧ v=L s)) := by
    refine ⟨_,_,advance q 0,advance q 1,?_⟩
    by_cases t : val x 0%2=0
    · rw [if_pos t,if_neg ((flip x).mp t)];exact .inl ⟨rfl,rfl⟩
    rw [if_neg t,if_pos (by have := flip x;omega : val x 1%2=0)]
    exact .inr ⟨rfl,rfl⟩
  rcases p with p|p
  · exact w p
  obtain ⟨u,v,l,r,k⟩ := w p
  exact ⟨u,v,Or.symm l,Or.symm r,k⟩

theorem control {a b : Arm} {s : S} (p : MatchState a b s) (n : ℕ) :
    cost a b n ≤ tree fee n s := by
  induction n generalizing a b s with
  | zero =>
    have e (x : Arm) : endArm x 0 0=x := by simp [endArm,index,val,run,odds]
    simp only [cost,tally,OddCharge.bill,bit,Nat.zero_add,irregular,e,pow_zero,div_one,tree]
    split
    next q =>
      by_cases t : psi s≤1
      · have v : ¬ (s=dead ∨ 0<s.1) := fun l => q ⟨s,p,t,l⟩
        push Not at v
        rw [fee,price,if_neg v.1,show s.1=0 by omega,pow_zero,Nat.cast_one]
        linarith [ampPos s]
      have v : 0≤price s := by unfold price;split;exact le_rfl;exact (pow_pos rp _).le
      rw [fee,Nat.cast_one];linarith
    rw [Nat.cast_zero];exact pos s
  | succ n ih =>
    obtain ⟨u,v,l,r,k⟩ := stepPair _ _ _ p
    rw [splitCost,tree,mean]
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith [ih l,ih r]

#print axioms spent
#print axioms control
end
end StripRegular
