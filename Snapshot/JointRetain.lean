-- Lean 4.19.0. Any prior filter P on shell offsets. No deadline loss charged here.
import JointClocks
import DelayChain
namespace JointRetain
open JointDelay SharedTrace DelayChain PrimitiveRoots MobileTail FloorVisits
open CrossScale Clock24 OddCharge WordCover Classical InverseExit

def Kept (P : Nat → Prop) (D h J k T M : Nat) (U : Nat → Nat) (i : Nat) :=
  P i ∧ ¬Loss D h J k T i ∧ ¬Captured (2^h) T (2^D) M U i

theorem pay (P : Nat → Prop) (D h J k T M V : Nat) (U : Nat → Nat)
    (lo : 1≤h) (cap : 2*T≤2^h) (depth : 9*k≤h) (margin : 3*J≤k)
    (size : T*(2*2^D)<2^h*V) :
    20^J*tally P (2^D) ≤ 20^J*tally (Kept P D h J k T M U) (2^D) +
      (billAt D J k T*D+2*V*(T+1)*(22*(19^J*2^(h+1))+20^J*(9*J*M))) := by
  have q : tally P (2^D) ≤ tally (Kept P D h J k T M U) (2^D) +
      (tally (Loss D h J k T) (2^D)+tally (Captured (2^h) T (2^D) M U) (2^D)) := by
    unfold tally
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases l : Loss D h J k T i <;>
      by_cases c : Captured (2^h) T (2^D) M U i <;>
      simp [bit,Kept,l,c] <;> split <;> omega
  have e : 2^h<2^(h+1) := by
    rw [Nat.pow_succ];have : 0<2^h := Nat.pow_pos (by decide);omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ q)
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add
    (JointDelay.total D h J k T lo cap depth margin)
    (SharedTrace.total _ _ _ _ _ _ _ _ cap size e (by omega)))

-- The same source is protected at all grid lengths with the same base.
theorem avoid {P : Nat → Prop} {D h J k T M i z t : Nat} {U : Nat → Nat}
    (p : Kept P D h J k T M U i) (a : Landing (2^h) (2^D+i) z t)
    (s : t≤T) (margin : 3*J≤k)
    (m : Nat) (big : level h k m<D) :
    ∃ v r, Landing (2^(level h k m)) (2^D+i) v r ∧ r+m*(9*k+1)≤t ∧
      ∀ b≤r+m*(9*k+1), ¬Trace M U (run (2^D+i) b) := by
  have ok : ¬Fail h k m (2^D) T J i := by
    rintro ⟨j,l,f⟩
    have e := Nat.mul_le_mul_right (3*k+11) (show j+1≤m by omega)
    exact p.2.1 ⟨_,by unfold level at *;omega,Nat.le_add_right _ _,.inl f⟩
  have high := Nat.pow_le_pow_right (by decide : 0<2) (show level h k m+1≤D by omega)
  rw [Nat.pow_succ] at high
  have : 0<2^(level h k m) := Nat.pow_pos (by decide)
  obtain ⟨v,r,b,u⟩ := chain a s (by omega : 2^(level h k m)<2^D) margin ok
  exact ⟨v,r,b,u,fun j l e => p.2.2 ⟨z,t,s,a,j,by omega,e⟩⟩
#print axioms pay
#print axioms avoid
end JointRetain
