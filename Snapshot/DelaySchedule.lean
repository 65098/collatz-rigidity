-- Lean 4.19.0. DelayBarrier and ExitDeadline.schedule, no external density inputs.
import DelayBarrier
namespace DelaySchedule
open DelayBarrier SharedTrace ExitDeadline CrossScale Clock24 FloorVisits
open PrimitiveRoots WordCover OddCharge Classical

-- Neither the first arrival time r nor the competing orbit time has any deadline.
def Catch (j N k M : Nat) (U : Nat → Nat) (i : Nat) :=
  ∃ z r, Landing (2^j) (N+i) z r ∧ ∃ s≤r+9*k, Trace M U (run (N+i) s)

theorem allTimes (D j J k M h w T W V : Nat) (U : Nat → Nat)
    (large : j<D) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j+1) (start : 2≤J)
    (cut : D+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤D+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(D+1-w*(J-1)))
    (size : T*(2*2^D)<2^j*W) (size2 : T*(2*2^D)<(2^h-1)*V) :
    20^J*tally (Catch j (2^D) k M U) (2^D) ≤
      2*W*(T+1)*((19^J*2^(j+1))*(k+1)) +
      2*V*(T+1)*(22*(19^J*2^h)+20^J*(9*J*M)) +
      w*budget (D+1) J T := by
  let N := 2^D
  let h0 := D+1-w*(J-1)
  have b : 2^h0≤2^h := Nat.pow_le_pow_right (by decide) cut
  have c : 2^h≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have e : 2^j<N := by
    have q := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤D by omega)
    rw [Nat.pow_succ] at q
    have : 0<2^j := Nat.pow_pos (by decide)
    unfold N;omega
  have u : tally (Catch j N k M U) N ≤ tally (Weak j T N J k) N +
      tally (Captured (2^h-1) T N M U) N + tally (Late N T h0) N := by
    unfold tally
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases p : Catch j N k M U i
    · rw [bit,if_pos p]
      by_cases q : Weak j T N J k i
      · simp [bit,q];omega
      by_cases r : Late N T h0 i
      · simp [bit,r]
      have a : ¬Late N T h i := fun f => r (fun t l => Nat.le_trans b (f t l))
      obtain ⟨z,t,l,f⟩ := p
      have s : t≤T := Nat.le_of_not_lt fun v =>
        a (fun y m => Nat.le_trans c (Nat.le_of_lt (l.2.2 y (by omega))))
      have y : Delayed j T N k M U i := ⟨z,t,s,l,f⟩
      simp [bit,q,r,reduce e margin gap y q a]
    · simp [bit,p]
  have v := schedule D J w T start depth cap (by omega)
  rw [← time] at v
  change 2*T<2^h0 at cap
  apply Nat.le_trans (Nat.mul_le_mul_left _ u)
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (weak _ _ _ _ _ _ g (by omega) size)
    (total _ _ _ _ _ _ _ _ (by omega) size2 (by omega) (by omega))) v

-- The unrestricted late version already contains the entire basin of one anchor.
theorem lateCopies {x u a i j : Nat} (e : run x i=a) (f : run u j=a) (L : Nat) :
    ∃ s≥L, ∃ t≥L, run x s=run u t :=
  ⟨i+L,by omega,j+L,by omega,by rw [shifted,shifted u j,e,f]⟩
#print axioms allTimes
#print axioms lateCopies
end DelaySchedule
