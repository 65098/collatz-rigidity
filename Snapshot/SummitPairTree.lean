-- Lean 4.19 / 4.30.0-rc2. Shared binary digits for all three arms.
import SummitTree
import SummitMultiplicity
namespace SummitPairTree
open SummitTree SummitSlice SummitMultiplicity CrossScale Clock24
open PrimitiveRoots FloorUnion OddCharge WordCover Classical

def three (u v w : Arm) (m i : Nat) := ¬miss u v m i ∧ ¬miss v w m i
noncomputable def count (u v w : Arm) (m : Nat) := tally (three u v w m) (2^m)

theorem closed (u v : Arm) (m i : Nat) : miss u v m (i%2^m) ↔ miss u v m i := by
  have t (r : Arm) : run (val r i) m=run (val r (i%2^m)) m+3^(r.p+odds (val r (i%2^m)) m)*(i/2^m) ∧
      odds (val r i) m=odds (val r (i%2^m)) m := by
    have c : val r (i%2^m)+2^m*(3^r.p*(i/2^m))=val r i := by
      unfold val
      rw [Nat.mul_left_comm (2^m),Nat.add_assoc,← Nat.mul_add,Nat.mod_add_div]
    obtain ⟨f,g⟩ := DeepFork.shadow (val r (i%2^m)) (3^r.p*(i/2^m)) m
    rw [c] at f g
    rw [Nat.pow_add,Nat.mul_comm (3^r.p),Nat.mul_assoc]
    exact ⟨g,f⟩
  unfold miss
  rw [(t u).1,(t v).1,(t u).2,(t v).2]
  by_cases e : u.p+odds (val u (i%2^m)) m=v.p+odds (val v (i%2^m)) m
  · simp [e]
  · simp [e]

theorem same (m i : Nat) : pair m i ↔ three ⟨0,0⟩ ⟨1,2⟩ ⟨10,4⟩ m i := by
  unfold pair three
  rw [SummitTree.reduce,SummitTree.reduce,closed]
  have e : val ⟨0,0⟩ (9*i+1)=val ⟨1,2⟩ i := by simp [val,Nat.add_comm]
  have f : val ⟨1,2⟩ (9*i+1)=val ⟨10,4⟩ i := by unfold val;dsimp;omega
  unfold miss
  rw [e,f]
  simp only [Nat.zero_add,Classical.not_not]
  have x (a b : Nat) : (a=2+b) ↔ 2+a=4+b := by omega
  simp only [x]

theorem fork3 (u v w : Arm) (m : Nat) :
    count u v w (m+1)=count (step u 0) (step v 0) (step w 0) m+
      count (step u 1) (step v 1) (step w 1) m := by
  have z (b : Nat) : (fun i => three u v w (m+1) (2*i+b))=
      three (step u b) (step v b) (step w b) m := by
    funext i
    unfold three
    rw [branch,branch]
  unfold count;rw [Nat.pow_succ',interleave,z,z]

theorem root3 (m : Nat) : tally (pair m) (2^m)=count ⟨0,0⟩ ⟨1,2⟩ ⟨10,4⟩ m := by
  rw [show pair m=three ⟨0,0⟩ ⟨1,2⟩ ⟨10,4⟩ m from funext fun i => propext (same m i)]
  rfl

theorem liftBoth {m i : Nat} (p : pair m (i%2^m)) : pair (m+1) i := by
  rw [same] at p ⊢
  exact ⟨fun h => p.1 (parent _ _ _ _ h),fun h => p.2 (parent _ _ _ _ h)⟩

theorem two {m i : Nat} (l : i<2^m) (p : pair m i) :
    pair (m+1) i ∧ pair (m+1) (i+2^m) := by
  have z : pair m (i%2^m) := by rwa [Nat.mod_eq_of_lt l]
  exact ⟨liftBoth z,liftBoth (by rw [Nat.add_mod_right];exact z)⟩

theorem blocks (P : Nat → Prop) (N : Nat) :
    tally P (N+N)=tally P N+tally (fun i => P (i+N)) N := by
  have h (k : Nat) : tally P (k+N)=tally P N+tally (fun i => P (i+N)) k := by
    induction k with
    | zero => simp [tally,bill]
    | succ k ih =>
      unfold tally at *
      rw [Nat.succ_add,bill,ih,bill,Nat.add_assoc]
  exact h N

def fresh (m i : Nat) := pair (m+1) i ∧ ¬pair m (i%2^m)

theorem growth (m : Nat) :
    tally (pair (m+1)) (2^(m+1))=2*tally (pair m) (2^m)+tally (fresh m) (2^(m+1)) := by
  let P := fun i => pair m (i%2^m)
  have c : tally P (2^(m+1))=2*tally (pair m) (2^m) := by
    rw [Nat.pow_succ,Nat.mul_two,blocks]
    have b : (fun i => P (i+2^m))=P := funext fun i => by unfold P;rw [Nat.add_mod_right]
    have z : tally P (2^m)=tally (pair m) (2^m) := by
      have r (i : Nat) (l : i<2^m) : bit (P i)=bit (pair m i) := by
        unfold P;rw [Nat.mod_eq_of_lt l]
      exact Nat.le_antisymm (HubVariance.mono _ _ _ fun i l => Nat.le_of_eq (r i l))
        (HubVariance.mono _ _ _ fun i l => Nat.le_of_eq (r i l).symm)
    rw [b,z,Nat.two_mul]
  rw [← c]
  unfold tally;rw [← TripleAverage.add]
  apply congrArg (fun f => bill f (2^(m+1)))
  funext i
  by_cases p : pair m (i%2^m)
  · simp [P,bit,fresh,p,liftBoth p]
  · simp [P,bit,fresh,p]

theorem mono (m k : Nat) :
    2^k*tally (pair m) (2^m)≤tally (pair (m+k)) (2^(m+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,growth,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_right ..)
#print axioms same
#print axioms fork3
#print axioms root3
#print axioms two
#print axioms growth
#print axioms mono
end SummitPairTree
