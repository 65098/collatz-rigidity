-- Lean 4.19 / 4.30.0-rc2. Deterministic small-gap reduction to occupation counts.
import AdjacentBand
namespace AdjacentSmall
open CrossScale Clock24 GateTest WordCover OddCharge PrimitiveRoots FloorUnion Classical
open SummitResidue

def gap (x t : Nat) := (odds x t-odds (x+1) t)+(odds (x+1) t-odds x t)
def active (R t x : Nat) := Bad t x ∧ gap x t≤R
def diff (x : Nat) := ¬(Converges x ↔ Converges (x+1))
def island (x : Nat) := (Converges x ↔ Converges (x+1)) ∧ ¬(Converges x ↔ Converges (2*x+1))
def side (R t x : Nat) := island x ∧ (gap (2*x) t≤R ∨ gap (2*x+1) t≤R)

theorem charge {t R x : Nat} (h : diff x) (u : gap x t≤R) :
    active R t (x%2^t) := by
  refine ⟨project (fun e => h (by unfold Converges;rw [reach x t,reach (x+1) t,e])),?_⟩
  have l := (DeepFork.shadow (x%2^t) (x/2^t) t).1
  have r := (DeepFork.shadow (x%2^t+1) (x/2^t) t).1
  rw [Nat.mod_add_div] at l
  rw [Nat.add_right_comm,Nat.mod_add_div] at r
  unfold gap at *
  rwa [l,r] at u

theorem both {x : Nat} (h : island x) : diff (2*x) ∧ diff (2*x+1) := by
  have a (k : Nat) : Converges (2*k) ↔ Converges k := by
    unfold Converges
    rw [reach (2*k) 1];simp [run,T]
  have f := a (x+1)
  rw [Nat.mul_succ] at f
  exact ⟨fun e => h.2 ((a x).symm.trans e),fun e => h.2 (h.1.trans (f.symm.trans e.symm))⟩

theorem ordinary (R m : Nat) :
    tally (fun i => diff (2^m+i) ∧ gap (2^m+i) m≤R) (2^m)≤tally (active R m) (2^m) := by
  apply HubVariance.mono
  intro i l
  by_cases p : diff (2^m+i) ∧ gap (2^m+i) m≤R
  · have t := charge p.1 p.2
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt l] at t
    simp [bit,p,t]
  · simp [bit,p]

theorem triple (R m : Nat) :
    tally (fun i => side R (m+1) (2^m+i)) (2^m) ≤ tally (active R (m+1)) (2^(m+1)) := by
  rw [← Nat.one_mul (tally (active R (m+1)) _)]
  apply sumCover _ _ (fun j i => 2*i≤j ∧ j≤2*i+1)
  · rintro i l ⟨p,u|u⟩
    · have t := charge (both p).1 u
      have v : 2*i<2^(m+1) := by rw [Nat.pow_succ'];omega
      rw [Nat.mul_add,← Nat.pow_succ',Nat.add_mod_left,Nat.mod_eq_of_lt v] at t
      exact ⟨_,v,t,by omega⟩
    · have t := charge (both p).2 u
      have v : 2*i+1<2^(m+1) := by rw [Nat.pow_succ'];omega
      rw [Nat.mul_add,← Nat.pow_succ',Nat.add_assoc,Nat.add_mod_left,Nat.mod_eq_of_lt v] at t
      exact ⟨_,v,t,by omega⟩
  · intro j _ _
    apply cover _ (fun _ i => 2*i≤j ∧ j≤2*i+1)
    · exact fun _ _ p => ⟨0,by decide,p⟩
    · intro _ _ _ _ _ _ a b;omega

theorem repeatCount (P : Nat → Prop) (N : Nat) (_p : 0<N) (q : Nat) :
    tally (fun x => P (x%N)) (q*N)=q*tally P N := by
  have eq : tally (fun x => P (x%N)) N=tally P N := by
    apply Nat.le_antisymm <;> apply HubVariance.mono <;> intro i b <;> simp [Nat.mod_eq_of_lt b]
  induction q with
  | zero => simp [tally,bill]
  | succ q ih =>
    have f (k : Nat) : tally (fun x => P (x%N)) (q*N+k)=tally (fun x => P (x%N)) (q*N)+
        tally (fun x => P (x%N)) k := by
      induction k with
      | zero => simp [tally,bill]
      | succ k hk =>
        unfold tally at *
        rw [← Nat.add_assoc,bill,hk,bill, Nat.add_comm (q*N) k,Nat.mul_comm q N];simp only [
          Nat.add_mul_mod_self_left,Nat.add_assoc]
    rw [Nat.succ_mul,f,eq,ih,Nat.succ_mul]

-- Sum across shells with a common denominator. The analytic part only
-- needs to bound the right side (number of visits in a finite word tree).
theorem pool (P : Nat → Nat) (R M a n : Nat) (l : a+n≤M+1)
    (h : ∀ t, P t≤tally (active R t) (2^t)) :
    bill (fun i => 2^(M-(a+i))*P (a+i)) n ≤
      bill (fun x => tally (fun i => active R (a+i) (x%2^(a+i))) n) (2^M) := by
  unfold tally
  rw [TripleAverage.swap (fun x i => bit (active R (a+i) (x%2^(a+i))))]
  apply HubVariance.mono
  intro i u
  have q := repeatCount (active R (a+i)) (2^(a+i)) (Nat.two_pow_pos _) (2^(M-(a+i)))
  rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)] at q
  exact Nat.le_trans (Nat.mul_le_mul_left _ (h _)) (Nat.le_of_eq q.symm)

#print axioms ordinary
#print axioms triple
#print axioms pool
end AdjacentSmall
