import SharedGate
import Proofs.PeriodicApprox

namespace SharedShell
open PrimitiveRoots WordCover OddCharge SharedGate Classical

noncomputable def shell (P : Nat → Prop) (d : Nat) :=
  tally (fun i => P (2^d+i)) (2^d)

theorem cut (P : Nat → Prop) (d : Nat) :
    tally P (2^(d+1)) = tally P (2^d) + shell P d := by
  have h := FoldShell.join (fun i => bit (P i)) 0 (2^d) (2^d)
  rw [Nat.pow_succ,Nat.mul_two]
  simpa only [FoldShell.sum,Nat.zero_add] using h

/-- A prefix lower bound selects a dyadic shell within a bounded
distance of the requested depth. P must stay fixed during this selection. -/
theorem selectShell (P : Nat → Prop) (C l : Nat)
    (h : 2^(l+2*C) ≤ C*tally P (2^(l+2*C))) :
    ∃ d, l≤d ∧ d<l+2*C ∧ 2^d < 2*C*shell P d := by
  apply Classical.byContradiction
  intro no
  have bound (k : Nat) (p : k≤2*C) :
      2*C*tally P (2^(l+k)) ≤ 2*C*2^l + 2^(l+k) := by
    induction k with
    | zero =>
      have a := Nat.mul_le_mul_left (2*C) (PeriodicApprox.cap P (2^l))
      rw [Nat.add_zero]
      exact Nat.le_trans a (Nat.le_add_right _ _)
    | succ k ih =>
      have u := ih (by omega)
      have v : 2*C*shell P (l+k) ≤ 2^(l+k) :=
        Nat.le_of_not_gt (fun t => no ⟨_,by omega,by omega,t⟩)
      rw [← Nat.add_assoc l k 1,cut,Nat.mul_add,Nat.pow_succ]
      omega
  have b := bound (2*C) (Nat.le_refl _)
  have a : 2*C*2^l < 2^(l+2*C) := by
    rw [Nat.pow_add,Nat.mul_comm (2^l)]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by decide))
  rw [Nat.mul_assoc 2 C (tally P _)] at b
  omega

def Outside (P : Nat → Prop) (d B n m : Nat) (U : Nat → Nat) (i : Nat) :=
  P (2^d+i) ∧ ¬∃ j<m, Paid B n (2^d) (U j) i

theorem remaining (P : Nat → Prop) (C d B n W m : Nat) (U : Nat → Nat)
    (pos : 2^d < 2*C*shell P d)
    (cap : 2*n≤B) (size : n*(2*2^d)<B*W)
    (budget : 4*C*(2*W*(n+1)*m)≤2^d) :
    2^d < 4*C*tally (Outside P d B n m U) (2^d) := by
  let E := fun i => ∃ j<m, Paid B n (2^d) (U j) i
  have s : shell P d ≤ tally (Outside P d B n m U) (2^d) + tally E (2^d) := by
    unfold shell tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    change bit (P (2^d+i)) ≤ bit (P (2^d+i) ∧ ¬E i) + bit (E i)
    by_cases t : E i <;> by_cases u : P (2^d+i) <;> simp [bit,t,u]
  have a := Nat.mul_le_mul_left (4*C) (Nat.le_trans s
    (Nat.add_le_add_left (batch B n (2^d) W m U cap size) _))
  rw [Nat.mul_add,Nat.mul_assoc 4 C (shell P d)] at a
  rw [Nat.mul_assoc] at pos
  omega
end SharedShell
