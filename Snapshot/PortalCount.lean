import PortalWeights
import PackingEnergy
import FirstClock
namespace PortalCount
open PortalWeights CrossScale Clock24 FirstClock WordCover OddCharge
open Classical

def unit (x : Nat) := x%3≠0
theorem preserve (x t : Nat) (p : unit x) : unit (run x t) := by
  induction t with
  | zero => exact p
  | succ t ih => rw [run];unfold unit at *;unfold T;split <;> omega

noncomputable def cnt (Y t a : Nat) := bill (fun x => bit (unit x ∧ run x t=a)) Y

theorem prev (Y t a : Nat) :
    cnt Y (t+1) a ≤ cnt Y t (2*a) + if a%3=2 then cnt Y t ((2*a-1)/3) else 0 := by
  have pre (x : Nat) (g : run x (t+1)=a) :
      run x t=2*a ∨ (a%3=2 ∧ run x t=(2*a-1)/3) := by
    rw [run] at g;unfold T at g;split at g <;> omega
  unfold cnt
  split
  · rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases p : unit i ∧ run i (t+1)=a
    · rcases pre i p.2 with e|e
      · simp [bit,p,e,p.1]
      · simp [bit,p,e.2,p.1]
    · simp [bit,p]
  · rw [Nat.add_zero]
    apply HubVariance.mono
    intro i _
    by_cases p : unit i ∧ run i (t+1)=a
    · have z := (pre i p.2).resolve_right (fun q => by omega)
      simp [bit,p,z,p.1]
    · simp [bit,p]

theorem cost (Y t a : Nat) : 10000^t*cnt Y t a ≤ 13472^t*w a := by
  induction t generalizing a with
  | zero =>
    have g (n : Nat) : cnt n 0 a ≤ if a<n ∧ unit a then 1 else 0 := by
      induction n with
      | zero => simp [cnt,bill]
      | succ n ih =>
        unfold cnt at *
        rw [bill]
        by_cases h : n=a
        · subst n;by_cases p : unit a <;> simp [bit,run,p] at * <;> omega
        simp [bit,run,h] at *;unfold unit at *; split at ih <;> split <;> omega
    have := g Y
    have h := (cert a).1
    unfold unit at *
    simp;split at this <;> omega
  | succ t ih =>
    have v : 10000^t * cnt Y (t+1) a ≤ 13472^t * predW a := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ (prev Y t a))
      unfold predW
      rw [Nat.mul_add,Nat.mul_add]
      apply Nat.add_le_add (ih _)
      split
      · exact ih _
      · simp
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm _ 10000,Nat.mul_assoc,Nat.mul_assoc (13472^t)]
    apply Nat.le_trans (Nat.mul_le_mul_left 10000 v)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (cert a).2.2

noncomputable def visit (Y a x s t : Nat) :=
  bill (fun b => bit (unit b ∧ Fresh x b s t ∧ ∃ i<t, run b i=a)) Y

theorem entry (Y a x s t n : Nat) (free : ∀ k l,run x k=run x l → k=l)
    (witness : ∃ c, Fresh x c s t ∧ run c n=a) :
    10000^n * visit Y a x s t ≤ 13472^n * 100000000 := by
  obtain ⟨c,f,e⟩ := witness
  have g : visit Y a x s t ≤ cnt Y n a := by
    apply HubVariance.mono
    intro b _
    by_cases r : unit b ∧ Fresh x b s t ∧ ∃ i<t,run b i=a
    · obtain ⟨i,_,z⟩ := r.2.2
      have h := FirstClock.clock _ _ _ _ _ _ _ _ _ free r.2.1 f (z.trans e.symm)
      subst i
      simp [bit,z,r.1,r.2.1];split <;> omega
    · simp [bit,r]
  exact Nat.le_trans (Nat.mul_le_mul_left _ g) (Nat.le_trans (cost _ _ _)
    (Nat.mul_le_mul_left _ (cert a).2.1))

set_option exponentiation.threshold 5000 in
theorem strict :
    13472^284 * 3^100 < 10000^284 * 7^100 ∧
    13472^368 < 10000^368 * 3^100 := by decide
#print axioms cost
#print axioms entry
#print axioms strict
end PortalCount
