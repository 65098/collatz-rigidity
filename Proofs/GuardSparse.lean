import Proofs.GuardTwo
import FutureMinima

namespace GuardSparse
open GateTest GuardSwitch GuardTwo PrimitiveRoots WordCover OddCharge Classical

def Candidates (a : Nat) := Four a ∧ Check a a.log2

theorem restrict {a n m : Nat} (h : Check a n) (l : m≤n) : Check a m :=
  fun y b u i p t q => h y b u i (Nat.le_trans p l) t (Nat.le_trans q l)

private theorem subinterval (P : Nat → Prop) (N M : Nat) :
    tally (fun i => P (N+i)) M ≤ tally P (N+M) := by
  unfold tally
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    rw [Nat.add_succ N M,bill,bill]
    exact Nat.add_le_add_right ih _

theorem checked (d r : Nat) (g : 126*r≤d) :
    2^r*tally (fun i => (2^d+i)%3≠0 ∧ Check (2^d+i) (126*r)) (2^d) ≤ 48*2^d := by
  have h := FutureMinima.noDrop (d+1) r (by omega)
  rw [Nat.pow_succ] at h
  apply Nat.le_trans _ (Nat.le_trans h (by omega))
  apply Nat.mul_le_mul_left
  rw [Nat.mul_two]
  apply Nat.le_trans _ (subinterval _ _ _)
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases s : (2^d+i)%3≠0 ∧ Check (2^d+i) (126*r)
  · have b : 2^d+i≤CrossScale.run (2^d+i) (9*(14*r)) :=
      Nat.le_of_not_gt fun l => s.2 _ l (GateTest.unit _ _ s.1) 0 (by omega) _ (by omega) rfl
    simp [bit,s,b]
  · simp [bit,s]

theorem shell (d r : Nat) (g : 126*r≤d) :
    2^r*tally (fun i => Candidates (2^d+i)) (2^d) ≤ 48*2^d := by
  apply Nat.le_trans _ (checked d r g)
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases s : Candidates (2^d+i)
  · have l : d≤(2^d+i).log2 := (Nat.le_log2 (by have := Nat.two_pow_pos d;omega)).mpr (by omega)
    have u := s.1
    unfold Four at u
    have e : (2^d+i)%3≠0 := by omega
    have c := restrict s.2 (Nat.le_trans g l)
    simp [bit,s,e,c]
  · simp [bit,s]

theorem criterion :
    (∀ x, 0<x → Converges x) ↔ ∀ a, Candidates a → ∃ n>a.log2, ¬Check a n := by
  rw [GuardTwo.criterion]
  constructor
  · intro h a s
    obtain ⟨n,b⟩ := h a s.1
    exact ⟨n,Nat.lt_of_not_ge fun l => b (restrict s.2 l),b⟩
  · intro h a f
    by_cases p : Check a a.log2
    · obtain ⟨n,_,v⟩ := h a ⟨f,p⟩
      exact ⟨n,v⟩
    · exact ⟨a.log2,p⟩

end GuardSparse
