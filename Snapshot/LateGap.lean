import MovingCeiling
namespace LateGap
open MovingCeiling ClockProgress FoldShell OddCharge WordCover CrossScale
open Classical

noncomputable def rest (x U y : Nat) := bit (live y=1 ∧ ¬Late x U y)

theorem permanentLate {x U y : Nat} (free : Free x) (h : Late x U y) : live y=1 := by
  obtain ⟨d,s,t,_,f⟩ := h
  have p : Visitor x (run y d) s (run y d) := ⟨⟨t,f.1⟩,0,rfl⟩
  have a := (permanent free p).1
  unfold live at a ⊢
  rw [reach y d]
  exact a

theorem partition {x : Nat} (free : Free x) (U b N : Nat) :
    sum live b N = sum (rest x U) b N + sum (fun y => bit (Late x U y)) b N := by
  unfold sum
  rw [← TripleAverage.add]
  apply Competition.sumEq
  intro i _
  by_cases p : Late x U (b+i)
  · simp [rest,bit,p,permanentLate free p]
  · unfold rest
    unfold live
    split <;> simp [bit,p]

-- A common lower bound on all late tails is incompatible with a fixed cutoff.
-- This uses interval counts only, without any external density axiom.
theorem gap {x : Nat} (free : Free x) (B : Nat) :
    ∃ U, ∀ b N c, N>0 → N ≤ c*sum live b N →
      2*c*sum (fun y => bit (Avoid B y)) b N < N →
      N < 2*c*sum (rest x U) b N := by
  obtain ⟨U,f⟩ := shell free B
  refine ⟨U,?_⟩
  intro b N c _ h g
  rw [partition free U,Nat.mul_add] at h
  have v := Nat.mul_le_mul_left (2*c) (f b N)
  rw [Nat.mul_assoc] at g v ⊢
  rw [Nat.mul_assoc] at v
  omega

#print axioms partition
#print axioms gap
end LateGap
