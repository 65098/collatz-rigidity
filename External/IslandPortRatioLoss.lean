-- Lean 4.30.0-rc2. Every list of target bits induces a quantitative clock obstruction.
import IslandPortRatioDefect
namespace IslandPortRatioLoss
open IslandPortRatioDefect IslandPortRatioWindows IslandPortRatioTicks IslandPortRatioRich
open GuardLinkFan Finset Classical
noncomputable section
variable {n : ℕ} {P : ℕ → Port n} {V A : Finset ℕ} {K H : ℕ}
def fail (P : ℕ → Port n) (K H : ℕ) (A : Finset ℕ) (v w : ℕ) :=
  ¬A⊆windows (links (P v) (P w) K H) n
def conflict (P : ℕ → Port n) (K H : ℕ) (A : Finset ℕ) (v w : ℕ) :=
  v=w ∨ fail P K H A v w ∨ fail P K H A w v
def missing (P : ℕ → Port n) (K H : ℕ) (A V : Finset ℕ) :=
  ∑ v∈V, ((V.erase v).filter fun w => fail P K H A v w ∨ fail P K H A w v).card

theorem energy (b : A⊆Ico K H)
    (u : ∀ W⊆V,W.card*2^(ticks P W K H).card≤2^(H-K)) :
    V.card^2*2^A.card ≤ 2^(H-K)*(V.card+missing P K H A V) := by
  let E := conflict P K H A
  have m : mass E V=V.card+missing P K H A V := by
    unfold mass missing
    have h1 : V.card=∑ _v∈V, (1:ℕ) := by simp
    conv_rhs => lhs;rw [h1]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v t
    have d : nb E V v=insert v ((V.erase v).filter fun w => fail P K H A v w ∨ fail P K H A w v) := by
      ext w
      simp only [nb,E,conflict,mem_insert,mem_filter,mem_erase]
      by_cases a : w=v
      · subst w;simp [t]
      simp [a,Ne.symm a]
    rw [d,card_insert_of_notMem (by simp),add_comm]
  have r : V.card^2≤(2^(H-K)/2^A.card)*mass E V := by
    apply turan E (fun _ => .inl rfl) (by unfold E conflict;intros; tauto)
    intro W t e
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    have c : A⊆ticks P W K H := by
      intro x o
      exact test.mpr ⟨(mem_Ico.mp (b o)).1,(mem_Ico.mp (b o)).2,
        fun v i w j k => by
          by_contra z
          exact k (e v i w j (.inr (.inl (fun q => z (q o)))))⟩
    exact (Nat.mul_le_mul_left W.card (Nat.pow_le_pow_right (by decide) (card_le_card c))).trans (u W t)
  rw [m] at r
  apply (Nat.mul_le_mul_right _ r).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
#print axioms energy
end
end IslandPortRatioLoss
