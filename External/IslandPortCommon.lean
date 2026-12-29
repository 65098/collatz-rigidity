-- Lean 4.30.0-rc2. The common-depth cost of discarding wide sources.
import IslandPortLines
namespace IslandPortCommon
open IslandPortAverage (paths)
open IslandPortMean IslandPortTower IslandLadderLog IslandRestart
open StripClock Classical
noncomputable section

def Wide (x D : ℕ) := ∃ i j, First D x i ∧ First D (x+1) j ∧ ¬ Good x D i j

theorem single {h x : ℕ} (m : Ready h) (g : src h x) :
    16*((Finset.range (h-7*step h)).filter (Wide x)).card ≤ h := by
  have p : 0<step h := by unfold step;positivity
  have l := m.1
  have r : h-7*step h+7*step h≤h := by omega
  obtain ⟨T,t,u⟩ := paths (x:=x) (fun w => g.2 (.inl w)) p r
  obtain ⟨U,v,w⟩ := paths (x:=x+1) (fun z => g.2 (.inr z)) p r
  apply le_trans _ (count t v u w)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro D q
  obtain ⟨e,i,j,f,b,z⟩ := Finset.mem_filter.mp q
  have a := t D (Finset.mem_range.mp e).le
  have c := v D (Finset.mem_range.mp e).le
  have A := le_antisymm (first_le a f le_rfl) (first_le f a le_rfl)
  have B := le_antisymm (first_le c b le_rfl) (first_le b c le_rfl)
  exact Finset.mem_filter.mpr ⟨e,by rw [A,B];exact z⟩

def lost (S : Finset ℕ) (D : ℕ) := (S.filter fun x => Wide x D).card
theorem total {h : ℕ} (m : Ready h) (S : Finset ℕ) (g : ∀ x∈S, src h x) :
    16*(∑ D ∈ Finset.range (h-7*step h), lost S D) ≤ S.card*h := by
  have e (D : ℕ) : lost S D=∑ x ∈ S, if Wide x D then 1 else 0 := by
    rw [← Finset.sum_filter];simp [lost]
  simp_rw [e]
  rw [Finset.sum_comm,Finset.mul_sum]
  conv_rhs => rw [← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x q
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  exact single m (g x q)

theorem few {h : ℕ} (m : Ready h) (S : Finset ℕ) (g : ∀ x∈S, src h x) :
    8*((Finset.range (h-7*step h)).filter fun D => S.card<2*lost S D).card≤h := by
  let F := (Finset.range (h-7*step h)).filter fun D => S.card<2*lost S D
  by_cases a : S.card=0
  · have e : S=∅ := Finset.card_eq_zero.mp a
    simp [e,lost]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero a)
  rw [mul_comm h]
  apply le_trans _ (total m S g)
  change 8*F.card*S.card≤_
  rw [mul_assoc,← smul_eq_mul F.card,← Finset.sum_const]
  apply le_trans _ (Nat.mul_le_mul_left 16
    (Finset.sum_le_sum_of_subset (show F ⊆ _ from Finset.filter_subset _ _)))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d q
  have r : S.card<2*lost S d := (Finset.mem_filter.mp q).2
  omega
#print axioms few
end
end IslandPortCommon
