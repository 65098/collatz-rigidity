-- Lean 4.30.0-rc2. Same time block and same dyadic true clock gap.
import IslandPortVisitCut
namespace IslandPortVisitBand
open IslandPortVisitBill IslandPortVisitCut GuardSourceTower Classical
noncomputable section
def code (j y : ℕ) := (StripWidths.gap j y+1).log2
def colors (m : ℕ) := 2*m+3
def rank (m : ℕ) := 2^m/(colors m*(m+1)^2)

theorem enough {j y : ℕ} (l : 0<j) : code j y < colors (index j) := by
  have b : StripWidths.gap j y ≤ j+1 := by
    unfold StripWidths.gap AdjacentSmall.gap
    have := Competition.oddsBound y (j+1)
    have := Competition.oddsBound (y+1) (j+1)
    omega
  by_contra! h
  have z := (Nat.pow_le_pow_right (by decide : 0<2) h).trans
    (Nat.log2_self_le (n:=StripWidths.gap j y+1) (by omega))
  have t : j<2^(2*index j+2) :=
    (Nat.lt_log2_self (n:=j)).trans_le (Nat.pow_le_pow_right (by decide) (by unfold index;omega))
  unfold colors at z
  rw [show 2*index j+3=2*index j+2+1 by omega,pow_succ] at z
  omega

theorem price : Summable fun m => (colors m:ℝ)*rank m/2^m := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ IslandPortGrove.rents
  intro m
  unfold IslandPortGrove.rent
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have a : rank m * (colors m*(m+1)^2) ≤ 2^m := Nat.div_mul_le_self _ _
  rw [← mul_assoc,mul_comm (rank m) (colors m)] at a
  exact_mod_cast a

variable (S : ℕ → Finset ℕ)
def cleared (j : ℕ) := drop S code colors rank j
theorem paid (sub : ∀ j, S j ⊆ DepthPool.pool j) : Summable (mass (cleared S)) :=
  IslandPortVisitCut.paid S code colors rank sub price

def history (j y : ℕ) := visits (cell S code (index j) (code j y)) j y
theorem many {j y : ℕ} (v : y∈S j) (a : y∉cleared S j) :
    rank (index j) ≤ (history S j y).card := by
  by_cases t : j=0
  · subst j
    have e : rank (index 0)=0 := by decide
    rw [e];exact Nat.zero_le _
  by_contra! l
  exact a (Finset.mem_filter.mpr ⟨v,enough (by omega),l⟩)

theorem past {j y i : ℕ} (b : i∈history S j y) :
    i<j ∧ i∈block (index j) ∧ y%2^(i+1)∈S i ∧ code i (y%2^(i+1))=code j y := by
  obtain ⟨l,v⟩ := Finset.mem_filter.mp b
  obtain ⟨q,u,e⟩ := Finset.mem_filter.mp v
  exact ⟨Finset.mem_range.mp l,u,q,e⟩

theorem nested {j y i : ℕ} (b : i∈history S j y) :
    history S i (y%2^(i+1))=(history S j y).filter (fun t => t < i) := by
  obtain ⟨r,l,_,e⟩ := past S b
  unfold history
  rw [atBlock l,e]
  ext t
  simp only [visits,Finset.mem_filter,Finset.mem_range]
  by_cases u : t < i
  · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : t+1 ≤ i+1))]
    simp [u,u.trans r]
  simp [u]
#print axioms paid
#print axioms many
#print axioms nested
end
end IslandPortVisitBand
