import CapPrefix
import CapBudget
import CapCylinder

/-! Preserve the controlled prefix table through the final extension.
One prefix length works simultaneously on the entire chosen cylinder. -/
namespace CapPrefix
open Finset UnitBudget UnitBudgetPrice UnitWord CapBudget UnitBudgetWords
open StreamEdge (rho)
noncomputable section

theorem positive (table : ℕ → ℕ → ℕ → Finset (List ℕ))
    (finish : ∀ V i : ℕ, 32 ≤ i → ∀ n, n = depth i ∨ n = depth i + 1 → ∀ y,
      CapGood.G V i y - (price (charge 500) i + fee 500 i * ((↑(n-i):ℝ)*(1/2:ℝ)^V)) ≤
      op (table V i n) (rho 0) y) :
    ∃ m a B : ℕ, ∀ N V : ℕ, B*(N+1)^2 ≤ 2^V → ∀ n ≥ m, n ≤ N →
      ∃ i ≥ 32, (n = depth i ∨ n = depth i + 1) ∧
      ∀ y : ℕ, y ≡ a [MOD 3^m] → 1/4 ≤ op (table V i n) (rho 0) y := by
  obtain ⟨M,l,t⟩ := CapBudget.select (charge 500)
  obtain ⟨a,_,g⟩ := pick (UnitWord.initial M)
  obtain ⟨D,b⟩ := exists_nat_gt (8 * flat 500)
  let B := max (2^(3*M+500)) D
  have hB : 8*flat 500 ≤ B := b.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨depth M,a,B,?_⟩
  intro N V h n hn u
  obtain ⟨s,e⟩ := scale (le_max_left (2^(3*M+500)) D) hB h
  obtain ⟨i,hi,r,_,q⟩ := locate hn
  have d : i ≤ n := by unfold depth at r; omega
  have v : n = depth i ∨ n = depth i + 1 := by unfold depth at r ⊢; omega
  refine ⟨i,l.trans hi,v,?_⟩
  intro y hy
  have start : 1/2 ≤ CapGood.G V M y := by rw [CapGood.initial s,UnitWord.stable 500 M y a hy]; exact g
  have p := t i hi
  rw [sum_range_succ] at p
  have c := telescope (CapGood.transition V) l y hi
  rw [sum_add_distrib,sum_add_distrib] at c
  have m : 0 ≤ ∑ j ∈ range M, fee 500 j * (1/2:ℝ)^V :=
    sum_nonneg fun j _ => mul_nonneg (fee_pos ..).le (by positivity)
  linarith only [m,p,c,start,(total d u).trans e,finish V i (l.trans hi) n v y]


theorem cylinder :
    ∃ m a B : ℕ, ∀ N V : ℕ, B*(N+1)^2 ≤ 2^V → ∀ n ≥ m, n ≤ N →
      ∃ i ≥ 32, (n = depth i ∨ n = depth i + 1) ∧
      ∀ y : ℕ, y ≡ a [MOD 3^m] → 1/4 ≤ op (table V i n) (rho 0) y :=
  positive table fill

#print axioms positive
#print axioms cylinder
end
end CapPrefix

