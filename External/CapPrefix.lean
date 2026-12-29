import CapGood

/-! Retain the actual good prefix in the final capped word table.
The resulting loss is exactly the residual applied to that prefix. -/
namespace CapPrefix
open Finset UnitWord UnitTail UnitBudget UnitBudgetWords UnitBudgetPrice UnitBudgetJoin
open StreamEdge (rho)
noncomputable section

def table (V i n : ℕ) := (cube n V).filter fun w => w.take i ∈ CapGood.A V i

theorem tails_eq {V i n : ℕ} {a : List ℕ} (p : i ≤ n) (h : a ∈ CapGood.A V i) :
    tails (table V i n) a = cube (n-i) V := by
  obtain ⟨la,qa⟩ := mem_cube.mp (mem_inter.mp h).2
  ext w
  rw [mem_tails,table,mem_filter,mem_cube,mem_cube,List.length_append,la]
  constructor
  · rintro ⟨⟨l,q⟩,_⟩
    exact ⟨by omega,fun z hz => q z (List.mem_append_right _ hz)⟩
  rintro ⟨l,q⟩
  exact ⟨⟨by omega,fun z hz => (List.mem_append.mp hz).elim (qa z) (q z)⟩,
    by rwa [←la,List.take_left,la]⟩

theorem residual (V i n y : ℕ) (p : i ≤ n) :
    op (CapGood.A V i) (rho (n-i)) y - op (table V i n) (rho 0) y =
      op (CapGood.A V i) (CapResidual.R 0 (n-i) V) y := by
  rw [UnitBudgetJoin.group (A:=table V i n) (m:=i) (P:=CapGood.A V i)
    (fun a ha => (CapGood.form V i a ha).1) (fun w hw => (mem_filter.mp hw).2)]
  unfold op
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [tails_eq p ha]
  unfold kernel
  split
  · rw [CapResidual.R,zero_add,mul_sub]; rfl
  · rw [sub_zero]

theorem fill (V i : ℕ) (l : 32 ≤ i) (n : ℕ) (a : n = depth i ∨ n = depth i + 1)
    (y : ℕ) : CapGood.G V i y -
      (price (charge 500) i + fee 500 i * ((↑(n-i):ℝ)*(1/2:ℝ)^V)) ≤
        op (table V i n) (rho 0) y := by
  have t : 8*(n-i) ≤ i ∧ k i ≤ n-i ∧ i ≤ n := by
    unfold depth k at *
    omega
  have e := CapGood.changeDepth V i (n-i) l t.1 t.2.1 y
  have b := (residual V i n y t.2.2).le.trans
    (CapResidual.cost (CapGood.form V i) (by rw [zero_add]; exact t.1) y)
  linarith only [e,b,mix_le 500 i]

#print axioms residual
#print axioms fill
end
end CapPrefix
