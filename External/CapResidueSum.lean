import CapResidue
import CapLinear

/-! Accumulation of a residue loss over a finite collection of shortcut clocks. -/
namespace CapResidue
open Finset UnitWord UnitBudgetWords UnitTail StreamEdge Classical
noncomputable section
variable {n y M V : ℕ} {C F : ℝ} {A : Finset (List ℕ)}

def bad (A : Finset (List ℕ)) (y M : ℕ) (E : Finset ℕ) :=
  A.filter fun w => endpoint y w % M ∈ E

theorem clocks (E D : Finset ℕ) (m : 0<M) (c : 0≤C) (f : 0≤F)
    (z : ∀ w ∈ A, w.sum ∈ D)
    (h : ∀ w ∈ A, legal y w → w.length=n ∧
      0 ≤ (y:ℝ)-factor n w.sum * endpoint y w ∧ (y:ℝ)-factor n w.sum * endpoint y w ≤ C ∧
      factor n w.sum ≤ F) :
    op (bad A y M E) (rho 0) y ≤ D.card * (E.card * (C/M + F)) := by
  unfold op
  rw [←sum_fiberwise_of_maps_to (s:=bad A y M E) (g:=List.sum) (t:=D)
    (fun w hw => z w (mem_filter.mp hw).1),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro d _
  let T := (bad A y M E).filter fun w => w.sum=d
  let U := T.filter (legal y)
  have p (w) (hw : w ∈ U) := h w (mem_filter.mp (mem_filter.mp
    (show w ∈ T from (mem_filter.mp hw).1)).1).1 (mem_filter.mp hw).2
  have q (w) (hw : w ∈ U) : w.sum=d := (mem_filter.mp (mem_filter.mp hw).1).2
  have a : (∑ w ∈ T, kernel w (rho 0) y) = ∑ _w ∈ U, factor n d := by
    unfold U
    conv => rhs; rw [sum_filter]
    apply sum_congr rfl
    intro w hw
    by_cases l : legal y w
    · have u : w ∈ U := mem_filter.mpr ⟨hw,l⟩
      rw [kernel,if_pos l,if_pos l,PeriodPath.init,mul_one,(p w u).1,q w u]
    simp [kernel,l]
  rw [a]
  rcases U.eq_empty_or_nonempty with t|⟨v,t⟩
  · rw [t,sum_empty]; positivity
  have g := gap (A:=U) (n:=n) (y:=y) (d:=d) E m c (by
    intro w hw
    rw [←q w hw]
    exact ⟨(mem_filter.mp hw).2,(p w hw).1,rfl,(p w hw).2.1,(p w hw).2.2.1⟩)
  rw [filter_eq_self.mpr (by
    intro w hw
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).1).1).2)] at g
  have r := (p v t).2.2.2
  rw [q v t] at r
  exact g.trans (mul_le_mul_of_nonneg_left (add_le_add_right r _) (by positivity))

theorem linear (E : Finset ℕ) (m : 0<M) (c : 0≤C) (f : 0≤F)
    (s : A ⊆ cube n V)
    (h : ∀ w ∈ A, legal y w → w.length=n ∧
      0 ≤ (y:ℝ)-factor n w.sum * endpoint y w ∧ (y:ℝ)-factor n w.sum * endpoint y w ≤ C ∧
      factor n w.sum ≤ F) :
    op (bad A y M E) (rho 0) y ≤ (9*(n:ℝ)+1) * (E.card * (C/M + F)) + (1/2:ℝ)^n := by
  have b := CapFloor.reduce (show bad A y M E ⊆ cube n V from (filter_subset ..).trans s) y
  apply b.trans
  apply add_le_add_left
  let T := A.filter fun w => w.sum ≤ 10*n
  have r := clocks (A:=T) E (Icc n (10*n)) m c f (by
    intro w hw
    obtain ⟨a,l⟩ := mem_filter.mp hw
    obtain ⟨e,p⟩ := mem_cube.mp (s a)
    exact mem_Icc.mpr ⟨e ▸ (CapChoice.span p).1,l⟩)
    (fun w hw => h w (mem_filter.mp hw).1)
  rw [Nat.card_Icc,show 10*n+1-n=9*n+1 by omega] at r
  push_cast at r
  have eq : (bad A y M E).filter (fun w => w.sum ≤ 10*n) = bad T y M E := by
    ext w
    simp [T,bad,and_assoc,and_comm,and_left_comm]
  rwa [eq]

#print axioms linear
#print axioms clocks
end
end CapResidue
