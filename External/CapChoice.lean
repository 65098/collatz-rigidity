import CapCylinder

/-! One total exponent after excluding a prescribed immediate parent.
The chosen time is allowed to depend on the target and on the parent. -/
namespace CapChoice
open Finset UnitWord UnitBudgetWords StreamEdge UnitTail CapCylinder
noncomputable section

theorem span {V : ℕ} {w : List ℕ} (h : ∀ a ∈ w, 0<a ∧ a ≤ V) :
    w.length ≤ w.sum ∧ w.sum ≤ w.length*V := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have u := h a (by simp)
    have t := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons,List.sum_cons,add_mul,one_mul]
    omega

def fixed (A : Finset (List ℕ)) (d : ℕ) := A.filter (fun w => w.sum=d)

theorem clock {A : Finset (List ℕ)} {n V : ℕ} (s : A ⊆ cube n V) (l : 1 ≤ V) (y : ℕ) :
    ∃ d : ℕ, n ≤ d ∧ d ≤ n*V ∧
      op A (rho 0) y ≤ (((n*V+1-n:ℕ):ℝ) * op (fixed A d) (rho 0) y) := by
  have t : n ≤ n*V := Nat.le_mul_of_pos_right _ l
  let F := fun d => op (fixed A d) (rho 0) y
  obtain ⟨d,h,m⟩ := exists_max_image (Icc n (n*V)) F (nonempty_Icc.mpr t)
  have u : ∀ w ∈ A, w.sum ∈ Icc n (n*V) := by
    intro w hw
    obtain ⟨e,p⟩ := mem_cube.mp (s hw)
    rw [←e]
    exact mem_Icc.mpr (span p)
  refine ⟨d,(mem_Icc.mp h).1,(mem_Icc.mp h).2,?_⟩
  have b := sum_le_sum m
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc] at b
  rw [op,←sum_fiberwise_of_maps_to (g:=List.sum) (t:=Icc n (n*V)) u]
  exact b

theorem side {c : ℝ} {B n V y : ℕ} (f : Floor c B) (b : 2^6 ≤ B)
    (l : B*(n+1)^2 ≤ 2^V) (o : y%2=1) (u : ¬3∣y) (x : ℕ) :
    ∃ e d : ℕ, CapSix.valid y e ∧ CapSix.root y e ≠ x ∧
      n+1 ≤ d ∧ d ≤ (n+1)*V ∧
      (3/64*c)/(((n+1)*V+1-(n+1):ℕ):ℝ) ≤ op (fixed (branch n V e) d) (rho 0) y := by
  obtain ⟨e,a,g,s,h⟩ := avoid f b l o u x
  have v : 6 ≤ V := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (b.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l))
  obtain ⟨d,m,t,q⟩ := clock s (by omega) y
  refine ⟨e,d,a,g,m,t,?_⟩
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < (n+1)*V+1-(n+1) by omega)),mul_comm (op _ _ _)]
  exact h.trans q

#print axioms clock
#print axioms side
end
end CapChoice
