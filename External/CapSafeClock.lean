import CapSafe

/-! Choose both the initial exponents and the total clock before
any exceptional residue classes are specified. -/
namespace CapSafe
open Finset UnitTail UnitWord CapPrefix UnitBudgetWords CapChoice CapSix
open StreamEdge (rho)
noncomputable section
open scoped Classical

theorem single {n i V z M d : ℕ} (l : 32 ≤ i)
    (a : n=UnitBudget.depth i ∨ n=UnitBudget.depth i+1)
    (E : Finset ℕ) (p : 0<M) :
    op (CapResidue.bad (fixed (table V i n) d) z M E) (rho 0) z ≤
      E.card * (4*(2:ℝ)^500/M + (2:ℝ)^500/3^(n/8)) := by
  have q := CapResidue.clocks (A:=fixed (table V i n) d) (y:=z) E {d} p
    (by positivity : (0:ℝ)≤4*2^500) (by positivity : (0:ℝ)≤2^500/3^(n/8))
    (fun w hw => mem_singleton.mpr (mem_filter.mp hw).2)
    (fun w hw => shape l a (mem_filter.mp hw).1)
  simpa using q

theorem choose {n i V z : ℕ}
    (l : 32 ≤ i) (a : n=UnitBudget.depth i ∨ n=UnitBudget.depth i+1)
    (h : 1/4 ≤ op (table V i n) (rho 0) z) :
    ∃ d : ℕ, n ≤ d ∧ d ≤ 10*n ∧ ∀ M : ℕ, 0<M → ∀ E : Finset ℕ, error n M E ≤ 1/8 →
      (1/8)/(9*(n:ℝ)+1) ≤ op (good (fixed (table V i n) d) z M E) (rho 0) z := by
  have sub : table V i n ⊆ cube n V := filter_subset ..
  obtain ⟨d,t,r,b⟩ := CapFloor.linear_clock sub z
  refine ⟨d,t,r,?_⟩
  intro M p E e
  have s := single (V:=V) (z:=z) (d:=d) l a E p
  have g := mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ 9*n+1)
  rw [←split (fixed _ d) z M E] at b
  rw [div_le_iff₀ (by positivity)]
  unfold error at e
  generalize (2:ℝ)^500 = C at g e
  linarith only [g,h,b,e]

theorem common :
    ∃ c : ℝ, 0<c ∧ ∃ B m : ℕ, ∀ n ≥ m, ∀ V : ℕ, B*(n+1)^2 ≤ 2^V →
      ∀ y : ℕ, y%2=1 → ¬3∣y → ∀ x : ℕ,
        ∃ e d s : ℕ, valid y e ∧ root y e ≠ x ∧ 1 ≤ d ∧ d ≤ 2*3^m ∧
          n ≤ s ∧ s ≤ 10*n ∧ ∀ M : ℕ, 0<M → ∀ E : Finset ℕ, error n M E ≤ 1/8 →
            ∃ A : Finset (List ℕ), Safe A n V e d y M E ∧
              (∀ w ∈ A, w.sum = e+d+s) ∧ c/(9*(n:ℝ)+1) ≤ op A (rho 0) y := by
  obtain ⟨m,a,B,h⟩ := cylinder
  let D := max 6 (2*3^m)
  refine ⟨coeff m * (1/8),mul_pos (coeff_pos _) (by norm_num),max B (2^D),m,?_⟩
  intro n hn V v y o u x
  obtain ⟨p,b⟩ := CapCylinder.cutoff v
  obtain ⟨i,l,j,r⟩ := h n V p n hn le_rfl
  obtain ⟨e,d,z,t,k,s,w,f,g⟩ := CapPrefix.lift o u x m a
  obtain ⟨q,i1,i2,Y⟩ := choose l j (r z f)
  refine ⟨e,d,q,t,k,s,w,i1,i2,?_⟩
  intro M P E R
  let A := fixed (table V i n) q
  have sub : A ⊆ cube n V := (filter_subset ..).trans (filter_subset ..)
  refine ⟨_,clean t s g ((le_max_left ..).trans b) (w.trans ((le_max_right ..).trans b)) sub E,?_,?_⟩
  · intro W H
    obtain ⟨v,hv,rfl,_⟩ := pull g H
    have e : v.sum=q := (mem_filter.mp (mem_filter.mp hv).1).2
    simp only [List.sum_cons,e,add_assoc]
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (Y M P E R) (coeff_pos m).le).trans (transfer t s w g _)

#print axioms single
#print axioms choose
#print axioms common
end
end CapSafe

