import CapPrefixSide
import CapResidueTotal

/-! For a prescribed target and forbidden parent, fix two initial
inverse exponents before choosing the modulus and exceptional classes. -/
namespace CapSafe
open Finset UnitBudgetWords UnitTail UnitWord CapPrefix CapSix
open StreamEdge (rho)
noncomputable section
open scoped Classical

def error (n M : ℕ) (E : Finset ℕ) :=
  (9*(n:ℝ)+1)*(E.card * (4*(2:ℝ)^500/M + (2:ℝ)^500/3^(n/8))) + (1/2:ℝ)^n

def good (A : Finset (List ℕ)) (y M : ℕ) (E : Finset ℕ) :=
  A.filter fun w => legal y w ∧ endpoint y w % M ∉ E

theorem split (A : Finset (List ℕ)) (y M : ℕ) (E : Finset ℕ) :
    op (good A y M E) (rho 0) y + op (CapResidue.bad A y M E) (rho 0) y = op A (rho 0) y := by
  unfold good CapResidue.bad op
  rw [sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases h : legal y w
  · by_cases k : endpoint y w % M ∈ E <;> simp [h,k]
  simp [kernel,h]

theorem keep {n i V z M : ℕ}
    (l : 32 ≤ i) (a : n=UnitBudget.depth i ∨ n=UnitBudget.depth i+1)
    (h : 1/4 ≤ op (table V i n) (rho 0) z)
    (E : Finset ℕ) (p : 0<M) (q : error n M E ≤ 1/8) :
    1/8 ≤ op (good (table V i n) z M E) (rho 0) z := by
  have b := (CapResidue.total (V:=V) (y:=z) E p l a).trans q
  linarith only [h,b,split (table V i n) z M E]

def Safe (A : Finset (List ℕ)) (n V e d y M : ℕ) (E : Finset ℕ) : Prop :=
  A ⊆ cube (n+2) V ∧ ∀ w ∈ A, (∃ v, w=e::d::v) ∧ legal y w ∧ endpoint y w % M ∉ E

theorem clean {y e d z n V M : ℕ} {A : Finset (List ℕ)}
    (h : valid y e) (l : 1 ≤ d) (g : 2^d*root y e=3*z+1)
    (b : 6 ≤ V) (t : d ≤ V) (s : A ⊆ cube n V) (E : Finset ℕ) :
    Safe (front e d (good A z M E)) n V e d y M E := by
  obtain ⟨p,q,_,_,_,_,a,_⟩ := h
  refine ⟨sub p (q.trans b) (sub l t ((filter_subset ..).trans s)),?_⟩
  intro w hw
  obtain ⟨v,hv,rfl,j⟩ := pull g hw
  obtain ⟨_,r,u⟩ := mem_filter.mp hv
  refine ⟨⟨v,rfl⟩,?_,by rw [j]; exact u⟩
  have f : endpoint y [e,d] = z := by
    change (2^d*root y e - 1)/3=z
    rw [g]
    omega
  apply (RecordSplit.legal_append y [e,d] v).mpr
  refine ⟨?_,by rw [f]; exact r⟩
  change 0<d ∧ 2^d*root y e%3=1 ∧ 0<e ∧ 2^e*y%3=1 ∧ True
  exact ⟨l,by rw [g]; omega,p,by rw [a]; omega,trivial⟩

theorem uniform :
    ∃ c : ℝ, 0<c ∧ ∃ B m : ℕ, ∀ n ≥ m, ∀ V : ℕ, B*(n+1)^2 ≤ 2^V →
      ∀ y : ℕ, y%2=1 → ¬3∣y → ∀ x : ℕ,
        ∃ e d : ℕ, valid y e ∧ root y e ≠ x ∧ 1 ≤ d ∧ d ≤ 2*3^m ∧
          ∀ M : ℕ, 0<M → ∀ E : Finset ℕ, error n M E ≤ 1/8 →
            ∃ A : Finset (List ℕ), Safe A n V e d y M E ∧ c ≤ op A (rho 0) y := by
  obtain ⟨m,a,B,h⟩ := cylinder
  let D := max 6 (2*3^m)
  refine ⟨coeff m * (1/8),mul_pos (coeff_pos _) (by norm_num),max B (2^D),m,?_⟩
  intro n hn V v y o u x
  obtain ⟨p,b⟩ := CapCylinder.cutoff v
  obtain ⟨i,l,j,r⟩ := h n V p n hn le_rfl
  obtain ⟨e,d,z,t,k,s,w,f,g⟩ := CapPrefix.lift o u x m a
  refine ⟨e,d,t,k,s,w,?_⟩
  intro M q E R
  let A := table V i n
  have sub : A ⊆ cube n V := filter_subset ..
  exact ⟨_,clean t s g ((le_max_left ..).trans b) (w.trans ((le_max_right ..).trans b)) sub E,
    (mul_le_mul_of_nonneg_left (keep l j (r z f) E q R) (coeff_pos m).le).trans
      (transfer t s w g _)⟩

#print axioms clean
#print axioms uniform
end
end CapSafe

