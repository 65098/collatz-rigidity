-- Lean 4.30.0-rc2. Compile Q1_SparseRun and Q1_FinalVisit first.
import Q1SparseRun
import Q1FinalVisit
namespace Q1Retention
open CrossScale Finset Q1FinalVisit
noncomputable section

def oddPart (x : ℕ) : ℕ :=
  if 0<x ∧ x%2=0 then oddPart (x/2) else x
termination_by x
decreasing_by omega

theorem od (x : ℕ) (a : x%2=1) : oddPart x=x := by
  rw [oddPart,if_neg (by omega)]

theorem ev (x : ℕ) : oddPart (2*x)=oddPart x := by
  by_cases e : x=0
  · simp [e]
  conv => lhs; rw [oddPart, if_pos (by omega)]
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem description (x : ℕ) (p : 0<x) :
    0<oddPart x ∧ oddPart x % 2 = 1 ∧ ∃ d, run x d = oddPart x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases b : x%2=0
    · have z : x=2*(x/2) := by omega
      have u : oddPart x = oddPart (x/2) := (congrArg oddPart z).trans (ev _)
      obtain ⟨l,r,d,e⟩ := ih (x/2) (by omega) (by omega)
      rw [u]
      refine ⟨l,r,1+d,?_⟩
      rw [Clock24.shifted,show run x 1=x/2 by simp [run,T,b],e]
    · have q : x%2=1 := by omega
      rw [od x q]
      exact ⟨p,q,0,rfl⟩

def S (x : ℕ) := oddPart (T x)
theorem tpos (x : ℕ) (p : 0<x) : 0<T x := by unfold T; split <;> omega

theorem reach (x : ℕ) (p : 0<x) (i : ℕ) :
    ∃ d, i≤d ∧ run x d=S^[i] x := by
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨d,b,e⟩ := ih
    obtain ⟨k,w⟩ := (description _ (tpos _ (Q1SparseRun.positive x p d))).2.2
    refine ⟨d+1+k,by omega,?_⟩
    rw [Clock24.shifted, run, w, Function.iterate_succ_apply', ←e]
    rfl

theorem orbitPos (x : ℕ) (p : 0<x) (i : ℕ) : 0<S^[i] x := by
  obtain ⟨d,_,e⟩ := reach x p i
  rw [←e]
  exact Q1SparseRun.positive x p d

theorem inj {x : ℕ} (p : 0<x) (u : Function.Injective (run x)) :
    Function.Injective (fun i => S^[i] x) := by
  have no {i j : ℕ} (l : i<j) (e : S^[i] x=S^[j] x) : False := by
    obtain ⟨d,_,a⟩ := reach x p i
    obtain ⟨k,m,b⟩ := reach _ (orbitPos x p i) (j-i)
    rw [←Function.iterate_add_apply, Nat.sub_add_cancel l.le] at b
    have c : run x (d+k)=run x d := by rw [Clock24.shifted,a,b,e]
    have := u c
    omega
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => no h e.symm) (le_of_not_gt fun h => no h e)

def w (x : ℕ) : ℝ := 1-1/(3*(x:ℝ)+1)
def weight (x n : ℕ) := ∏ i ∈ range n, w (S^[i] x)
open Classical in
def avoids (G : Finset ℕ) (x n : ℕ) : Prop := ∀ i : ℕ, 0 < i → i ≤ n → S^[i] x ∉ G

theorem low_one (x : ℕ) (p : 0<x) :
    Real.exp (-((1:ℝ)/x)/3) ≤ w x := by
  have q : (0:ℝ)<x := by exact_mod_cast p
  rw [neg_div, Real.exp_neg, w, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e : (0:ℝ) ≤ 1-1/(3*(x:ℝ)+1) := sub_nonneg.mpr (div_le_self (by norm_num) (by simp))
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1/(x:ℝ))/3)) e
  apply le_trans _ h
  apply le_of_eq
  field_simp
  ring

theorem retained {x : ℕ} (p : 0<x) (n k : ℕ)
    (u : Set.InjOn (fun i => S^[i] x) ↑(range n))
    (h : ∀ i<n, k ≤ (S^[i] x).log2) :
    Real.exp (-Q1SparseRun.cost k /3) ≤ weight x n := by
  have b := Q1SparseRun.finite (x:=x) k ((range n).image fun i => S^[i] x) (by
    intro y m
    obtain ⟨i,f,rfl⟩ := mem_image.mp m
    obtain ⟨d,_,e⟩ := reach x p i
    exact ⟨orbitPos x p i,⟨d,e⟩,h i (mem_range.mp f)⟩)
  rw [sum_image u] at b
  apply le_trans _ (prod_le_prod
    (s:=range n) (f:=fun i => Real.exp (-((1:ℝ)/S^[i] x)/3))
    (g:=fun i => w (S^[i] x))
    (fun i _ => (Real.exp_pos _).le) (fun i _ => low_one _ (orbitPos x p i)))
  rw [←Real.exp_sum,←sum_div,sum_neg_distrib]
  exact Real.exp_le_exp.mpr (by linarith)

open Classical in
theorem exactScale (G : Finset ℕ) (n x : ℕ) (p : 0<x) (a : x%2=1) :
    scale oddPart G n x = if avoids G x n then weight x n else 0 := by
  classical
  have same (t y : ℕ) (b : 0<y) : scale oddPart G t y = scale oddPart G t (oddPart y) := by
    have e := od _ (description y b).2.1
    cases t <;> simp only [scale,e]
  induction n generalizing x with
  | zero => simp [scale,avoids,weight]
  | succ n ih =>
    have z : avoids G x (n+1) ↔ S x ∉ G ∧ avoids G (S x) n := by
      constructor
      · intro t
        refine ⟨t 1 (by omega) (by omega), ?_⟩
        intro i l m
        exact t (i+1) (by omega) (by omega)
      · rintro ⟨t,q⟩ i l m
        cases i with
        | zero => omega
        | succ i =>
          by_cases e : i=0
          · subst i; exact t
          exact q i (by omega) (by omega)
    have e : weight x (n+1) = weight (S x) n * w x := by
      unfold weight
      rw [Finset.prod_range_succ']
      simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    obtain ⟨c,d,_⟩ := description _ (tpos x p)
    rw [scale, od x a, same n _ (tpos x p), ih _ c d, z, e]
    change (if S x ∈ G then 0 else (if avoids G (S x) n then weight (S x) n else 0)*w x) = _
    split_ifs <;> first | rfl | simp_all

theorem never {x : ℕ} (p : 0<x) (a : x%2=1) (h : Function.Injective (run x))
    (G : Finset ℕ) {n : ℕ} (z : avoids G x n) :
    Real.exp (-Q1SparseRun.cost 0 /3) ≤ scale oddPart G n x := by
  rw [exactScale G n x p a, if_pos z]
  exact retained p n 0 (inj p h).injOn (fun _ _ => Nat.zero_le _)

#print axioms description
#print axioms inj
#print axioms retained
#print axioms exactScale
#print axioms never
end
end Q1Retention
