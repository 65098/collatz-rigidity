-- Lean 4.30.0-rc2. Integrated PeriodSpine, Q1Retention.
import PeriodSpine
namespace Q3FiniteTree
open Finset CrossScale PeriodMoment Q1Retention PeriodSpine
noncomputable section

theorem along (n a b : ℕ) (p : a≤b) (q : oddPart b=oddPart a) :
    v n b ≤ v n a ∧ (a<b → 2*a≤b) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases t : a=b
    · subst b; exact ⟨le_rfl,fun u => by omega⟩
    have u : b%2=0 := by
      by_contra r
      rw [od b (by omega)] at q
      have := (strip n a).2
      omega
    have w : oddPart (b/2)=oddPart a := by
      rw [←ev,show 2*(b/2)=b by omega,q]
    have l : a≤b/2 := by
      by_contra! f
      have g := (ih a (by omega) (b/2) f.le w.symm).2 f
      omega
    have e := PeriodPath.even n (b/2)
    rw [show 2*(b/2)=b by omega] at e
    exact ⟨e.trans (ih _ (by omega) a l w).1,fun _ => by omega⟩

theorem row (n y : ℕ) (B : Finset ℕ)
    (p : ∀ z∈B, z%2=1 ∧ y≤T z ∧ S z=oddPart y) :
    ∑ z∈B, w z * v n z ≤ v (n+1) y := by
  induction B using Finset.strongInductionOn generalizing y with
  | _ B ih =>
    obtain e|e := B.eq_empty_or_nonempty
    · rw [e,sum_empty];exact v_nonneg _ _
    let a := B.min' e
    have A : a∈B := min'_mem B e
    obtain ⟨o,l,s⟩ := p a A
    have h := ih (B.erase a) (erase_ssubset A) (2*T a) (by
      intro b r
      obtain ⟨d,u⟩ := mem_erase.mp r
      obtain ⟨i,_,j⟩ := p b u
      have k : a≤b := min'_le _ _ u
      have t : T a<T b := by unfold T; split <;> split <;> omega
      exact ⟨i,(along n _ _ t.le (j.trans s.symm)).2 t,by rw [ev];exact j.trans s.symm⟩)
    have g := PeriodPath.odd n a o
    have f : Q1PortBudget.stepWeight a = w a := by
      rw [Q1PortBudget.stepWeight,if_neg (by omega),w]
      field_simp
      ring
    rw [f] at g
    rw [←add_sum_erase _ _ A]
    exact (add_le_add le_rfl h).trans (g.trans (along _ _ _ l s).1)

theorem tree (x j : ℕ) (A : Finset ℕ) (o : x%2=1)
    (p : ∀ z∈A, z%2=1 ∧ S^[j] z=x) :
    ∑ z∈A, weight z j / (z:ℝ) ≤ v j x := by
  induction j generalizing x A with
  | zero =>
    obtain e|e := A.eq_empty_or_nonempty
    · rw [e,sum_empty];exact v_nonneg _ _
    obtain ⟨a,b⟩ := e
    have h : A={x} := by
      ext z
      rw [mem_singleton]
      exact ⟨fun u => (p z u).2,fun t => (show a=z from
        (show a=x from (p a b).2).trans t.symm) ▸ b⟩
    simp [h,weight,v,PeriodPath.init]
  | succ j ih =>
    let f := fun z => S^[j] z
    have h : ∀ y∈A.image f, y%2=1 ∧ x≤T y ∧ S y=oddPart x := by
      intro y u
      obtain ⟨z,r,rfl⟩ := mem_image.mp u
      obtain ⟨a,b⟩ := p z r
      rw [Function.iterate_succ_apply'] at b
      change S (f z)=x at b
      exact ⟨oddIter (by omega) a j,b ▸ (strip 0 (T (f z))).2,by rw [od _ o,b]⟩
    refine le_trans ?_ (row j x _ h)
    rw [←sum_fiberwise_of_maps_to (t:=A.image f) (g:=f) (fun z r => mem_image_of_mem _ r)]
    refine sum_le_sum fun y u => ?_
    have r := (h y u).1
    have k := ih y (A.filter fun z => f z=y) r (by
      intro z m
      obtain ⟨a,b⟩ := mem_filter.mp m
      exact ⟨(p z a).1,b⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k
      ((Real.exp_pos _).le.trans (low_one y (by omega))))
    rw [mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun z m => ?_
    have e : S^[j] z=y := (mem_filter.mp m).2
    rw [weight,prod_range_succ,e,←weight]
    ring

#print axioms row
#print axioms tree
end
end Q3FiniteTree
