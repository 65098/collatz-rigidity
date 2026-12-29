import CapSide
import PeriodScan

/-! A harmonic test on finite sets of odd starts. A counterexample
yields a unit that never returns to itself, even when its future is periodic. -/
namespace HarmonicThin
open Filter Finset CrossScale Q1Retention GateTest
noncomputable section

def Thin : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ,
    (∀ b ∈ B, b%2=1 ∧ b < 2^n) → 1 ∉ B.image (S^[n]) →
    (B.image (S^[n])).card ≤ n → (∑ b ∈ B, (1:ℝ)/b) ≤ ε*n

theorem multiple {x p : ℕ} (h : S^[p] x=x) (k : ℕ) : S^[p*k] x=x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,Function.iterate_add_apply,h,ih]

theorem periodic {x y p q : ℕ} (e : S x=S y) (a : 0<p) (b : 0<q)
    (u : S^[p] x=x) (v : S^[q] y=y) : x=y := by
  have z := multiple v p
  rw [Nat.mul_comm q p] at z
  have w : S^[p*q] x=S^[p*q] y := by
    obtain ⟨j,t⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos a b).ne'
    rw [t,Function.iterate_succ_apply,Function.iterate_succ_apply,e]
  exact (multiple u q).symm.trans (w.trans z)

theorem unit (h : ¬ ∀ x, 0 < x → Converges x) :
    ∃ y : ℕ, y%2=1 ∧ ¬3∣y ∧ ∀ j : ℕ, S^[j] y ≠ 1 := by
  push Not at h
  obtain ⟨x,p,r⟩ := h
  obtain ⟨u,o,d,e⟩ := description x p
  refine ⟨S (oddPart x),PeriodSpine.oddIter u o 1,CapSide.unit o,?_⟩
  intro j z
  obtain ⟨t,_,b⟩ := reach _ u (j+1)
  rw [Function.iterate_succ_apply,z] at b
  exact r ⟨d+t,by rw [Clock24.shifted,e,b]⟩

theorem extract (h : ¬ ∀ x, 0 < x → Converges x) :
    ∃ z : ℕ, z%2=1 ∧ ¬3∣z ∧ (∀ j : ℕ, S^[j] z ≠ 1) ∧ (∀ j : ℕ, 0 < j → S^[j] z ≠ z) := by
  obtain ⟨y,o,u,d⟩ := unit h
  have never {x : ℕ} (e : S x=y) : ∀ j : ℕ, S^[j] x≠1 := by
    intro j p
    have v : S^[j] y = 1 := by
      rw [←e,←Function.iterate_succ_apply,Function.iterate_succ_apply',p]
      rw [S,show T 1=2*1 by decide,ev,od _ (by decide)]
    exact d j v
  obtain ⟨e,f,_,⟨_,_,_,a,b,c,_,_⟩,⟨_,_,_,i,k,t,_,_⟩,l⟩ := CapSix.two o u
  by_cases r : ∀ j : ℕ, 0<j → S^[j] (CapSix.root y e) ≠ CapSix.root y e
  · exact ⟨_,a,b,never c,r⟩
  push Not at r
  obtain ⟨p,q,w⟩ := r
  exact ⟨_,i,k,never t,fun _ v z => l.ne (periodic (c.trans t.symm) q v w z)⟩

#print axioms periodic
#print axioms unit
#print axioms extract
end
end HarmonicThin

