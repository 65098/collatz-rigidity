import HarmonicThin
namespace B2Parent
open Filter Finset CrossScale Q1Retention GateTest HarmonicThin
theorem atRoot {y : ℕ} (o : y%2=1) (u : ¬3∣y) (d : ∀ j : ℕ, S^[j] y ≠ 1) :
    ∃ z : ℕ, S z=y ∧ z%2=1 ∧ ¬3∣z ∧ (∀ j : ℕ, S^[j] z ≠ 1) ∧ (∀ j : ℕ, 0 < j → S^[j] z ≠ z) := by
  have never {x : ℕ} (e : S x=y) : ∀ j : ℕ, S^[j] x≠1 := by
    intro j p
    have v : S^[j] y = 1 := by
      rw [←e,←Function.iterate_succ_apply,Function.iterate_succ_apply',p]
      rw [S,show T 1=2*1 by decide,ev,od _ (by decide)]
    exact d j v
  obtain ⟨e,f,_,⟨_,_,_,a,b,c,_,_⟩,⟨_,_,_,i,k,t,_,_⟩,l⟩ := CapSix.two o u
  by_cases r : ∀ j : ℕ, 0<j → S^[j] (CapSix.root y e) ≠ CapSix.root y e
  · exact ⟨_,c,a,b,never c,r⟩
  push Not at r
  obtain ⟨p,q,w⟩ := r
  exact ⟨_,t,i,k,never t,fun _ v z => l.ne (periodic (c.trans t.symm) q v w z)⟩

#print axioms atRoot
end B2Parent
