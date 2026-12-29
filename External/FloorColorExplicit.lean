import FloorColorLower

/-! Explicit conversion of any counterexample into a pressure witness.
A strict finite-window inequality certifies an initial interval. -/
namespace FloorColorExplicit
open Q1Retention CrossScale GateTest UnitUniform FloorColor
variable {x k u D X : ℕ} {P : ℕ → Prop}

theorem seed (p : 0<x) (r : ¬Converges x) :
    ∃ z : ℕ, z ≤ 43*x ∧ z%2=1 ∧ ¬3∣z ∧ (∀ j : ℕ, S^[j] z ≠ 1) ∧
      (∀ j : ℕ, 0<j → S^[j] z ≠ z) := by
  obtain ⟨u,o,d,e⟩ := description x p
  let y := S (oddPart x)
  have hy : y ≤ 2*x := by
    have v := (PeriodSpine.strip 0 x).2
    apply (PeriodSpine.strip 0 (T (oddPart x))).2.trans
    unfold T; split <;> omega
  have never {b : ℕ} (a : S b=y) : ∀ j : ℕ, S^[j] b≠1 := by
    intro j l
    have m : S^[j] y=1 := by
      rw [←a,←Function.iterate_succ_apply,Function.iterate_succ_apply',l]
      rw [S,show T 1=2*1 by decide,ev,od _ (by decide)]
    obtain ⟨t,_,w⟩ := reach _ u (j+1)
    rw [Function.iterate_succ_apply,m] at w
    exact r ⟨d+t,by rw [Clock24.shifted,e,w]⟩
  obtain ⟨i,j,_,⟨_,_,_,a,b,c,_,g⟩,⟨_,_,_,f,l,t,_,n⟩,w⟩ :=
    CapSix.two (y:=y) (PeriodSpine.oddIter u o 1) (CapSide.unit o)
  by_cases h : ∀ s : ℕ, 0<s → S^[s] (CapSix.root y i) ≠ CapSix.root y i
  · exact ⟨_,by omega,a,b,never c,h⟩
  push Not at h
  obtain ⟨s,q,v⟩ := h
  exact ⟨_,by omega,f,l,never t,fun _ d' u' =>
    w.ne (HarmonicThin.periodic (c.trans t.symm) q d' v u')⟩

theorem nonnegative (P : ℕ → Prop) (k u : ℕ) :
    0 ≤ mass P k u + 1000*(999/1000:ℝ)^u := by
  apply add_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem pressure (p : 0<x) (r : ¬Converges x) (a : 3≤k)
    (q : ∀ y, 0<y → ¬Converges y → P y) :
    eta ≤ (2112*43*RecordAntichain.C*x)*(mass P k u+1000*(999/1000:ℝ)^u) := by
  obtain ⟨z,v,o,b,d,h⟩ := seed p r
  have c := RecordAntichain.C_pos
  have g : 0 < z := by omega
  have t := FloorColorLower.lower (u:=u) o b d h a q
  rw [div_le_iff₀ (by positivity),mul_comm] at t
  apply t.trans
  apply mul_le_mul_of_nonneg_right _ (nonnegative ..)
  have j : (z:ℝ) ≤ 43*x := by exact_mod_cast v
  linarith only [mul_le_mul_of_nonneg_left j c.le]

theorem interval (a : 3≤k) (q : ∀ y, 0<y → ¬Converges y → P y)
    (h : (2112*43*RecordAntichain.C*X)*(mass P k u+1000*(999/1000:ℝ)^u) < eta) :
    ∀ x : ℕ, 0<x → x≤X → Converges x := by
  intro x p l
  by_contra r
  apply h.not_ge
  apply (pressure (u:=u) p r a q).trans
  have c := RecordAntichain.C_pos
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (by positivity)) (nonnegative ..)

theorem certificate (a : 3≤k)
    (h : (2112*43*RecordAntichain.C*X)*
      (mass (fun y => ∀ i ≤ D, run y i ≠ 1) k u+1000*(999/1000:ℝ)^u) < eta) :
    ∀ x : ℕ, 0<x → x≤X → Converges x :=
  interval a (fun _ _ r i _ e => r ⟨i,e⟩) h

#print axioms seed
#print axioms pressure
#print axioms interval
#print axioms certificate
end FloorColorExplicit
