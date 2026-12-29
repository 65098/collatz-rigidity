import FluxCriterion
namespace FluxLoss
open Finset Classical CrossScale Clock24 NearLanding NearSites LandingFlux FluxTrim StoppedVariance
noncomputable section
variable {n k H b j s z R : ℕ}

def lost (n k H b j s z R : ℕ) :=
  (row n k H b j s z).filter fun x => breach R x (20*k)
def leak (n k H b R s z : ℕ) : ℝ :=
  ∑ j ∈ shifts k, ((lost n k H b j s z R).card:ℝ)/2^(gap n b j)

theorem unique {x s' z' : ℕ}
    (p : x ∈ row n k H b j s z) (q : x ∈ row n k H b j s' z') :
    s=s' ∧ z=z' := by
  obtain ⟨_,_,_,_,t,_,a,r⟩ := mem_filter.mp p
  obtain ⟨_,_,_,_,u,_,g,h⟩ := mem_filter.mp q
  have eq : t=u := by
    rcases lt_trichotomy t u with e|e|e
    · exact False.elim ((g.2.2 t e).not_ge (a.1.le.trans a.2.1))
    · exact e
    exact False.elim ((a.2.2 u e).not_ge (g.1.le.trans g.2.1))
  subst u
  exact ⟨r.symm.trans h,a.1.symm.trans g.1⟩

theorem split (d : 42*k ≤ 100*n) (J : j ∈ shifts k) :
    (∑ s ∈ range (20*k+1), ∑ z ∈ sites n H k b, (lost n k H b j s z R).card)*(R*R) ≤
    20*k*2^(100*(n-j)) := by
  have a := mem_range.mp J
  let U := range (20*k+1) ×ˢ sites n H k b
  let f := fun p : ℕ × ℕ => lost n k H b j p.1 p.2 R
  let D := 100*(n-j)
  let E := (Ico (2^D) (2^D+2^D)).filter fun x => breach R x (20*k)
  have sub : U.biUnion f ⊆ E := by
    intro x X
    obtain ⟨p,_,q⟩ := mem_biUnion.mp X
    obtain ⟨u,v⟩ := mem_filter.mp q
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp u).1).1,v⟩
  have dis : Set.PairwiseDisjoint (↑U) f := by
    intro p _ q _ e
    apply disjoint_left.mpr
    intro x X Y
    have h := unique (mem_filter.mp X).1 (mem_filter.mp Y).1
    exact e (Prod.ext h.1 h.2)
  have h := card_le_card sub
  rw [card_biUnion dis] at h
  unfold U at h
  rw [sum_product] at h
  exact (Nat.mul_le_mul_right _ h).trans (maximal R D (20*k) (2^D) (by unfold D;omega))

theorem budget (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) :
    (∑ s ∈ range (20*k+1), ∑ z ∈ sites n H k b, leak n k H b R s z)*((R:ℝ)*R) ≤
      (shifts k).card * (20*k*2^b : ℝ) := by
  have y (j) (J : j ∈ shifts k) :
      (∑ s ∈ range (20*k+1), ∑ z ∈ sites n H k b,
        ((lost n k H b j s z R).card:ℝ)/2^(gap n b j))*((R:ℝ)*R) ≤ 20*k*2^b := by
    have u := mem_range.mp J
    have w := (mem_Icc.mp B).2
    simp_rw [←sum_div]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc (20*(k:ℝ)),←pow_add]
    unfold gap
    rw [Nat.add_sub_of_le (by omega : b ≤ 100*(n-j))]
    exact_mod_cast split (R:=R) (H:=H) (b:=b) d J
  have g := sum_le_sum y
  rw [sum_const,nsmul_eq_mul,←sum_mul,sum_comm] at g
  apply le_trans _ g
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun s _ => sum_comm.le
#print axioms budget
end
end FluxLoss
