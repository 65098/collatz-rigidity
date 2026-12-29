import LandingFlux
namespace FluxPrice
open Finset Classical CrossScale Clock24 NearLanding NearSites NearColumns
open LandingFlux ColumnKernel SyracuseBalance SyracuseOccupation
noncomputable section
variable {n k H b j s z : ℕ}

def grouped (k h s z : ℕ) := ∑ t ∈ range (20*k+1), ∑ v ∈ range (2^t),
  if odds v t = s then inc h t v z else 0

theorem pay (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) (J : j ∈ shifts k)
    (Z : z ∈ sites n H k b) :
    (row n k H b j s z).card ≤ grouped k (gap n b j) s z := by
  have w := mem_range.mp J
  let bin := fun t v => (row n k H b j s z).filter fun x =>
    run x t = z ∧ odds x t = s ∧ x%2^t=v
  have sub : row n k H b j s z ⊆ (range (20*k+1)).biUnion fun t =>
      (range (2^t)).biUnion fun v => bin t v := by
    intro x X
    obtain ⟨_,_,_,_,t,T,a,u⟩ := mem_filter.mp X
    exact mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨x%2^t,mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
        mem_filter.mpr ⟨X,a.1,u,rfl⟩⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro t T
  have tt := mem_range.mp T
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro v _
  rcases (bin t v).eq_empty_or_nonempty with h|⟨x,X⟩
  · simp [h]
  have size : (bin t v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i I l L
    obtain ⟨_,a1,_,a2⟩ := mem_filter.mp I
    obtain ⟨_,b1,_,b2⟩ := mem_filter.mp L
    exact NearColumns.unique (a2.trans b2.symm) (a1.trans b1.symm)
  obtain ⟨X1,rfl,rfl,rfl⟩ := mem_filter.mp X
  have I := (mem_filter.mp (mem_filter.mp X1).1).1
  obtain ⟨l,r⟩ := bounds (by omega : t ≤ 100*(n-j)) I
  obtain ⟨h,u⟩ := mem_Icc.mp (mem_filter.mp Z).1
  obtain ⟨b1,b2⟩ := mem_Icc.mp B
  have o := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b ≤ b-1+1)
  rw [pow_succ] at o
  have g : b ∈ boxes (n-j) (gap n b j) t (x%2^t) :=
    mem_filter.mpr ⟨mem_Icc.mpr (by unfold gap;omega),l.trans u,by omega⟩
  have m : run x t % NearColumns.step t (x%2^t) = run (x%2^t) t % NearColumns.step t (x%2^t) := by
    rw [form,Nat.add_mul_mod_self_left]
  have a := (DeepFork.shadow (x%2^t) (x/2^t) t).1
  rw [Nat.mod_add_div] at a
  rw [if_pos a.symm,inc,if_pos ⟨reduce (by omega) g,m⟩]
  exact size

theorem bound (k s z : ℕ) :
    ∑ h ∈ Icc 0 (2*k), (grouped k h s z:ℝ)/2^h ≤ 48*(3:ℝ)^s*P s z := by
  have e (t v : ℕ) :
      ∑ h ∈ Icc 0 (2*k), ((if odds v t = s then inc h t v z else 0:ℕ):ℝ)/2^h ≤
        24*3^s*SyracusePair.hit s z (odds v t) (run v t)/2^t := by
    by_cases a : odds v t=s
    · subst s
      simpa using SyracusePool.sumInc k t v z
    simp [a,SyracusePair.hit]
  unfold grouped
  simp_rw [Nat.cast_sum,sum_div]
  rw [sum_comm]
  have f (t : ℕ) : (∑ h ∈ Icc 0 (2*k), ∑ v ∈ range (2^t),
      ((if odds v t = s then inc h t v z else 0:ℕ):ℝ)/2^h) ≤
      24*3^s*law t s z := by
    rw [sum_comm]
    apply (sum_le_sum fun v _ => e t v).trans
    unfold law
    rw [←sum_div,←mul_sum,mul_div_assoc]
  apply (sum_le_sum fun t _ => f t).trans
  rw [←mul_sum]
  have u := mul_le_mul_of_nonneg_left (SyracuseOccupation.bound (20*k+1) s z)
    (show 0 ≤ 24*(3:ℝ)^s by positivity)
  unfold visits at u
  linarith only [u]

theorem point (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) (Z : z ∈ sites n H k b) :
    flux n k H b s z ≤ 48*(3:ℝ)^s*P s z := by
  let f := fun h => (grouped k h s z:ℝ)/2^h
  have sub : (shifts k).image (gap n b) ⊆ Icc 0 (2*k) := by
    intro h a
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    have := (mem_Icc.mp B).1
    unfold gap
    exact mem_Icc.mpr (by omega)
  apply le_trans _ (bound k s z)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => by unfold f;positivity))
  rw [sum_image]
  · apply sum_le_sum
    intro j J
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (pay d B J Z)) (by positivity)
  intro i I j J a
  have := mem_range.mp I
  have := mem_range.mp J
  have := (mem_Icc.mp B).2
  unfold gap at a
  omega
#print axioms point
end
end FluxPrice
