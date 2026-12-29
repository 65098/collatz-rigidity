import RimSlope
namespace RimLaw
open Finset Classical CrossScale ScaleCount RimStay RimAP RimSlope Filter Topology
noncomputable section
variable {P : ℕ → Prop} {z N t : ℕ}

def slots (t : ℕ) := (range (period t)).filter (fun x => x%6=2)
def coeff (t : ℕ) := ∑ z ∈ slots t, (1:ℝ)/cap t z
def κ := ⨅ t, coeff t
def kept (N t : ℕ) := (range N).filter fun x => x%6=2 ∧ safe N t x
def pool (P : ℕ → Prop) (N t : ℕ) := (kept N t).filter P

theorem piece (a : z ∈ slots t) (N : ℕ) :
    (kept N t).filter (fun x => x%period t=z) =
      (range (width t z N)).image (fun j => z+period t*j) := by
  obtain ⟨l,q⟩ := mem_filter.mp a
  ext x
  constructor
  · intro u
    obtain ⟨v,h⟩ := mem_filter.mp u
    have e := Nat.mod_add_div x (period t)
    rw [h] at e
    exact mem_image.mpr ⟨x/period t,mem_range.mpr ((test ..).mpr
      (by rw [e];exact (mem_filter.mp v).2.2)),e⟩
  intro u
  obtain ⟨j,v,rfl⟩ := mem_image.mp u
  have f := (test t z N j).mp (mem_range.mp v)
  have b : (z+period t*j)%6=2 := by rw [period,mul_assoc,Nat.add_mul_mod_self_left,q]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (f 0 (by omega)),b,f⟩,
    by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp l)]⟩

theorem total (P : ℕ → Prop) (N t : ℕ) :
    ((pool P N t).card:ℝ) = ∑ z ∈ slots t, seq P (period t) z (width t z N) := by
  have g : ∀ x ∈ kept N t, x%period t ∈ slots t := by
    intro x u
    have a := (mem_filter.mp u).2.1
    have d : 6 ∣ period t := dvd_mul_right ..
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pos _)),by rw [Nat.mod_mod_of_dvd _ d,a]⟩
  have e : ((pool P N t).card:ℝ) = ∑ x ∈ kept N t, bit P x := by
    unfold pool bit;rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [e,←sum_fiberwise_of_maps_to (g:=fun x => x%period t) (t:=slots t) g]
  apply sum_congr rfl
  intro z a
  rw [piece a,sum_image]
  · rfl
  intro i _ j _ y
  exact Nat.eq_of_mul_eq_mul_left (pos t) (Nat.add_left_cancel y)

theorem law (h : ∀ x, P (T x) ↔ P x) (t : ℕ) :
    Tendsto (fun N => ((pool P N t).card:ℝ)/N) atTop (𝓝 (dens P*coeff t)) := by
  simp only [total,sum_div,coeff,mul_sum]
  apply tendsto_finset_sum
  intro z a
  rw [mul_one_div]
  exact RimDilate.sample h (mem_range.mp (mem_filter.mp a).1)
    (positive t z) (base t z+1) (lower t z) (upper t z)

theorem nonneg (t : ℕ) : 0 ≤ coeff t := sum_nonneg (fun _ _ => by positivity)

theorem decreasing : Antitone coeff := by
  intro i j l
  have h : ∀ _x : ℕ, True ↔ True := fun _ => Iff.rfl
  have p : dens (fun _ => True) = 1 := by
    have a := ScaleLimit.density (P:=fun _ => True) h
    apply tendsto_nhds_unique a
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop 0] with N u
    simp [ratio,NetCount.num,u.ne']
  have w := law (P:=fun _ => True) h
  simp only [p,one_mul] at w
  apply le_of_tendsto_of_tendsto (w j) (w i)
  filter_upwards with N
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x a
  simp only [pool,kept,mem_filter] at a ⊢
  exact ⟨⟨a.1.1,a.1.2.1,fun k b => a.1.2.2 k (b.trans l)⟩,trivial⟩

theorem limit : Tendsto coeff atTop (𝓝 κ) :=
  tendsto_atTop_ciInf decreasing ⟨0,by rintro _ ⟨t,rfl⟩;exact nonneg t⟩
#print axioms limit
end
end RimLaw
