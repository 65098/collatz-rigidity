import FloorWord

/-! An affine error bound for arrivals at a running minimum, followed by
a reciprocal mass estimate on a fixed arrival clock. -/
namespace FloorNear
open Finset UnitWord Clock24 CrossScale ChargeLanding
noncomputable section

variable {w r z q : ℕ} {U : Finset ℕ}

theorem affine (p : 0<w) (e : run z r=w) (a : ∀ j ≤ r, w ≤ run z j) :
    0 ≤ (w:ℝ)-factor (odds z r) r*z ∧
    (w:ℝ)-factor (odds z r) r*z ≤ (odds z r:ℝ)/3 := by
  induction r generalizing z with
  | zero =>
    simp only [run] at e
    simp [odds,factor,e]
  | succ r ih =>
    rw [Nat.add_comm,shifted] at e
    obtain ⟨u,v⟩ := ih e (by
      intro j hj
      rw [←shifted]
      exact a _ (by omega))
    have c : 0 < (w:ℝ) := by exact_mod_cast p
    have f := factor_pos (odds (run z 1) r) r
    rw [Nat.add_comm r,splitOdds]
    have eq : odds z 1=z%2 := by simp [odds,run]
    rw [eq]
    rcases (show z%2=0 ∨ z%2=1 by omega) with even|odd
    · have k : 2*(run z 1:ℝ)=z := by
        exact_mod_cast (show 2*run z 1=z by change 2*T z=z;unfold T;split<;>omega)
      rw [even,zero_add,show factor (odds (run z 1) r) (1+r) =
        factor (odds (run z 1) r) r / 2 by unfold factor;rw [pow_add];ring,←k]
      constructor <;> linarith only [u,v]
    · have k : 2*(run z 1:ℝ)=3*z+1 := by
        exact_mod_cast (show 2*run z 1=3*z+1 by change 2*T z=3*z+1;unfold T;split<;>omega)
      rw [odd,show factor (1+odds (run z 1) r) (1+r) =
        3*factor (odds (run z 1) r) r / 2 by unfold factor;rw [pow_add,pow_add];ring,
        Nat.cast_add,Nat.cast_one]
      have g := congrArg (fun x => factor (odds (run z 1) r) r * x) k
      dsimp only at g
      have zw : (w:ℝ) ≤ z := by exact_mod_cast (show w ≤ z from a 0 (Nat.zero_le _))
      have tight : 3 * factor (odds (run z 1) r) r ≤ 2 := by
        apply le_of_mul_le_mul_right _ c
        linarith only [u,g,f,mul_le_mul_of_nonneg_left zw f.le]
      constructor <;> linarith only [u,v,g,tight,f]

theorem fiber (p : 0<w) (l : q ≤ w)
    (a : ∀ z ∈ U, run z r=w ∧ odds z r=q ∧ ∀ j ≤ r, w ≤ run z j) :
    (∑ z ∈ U, (1:ℝ)/z) ≤ ((q:ℝ)+1)/w := by
  rcases U.eq_empty_or_nonempty with e|t
  · rw [e,sum_empty];positivity
  let x := U.min' t
  let y := U.max' t
  have m : x ∈ U := min'_mem U t
  have n : y ∈ U := max'_mem U t
  have c : x ≤ y := min'_le _ _ n
  have k : w ≤ x := (a x m).2.2 0 (by omega)
  have u := (affine p (a x m).1 (a x m).2.2).2
  have v := (affine p (a y n).1 (a y n).2.2).1
  rw [(a x m).2.1] at u
  rw [(a y n).2.1] at v
  have d : U.card ≤ y+1-x := by
    have s : U ⊆ Icc x y := fun z hz => mem_Icc.mpr ⟨min'_le U z hz,le_max' U z hz⟩
    simpa only [Nat.card_Icc] using card_le_card s
  have b : (U.card:ℝ) ≤ y+1-(x:ℝ) := by
    have := (Nat.cast_le (α:=ℝ)).mpr d
    rwa [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at this
  have i : (w:ℝ) ≤ x := by exact_mod_cast k
  have wp : (0:ℝ)<w := by exact_mod_cast p
  have xp := wp.trans_le i
  have g : (w:ℝ) ≤ 2 * factor q r * x := by
    linarith only [u,wp,show (q:ℝ) ≤ w by exact_mod_cast l]
  have z : (w:ℝ)*((y:ℝ)-x) ≤ q*(x:ℝ) := by
    have f := mul_le_mul_of_nonneg_right g (sub_nonneg.mpr
      (show (x:ℝ) ≤ y by exact_mod_cast c))
    have z := mul_le_mul_of_nonneg_right (show factor q r * ((y:ℝ)-x) ≤ q/3 by
      linarith only [u,v]) xp.le
    linarith only [f,z,show (0:ℝ) ≤ q*x by positivity]
  apply le_trans (b:=∑ _z ∈ U, (1:ℝ)/x)
  · exact sum_le_sum fun z hz => one_div_le_one_div_of_le xp
      (by exact_mod_cast (show x ≤ z from min'_le _ _ hz))
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_div_iff₀ xp wp]
  linarith only [z,i,mul_le_mul_of_nonneg_left b wp.le]

theorem total {u Y : ℕ} {E : Finset ℕ} (p : 0<Y)
    (b : ∀ w ∈ E, u ≤ w ∧ Y ≤ 2*w)
    (a : ∀ z ∈ U, ∃ r < u, run z r ∈ E ∧ ∀ j ≤ r, run z r ≤ run z j) :
    (∑ z ∈ U, (1:ℝ)/z) ≤ 2*(u:ℝ)^3*E.card/Y := by
  choose! t l e d using a
  let key := fun z => (run z (t z),t z,odds z (t z))
  let I := E ×ˢ range u ×ˢ range u
  have m (z) (hz : z ∈ U) : key z ∈ I :=
    mem_product.mpr ⟨e z hz,mem_product.mpr ⟨mem_range.mpr (l z hz),
      mem_range.mpr ((Q3ParityShell.length z (t z)).trans_lt (l z hz))⟩⟩
  rw [←sum_fiberwise_of_maps_to (g:=key) m]
  apply le_trans (b:=∑ _k ∈ I, 2*(u:ℝ)/Y)
  · apply sum_le_sum
    rintro ⟨w,r,q⟩ hk
    obtain ⟨hw,hq⟩ := mem_product.mp hk
    have t₁ : q<u := mem_range.mp (mem_product.mp hq).2
    have t₂ := b w hw
    apply le_trans (fiber (r:=r) (w:=w) (q:=q) (by omega) (by omega) (by
      intro z hz
      obtain ⟨v,h⟩ := mem_filter.mp hz
      simp only [key,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨rfl,rfl,d z v⟩))
    have d₁ : (q:ℝ)+1 ≤ u := by exact_mod_cast t₁
    have d₂ : (Y:ℝ) ≤ 2*w := by exact_mod_cast t₂.2
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0<w by omega)) (by positivity)]
    exact (mul_le_mul d₁ d₂ (by positivity) (by positivity)).trans_eq (by ring)
  rw [sum_const,nsmul_eq_mul]
  unfold I
  rw [card_product,card_product,card_range]
  push_cast
  exact le_of_eq (by ring)

#print axioms total
#print axioms fiber
#print axioms affine
end
end FloorNear
