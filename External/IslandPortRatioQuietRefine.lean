-- Lean 4.30.0-rc2. Conditional branching bound at nested denominators.
import IslandPortRatioQuietCount
namespace IslandPortRatioQuietRefine
open GuardLinkJumpNetwork GuardLinkJumpBox ForestPoolPairs ForestHiddenPrefix StripPoolSample
open StripPoolBlind IslandPortRatioPalette GuardLinkQuietDen GuardLinkQuietGrid GuardLinkQuietActive
open StripTriStamp Finset Classical IslandPortRatioQuietMod IslandPortRatioQuietTwo
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {a : ℕ} {i j z : Arm n}
theorem fiber {S : Finset ℕ} {U : ℕ → ℤ} {r d q : ℤ} (R : 0<r) (D : 0<d)
    (P : 0<q) (small : ∀ x∈S,∀ y∈S,|U x-U y|<d*q)
    (div : ∀ x∈S,∀ y∈S,r*d ∣ U x-U y) :
    ((S.image U).card:ℤ) ≤ (q-1)/r+1 := by
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,image_empty,card_empty]
    have := Int.ediv_nonneg (show 0≤q-1 by omega) R.le
    omega
  obtain ⟨x,X,m⟩ := exists_min_image S U ne
  let b := fun y => ((U y-U x)/(r*d)).toNat
  have eq (y) (Y : y∈S) : (b y:ℤ)*(r*d)=U y-U x := by
    unfold b
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr (m y Y)) (mul_pos R D).le)]
    exact Int.ediv_mul_cancel (div y Y x X)
  have t : S.image b ⊆ range (((q-1)/r).toNat+1) := by
    intro z Z
    obtain ⟨y,Y,rfl⟩ := mem_image.mp Z
    apply mem_range.mpr
    have h : (b y:ℤ)*r<q := by
      apply lt_of_mul_lt_mul_right _ D.le
      rw [mul_assoc,eq y Y,mul_comm q]
      exact (abs_lt.mp (small y Y x X)).2
    have := (Int.le_ediv_iff_mul_le R).mpr (show (b y:ℤ)*r≤q-1 by omega)
    omega
  have h := IslandPortRatioQuietVector.kernel (U:=S) (a:=U) (b:=b)
    (fun y Y z Z e => by have l := eq y Y;rw [e,eq z Z] at l;omega)
  have := h.trans ((card_le_card t).trans (card_range _).le)
  have := Int.ediv_nonneg (show 0≤q-1 by omega) R.le
  omega
theorem refineCount (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i)
    (cold : ¬Hot f r E A B z) {q : ℤ} (Q : 0<q)
    (step : den (F f a) i z=den (F f a) i j*q) :
    let S := A∪B
    let U := L f r a i j
    let V0 := L f r a i z
    (S.image V0).card ≤ (S.image U).card*((q-1)/(radix n:ℤ)+1).toNat := by
  intro S U V0
  let T := fun w => S.filter fun x => U x=w
  have sub : S.image V0 ⊆ (S.image U).biUnion (fun w => (T w).image V0) := by
    intro v Y
    obtain ⟨x,X,rfl⟩ := mem_image.mp Y
    exact mem_biUnion.mpr ⟨U x,mem_image_of_mem _ X,mem_image_of_mem _ (mem_filter.mpr ⟨X,rfl⟩)⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply sum_le_card_nsmul
  intro w _
  have sm := (GuardLinkQuietRange.diameter p g k M u v H h cold).2
  rw [step] at sm
  have R : 0<(radix n:ℤ) := by exact_mod_cast (show 0<radix n from Nat.two_pow_pos _)
  have t : ∀ x∈T w,∀ y∈T w,(radix n:ℤ)*den (F f a) i j ∣ V0 x-V0 y := by
    intro x X y Y
    obtain ⟨l,b⟩ := mem_filter.mp X
    obtain ⟨m,c⟩ := mem_filter.mp Y
    have g0 := g _ (union_subset u v l)
    have g1 := g _ (union_subset u v m)
    have e := necessary (i:=i) (j:=j) (p a M) g0 g1 M (b.trans c.symm)
    unfold V0 L
    rw [sub_sub_sub_comm,←mul_sub,←mul_sub,step]
    apply dvd_sub _ (dvd_mul_of_dvd_right e _)
    rw [mul_comm (radix n:ℤ),mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (digit (p a M) g0 g1 M z) _)
  have b := fiber R (positive _ _ _) Q
    (fun _ X _ Y => sm _ (mem_filter.mp X).1 _ (mem_filter.mp Y).1) t
  change (((T w).image V0).card:ℤ) ≤ (q-1)/(radix n:ℤ)+1 at b
  omega
#print axioms refineCount
end
end IslandPortRatioQuietRefine
