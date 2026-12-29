-- Lean 4.30.0-rc2. All positions at once, arbitrary clock spans. Includes session three's range bound.
import IslandPortRatioQuietCode
import GuardLinkQuietRange
namespace IslandPortRatioQuietCount
open GuardLinkJumpNetwork GuardLinkJumpBox ForestPoolPairs ForestHiddenPrefix StripPoolSample
open StripPoolBlind IslandPortRatioPalette GuardLinkQuietDen GuardLinkQuietGrid GuardLinkQuietActive
open StripTriStamp Finset Classical IslandPortRatioQuietMod IslandPortRatioQuietTwo
open IslandPortRatioQuietCode
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {a : ℕ} {i j z : Arm n} {C : Finset (Arm n)}
theorem count (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i)
    (J : j∈C) (Z : z∈C)
    (t : ∀ b∈C,timeN (F f a) b≤timeN (F f a) j)
    (o : ∀ b∈C,oddN (F f a) z≤oddN (F f a) b) :
    let N := ((A∪B).image (vec f r a i C)).card
    let D := period (F f a) i j z
    N≤D ∧ ∀ b∈C,¬Hot f r E A B b → N*radix n<2*D := by
  intro N D
  let P := F f a
  have complete (x) (X : x∈A∪B) (y) (Y : y∈A∪B)
      (e : (radix n:ℤ)*D ∣ V f r a i x-V f r a i y) :
      vec f r a i C x=vec f r a i C y := by
    have s := full p g k M u v H h X Y J Z t o
    exact s.1.mpr (s.2.mpr e)
  have R : 0<(radix n:ℤ) := by exact_mod_cast (show 0<radix n from Nat.two_pow_pos _)
  have d : 0<(D:ℤ) := by unfold D period;positivity
  constructor
  · have s := compress (S:=A∪B) (vec f r a i C) (fun _ => (0:ℕ)) (V f r a i)
      (radix n) 1 D R (by decide) d
      (fun x X y Y _ => by rw [mul_one]; exact digit (p a M) (g x (union_subset u v X)) (g y (union_subset u v Y)) M i)
      (by rw [one_mul];exact complete)
    have w : ((A∪B).image (fun _ => (0:ℕ))).card≤1 := card_le_one.mpr (by simp)
    exact s.trans (by simpa using Nat.mul_le_mul_right D w)
  intro b B0 cold
  have div : den P i b ∣ (D:ℤ) := by
    unfold den D period P
    push_cast
    rw [mul_comm ((3:ℤ)^_)]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.sub_le_sub_right (t b B0) _))
      (pow_dvd_pow _ (Nat.sub_le_sub_left (o b B0) _))
  obtain ⟨Q,e⟩ := div
  have pos := positive P i b
  have Q0 : 0<Q := pos_of_mul_pos_right (e ▸ d) pos.le
  let F0 := L f r a i b
  have eq := compress (S:=A∪B) (vec f r a i C) F0 (V f r a i) (radix n)
    (den P i b) Q R pos Q0
    (fun x X y Y w => necessary (p a M) (g x (union_subset u v X))
      (g y (union_subset u v Y)) M w) (by rw [←e];exact complete)
  have lt := GuardLinkQuietRange.count p g k M u v H h cold
  have dis := (GuardLinkQuietRange.diameter p g k M u v H h cold).1
  have upper : (((A∪B).image F0).card:ℤ)*radix n<2*den P i b := by
    rw [image_union,card_union_of_disjoint dis]
    obtain ⟨x,X,y,Y,_⟩ := h
    have l := card_pos.mpr (show (A.image F0).Nonempty from ⟨_,mem_image_of_mem _ X⟩)
    have r := card_pos.mpr (show (B.image F0).Nonempty from ⟨_,mem_image_of_mem _ Y⟩)
    change (((A.image F0).card+(B.image F0).card-1:ℕ):ℤ)*radix n < den P i b at lt
    have aux : (((A.image F0).card+(B.image F0).card:ℕ):ℤ) ≤
        2*((((A.image F0).card+(B.image F0).card-1:ℕ):ℤ)) := by omega
    linarith only [mul_le_mul_of_nonneg_right aux R.le,lt]
  have goal : (N:ℤ)*radix n<2*(D:ℤ) := by
    have U : (N:ℤ)≤(((A∪B).image F0).card:ℤ)*(Q.toNat:ℤ) := by exact_mod_cast eq
    rw [Int.toNat_of_nonneg Q0.le] at U
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right U R.le,mul_lt_mul_of_pos_right upper Q0]
  exact_mod_cast goal
#print axioms count
end
end IslandPortRatioQuietCount
