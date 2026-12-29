-- Lean 4.30.0-rc2. No common clock box. Two extremal coordinates decode an arbitrary family.
import IslandPortRatioQuietMod
namespace IslandPortRatioQuietTwo
open GuardLinkJumpNetwork GuardLinkJumpBox ForestPoolPairs ForestHiddenPrefix StripPoolSample
open StripPoolBlind IslandPortRatioPalette GuardLinkQuietDen GuardLinkQuietGrid GuardLinkQuietActive
open StripTriStamp Finset Classical IslandPortRatioQuietMod
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {x y a : ℕ} {i j z : Arm n} {C : Finset (Arm n)}
def vec (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (a : ℕ) (i : Arm n) (C : Finset (Arm n)) (x : ℕ) :=
  fun v : C => L f r a i v.val x
def period (P : Pair n) (i j z : Arm n) :=
  (2:ℕ)^(timeN P j-timeN P i)*3^(oddN P i-oddN P z)
theorem full (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i)
    (X : x∈A∪B) (Y : y∈A∪B) (J : j∈C) (Z : z∈C)
    (t : ∀ b∈C,timeN (F f a) b≤timeN (F f a) j)
    (o : ∀ b∈C,oddN (F f a) z≤oddN (F f a) b) :
    let P := F f a
    let U := V f r a i x-V f r a i y
    let same := L f r a i j x=L f r a i j y ∧ L f r a i z x=L f r a i z y
    (vec f r a i C x=vec f r a i C y ↔ same) ∧
    (same ↔ (radix n:ℤ)*(period P i j z:ℤ) ∣ U) := by
  intro P U same
  have eq := iffMod p g k M u v H h X Y
  have left (e : vec f r a i C x=vec f r a i C y) : same :=
    ⟨congrFun e ⟨j,J⟩,congrFun e ⟨z,Z⟩⟩
  have mid (e : same) : (radix n:ℤ)*(period P i j z:ℤ) ∣ U := by
    have l := (eq j).mp e.1
    have b := (eq z).mp e.2
    unfold den at l b
    unfold period
    push_cast
    rw [←mul_assoc]
    exact ForestJumpDiv.combine (Nat.two_pow_pos _)
      (dvd_trans (mul_dvd_mul_left _ (dvd_mul_left _ _)) l)
      (dvd_trans (mul_dvd_mul_left _ (dvd_mul_right _ _)) b)
  have right (e : (radix n:ℤ)*(period P i j z:ℤ) ∣ U) :
      vec f r a i C x=vec f r a i C y := by
    funext b
    apply (eq b.val).mpr
    apply dvd_trans _ e
    apply mul_dvd_mul_left
    unfold den period P
    push_cast
    rw [mul_comm ((3:ℤ)^_)]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.sub_le_sub_right (t b.val b.property) _))
      (pow_dvd_pow _ (Nat.sub_le_sub_left (o b.val b.property) _))
  exact ⟨⟨left,fun e => right (mid e)⟩,⟨mid,fun e => left (right e)⟩⟩
#print axioms full
end
end IslandPortRatioQuietTwo
