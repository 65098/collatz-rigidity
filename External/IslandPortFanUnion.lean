-- Lean 4.30.0-rc2. Post-selected sets in a single population, with no clock multiplicity.
import IslandPortFanShare
namespace IslandPortFanUnion
open StripAnchor StripPostClock IslandPortMenuPool IslandPortMenuFee IslandPortMultiAnchor
open GuardSourceTower CrossScale Clock24 Classical
noncomputable section
def heavy (g : ℕ → ℕ) (W : ℕ) (F : Finset ℕ) :=
  F.filter fun x => (∑ v∈F, g v) < 2^(W/48) * g x
theorem cap (g : ℕ → ℕ) (W : ℕ) (F : Finset ℕ) :
    (heavy g W F).card ≤ 2^(W/48) := by
  let H := heavy g W F
  let T := ∑ v∈F, g v
  have h : H.card*(T+1) ≤ 2^(W/48)*T := by
    calc
      _ = ∑ _x∈H, (T+1) := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ ∑ x∈H, 2^(W/48)*g x := Finset.sum_le_sum fun _ m => Nat.succ_le_of_lt (Finset.mem_filter.mp m).2
      _ = 2^(W/48)*(∑ x∈H, g x) := (Finset.mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))) (by omega)
variable (F : ℕ → ℕ → ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ)
def listAt (B W r : ℕ) := (F B W r).filter fun x => (∑ v∈F B W r, f B W r v) < 2^(W/48)*f B W r x
def Z (_j _W _d _c : ℕ) : Table := fun B W r => listAt F f B W r
def removed := IslandPortMenuPool.loss StripPostClock.C (Z F f)
theorem valid : FitsBook StripPostClock.C (Z F f) := fun _ _ _ =>
  ⟨(Finset.card_range _).le,fun _ _ _ _ _ => by apply cap⟩
theorem paid : Summable (mass (removed F f)) :=
  IslandPortMenuPool.paid _ _ (valid F f)

theorem excluded {j W y u : ℕ} (fy : y<2^(j+1)) (v : y∉removed F f j)
    (w : 96≤W) (b : j≤W^8) (s : W≤u) (a : u≤j) :
    run (y%2^(u+1)) (u+1+W) ∉ listAt F f (u+1-W) W (y%2^(u+1-W)) := by
  let V : Finset ℕ := {u+1}
  have p : ∀ i∈V, W≤ i ∧ i≤j+1 := by
    intro i h;have r : i=u+1 := Finset.mem_singleton.mp h;omega
  have q : sep W V := by
    intro i h r o
    have : i=u+1 := Finset.mem_singleton.mp h
    have : r=u+1 := Finset.mem_singleton.mp o
    omega
  have h : 0∈StripPostClock.C j W V.card := by
    exact Finset.mem_range.mpr (Nat.two_pow_pos _)
  obtain ⟨i,r,no⟩ := fails fy v w b (Finset.singleton_nonempty _) p q h
  have g : i=u+1 := Finset.mem_singleton.mp r
  subst i
  unfold hit Z at no
  exact no



theorem post {B W r : ℕ} {U : Finset ℕ} (h : U ⊆ F B W r)
    (l : ∀ x∈U, x∉listAt F f B W r) :
    2^(W/48)*(∑ x∈U, f B W r x) ≤ U.card*(∑ x∈F B W r, f B W r x) := by
  rw [Finset.mul_sum]
  apply (Finset.sum_le_card_nsmul _ _ _ _).trans_eq (smul_eq_mul ..)
  exact fun x m => le_of_not_gt fun a => l _ m (Finset.mem_filter.mpr ⟨h m,a⟩)
open IslandPortRealMenu
theorem menuBound {W : ℕ} {Z : Finset ℕ} (b : 384≤W) (u : Z.card≤M W) :
    (menu W Z).card≤6*M W^5 := by
  have a : 2≤M W := by
    unfold M
    exact (show 2=2^1 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have e : q W≤3*M W^2 := by
    unfold q;rw [pow_two];nlinarith
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add_left Finset.card_image_le _).trans
  simp only [Finset.card_product,Finset.card_range]
  calc
    _ ≤ 3*M W^2+M W*(M W*(M W*(3*M W^2))) := by gcongr
    _ ≤ 6*M W^5 := by nlinarith only [Nat.pow_le_pow_right (by omega : 0<M W) (by decide : 2≤5)]

theorem targets {B W r : ℕ} {U Z : Finset ℕ} (b : 384≤W) (u : Z.card≤M W)
    (h : U ⊆ F B W r) (l : ∀ x∈U, x∉listAt F f B W r)
    (m : ∀ x∈U, ∃ n<M W, Safe (M W) x n ∧ run x n∈Z) :
    M W^3*(∑ x∈U, f B W r x) ≤ 6*(∑ x∈F B W r, f B W r x) := by
  have v : U ⊆ menu W Z := by
    intro x hx
    obtain ⟨n,a,c,d⟩ := m x hx
    exact IslandPortRealMenu.mem a c d
  have e : M W^5*M W^3≤2^(W/48) := by
    rw [← pow_add,M,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0<M W^5 by unfold M;positivity)
  rw [← mul_assoc,← mul_assoc,mul_comm (M W^5) 6]
  exact (Nat.mul_le_mul_right _ e).trans ((post F f h l).trans
    (Nat.mul_le_mul_right _ ((Finset.card_le_card v).trans (menuBound b u))))
#print axioms targets
#print axioms paid
#print axioms excluded
#print axioms post
end
end IslandPortFanUnion
