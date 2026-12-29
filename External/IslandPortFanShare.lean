-- Lean 4.30.0-rc2. Weighted variant of StripMeetFan, using its exact same key budget.
import IslandPortFanDrop
namespace IslandPortFanShare
open StripAnchor StripPostClock IslandPortMenuPool IslandPortMenuFee IslandPortMultiAnchor
open GuardSourceTower CrossScale Clock24 Classical
open StripMeetFan (fan Pool keys)
noncomputable section
def heavy (g : ℕ → ℕ) (W : ℕ) (F : Finset ℕ) :=
  F.filter fun x => (∑ v∈F, g v) < radius W * g x
theorem heavyCard (g : ℕ → ℕ) (W : ℕ) (F : Finset ℕ) :
    (heavy g W F).card ≤ radius W := by
  let H := heavy g W F
  let T := ∑ v∈F, g v
  have h : H.card*(T+1) ≤ radius W*T := by
    calc
      _ = ∑ _x∈H, (T+1) := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ ∑ x∈H, radius W*g x := Finset.sum_le_sum fun _ m => Nat.succ_le_of_lt (Finset.mem_filter.mp m).2
      _ = radius W*(∑ x∈H, g x) := (Finset.mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))) (by omega)
variable (f : ℕ → ℕ → ℕ → ℕ → ℕ)
def listAt (S : Pool) (B W r z : ℕ) :=
  (StripMeetFan.keys W).biUnion fun p => heavy (f B W r) W (fan S B W r z p)

theorem size (S : Pool) (B W r z : ℕ) : (listAt f S B W r z).card≤2^(W/48) := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_card_nsmul _ _ (radius W) (fun p _ => ?_)).trans
  · rw [smul_eq_mul,StripMeetFan.keys,Finset.card_product,Finset.card_product,Finset.card_range]
    unfold limit radius unit
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact heavyCard _ _ _

def Z (S : Pool) (_j _W _d c : ℕ) : Table := fun B W r => listAt f S B W r (r%2^c)
def removed (S : Pool) := IslandPortMenuPool.loss StripPostClock.C (Z f S)
theorem valid (S : Pool) : FitsBook StripPostClock.C (Z f S) := fun _ _ _ =>
  ⟨(Finset.card_range _).le,fun _ _ _ _ _ => size f _ _ _ _ _⟩
theorem paid (S : Pool) : Summable (mass (removed f S)) :=
  IslandPortMenuPool.paid _ _ (valid f S)

theorem excluded {S : Pool} {j W y k u : ℕ} (fy : y<2^(j+1)) (v : y∉removed f S j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j) (z : k+1<2^(bits W)) :
    run (y%2^(u+1)) (u+1+W) ∉ listAt f S (u+1-W) W (y%2^(u+1-W)) (y%2^(k+1)) := by
  let V : Finset ℕ := {u+1}
  have p : ∀ i∈V, W≤ i ∧ i≤j+1 := by
    intro i h;have r : i=u+1 := Finset.mem_singleton.mp h;omega
  have q : sep W V := by
    intro i h r o
    have : i=u+1 := Finset.mem_singleton.mp h
    have : r=u+1 := Finset.mem_singleton.mp o
    omega
  have h : k+1∈StripPostClock.C j W V.card := by
    simpa [StripPostClock.C,IslandPortAncestorDelay.C,V] using z
  obtain ⟨i,r,no⟩ := fails fy v w b (Finset.singleton_nonempty _) p q h
  have g : i=u+1 := Finset.mem_singleton.mp r
  subst i
  unfold hit Z at no
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k+1≤u+1-W))] at no


theorem share {S : Pool} {j W y k u d t a : ℕ} (f0 : y<2^(j+1)) (v : y∉removed f S j)
    (w : 96≤W) (b : j≤W^8) (s : k+W≤u) (h : u≤j) (z : k+1<2^(bits W))
    (p : d<limit W) (q : t<limit W) (l : a<limit W) :
    let r := y%2^(u+1-W)
    let g := f (u+1-W) W r
    let F := fan S (u+1-W) W r (y%2^(k+1)) (d,t,a)
    let x := run (y%2^(u+1)) (u+1+W)
    x∈F → radius W*g x ≤ ∑ v∈F, g v := by
  intro r g F x hx
  apply le_of_not_gt
  intro bad
  apply excluded f f0 v w b s h z
  exact Finset.mem_biUnion.mpr ⟨(d,t,a), Finset.mem_product.mpr ⟨Finset.mem_range.mpr p,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr q,Finset.mem_range.mpr l⟩⟩,
    Finset.mem_filter.mpr ⟨hx,bad⟩⟩
#print axioms paid
#print axioms share
end
end IslandPortFanShare
