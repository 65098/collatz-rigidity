-- Lean 4.30.0-rc2. One exceptional set for all post-selected descendant subfamilies.
import IslandPortFanUnion
import GuardPeelPack
namespace GuardPeelFiber
open GuardMissEnergy GuardMissPair GuardBloomCost GuardSourceTower IslandPortReturn
open IslandPortFanUnion Finset CrossScale Classical
noncomputable section
def base (B W x : ℕ) := fiber DepthPool.pool (B-1) x (B+W-1)
def eval (B W y : ℕ) := run y (B+W+W)
def targetsAt (B W x : ℕ) := (base B W x).image (eval B W)
def count (B W x z : ℕ) := ((base B W x).filter (fun y => eval B W y=z)).card
def exception := removed targetsAt count
theorem paid : Summable (mass exception) := IslandPortFanUnion.paid _ _
theorem spread {i j x : ℕ} (l : i<j) (g : StripHarmonic.far j i)
    {T : Finset ℕ} (s : T ⊆ fiber DepthPool.pool i x j) (v : ∀ y∈T, y∉exception j) :
    2^((j-i)/48)*T.card ≤ (T.image (fun y => run y (j+1+(j-i)))).card*2^(j-i) := by
  let W := j-i
  let B := i+1
  let F := T.image (eval B W)
  have e : B+W=j+1 := by unfold B W;omega
  have a : base B W x=fiber DepthPool.pool i x j := by rw [base,e];rfl
  have h : F ⊆ targetsAt B W x := image_mono (eval B W) (show T ⊆ base B W x by rwa [a])
  have b : ∀ z∈F,z∉listAt targetsAt count B W x := by
    intro z m
    obtain ⟨y,p,rfl⟩ := mem_image.mp m
    obtain ⟨u,t⟩ := mem_filter.mp (s p)
    have r := excluded targetsAt count (mem_range.mp (fitsPool j u)) (v y p)
      g.1 g.2 (Nat.sub_le j i) le_rfl
    rw [Nat.mod_eq_of_lt (mem_range.mp (fitsPool j u)),show j+1-(j-i)=i+1 by omega,t] at r
    rw [eval,e]
    exact r
  have z := post targetsAt count h b
  have c : T.card ≤ ∑ w∈F, count B W x w := by
    rw [card_eq_sum_card_fiberwise (t:=F) (f:=eval B W) (fun _ p => mem_image_of_mem _ p)]
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (by rwa [a]))
  have d : ∑ w∈targetsAt B W x, count B W x w ≤ 2^W := by
    have t : (base B W x).card=∑ w∈targetsAt B W x, count B W x w :=
      card_eq_sum_card_fiberwise (f:=eval B W) (fun _ p => mem_image_of_mem _ p)
    rw [← t,a]
    exact IslandPortRelative.trivialBound fitsPool l.le x
  have u := (Nat.mul_le_mul_left _ c).trans (z.trans (Nat.mul_le_mul_left _ d))
  unfold F eval at u
  rw [e] at u
  exact u
#print axioms spread
end
end GuardPeelFiber
