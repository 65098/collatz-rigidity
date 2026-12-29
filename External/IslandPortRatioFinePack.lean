-- Lean 4.30.0-rc2. Within a fixed shared list, after an external list, pack mutually Strong words.
import IslandPortRatioFineWindow
namespace IslandPortRatioFinePack
open GuardDualTable GuardDualSlope ForestGateFamily ForestPoolPairs Finset Classical
open StripPoolAfter StripNearTest StripPreSpan IslandPortRatioLotMask IslandPortRatioPoolWord
open IslandPortRatioFine StripPoolCharge
noncomputable section
variable {n m : ℕ} {P : Pair n} {Y Z : Finset ℕ}
def large (n m : ℕ) := 97*height n/100-3-m*step n
def budget (n m : ℕ) := large n m-6*height n/1000
def points (P : Pair n) (r : ℕ → ℕ) (y : ℕ) :=
  (univ : Finset (Fin (n+1) × Bool)).image fun p => out (atRow P (r y)) p.1 p.2

theorem cap (a : 2^128≤n) (l : m≤32) (p : real P)
    (u : Z.card≤2^budget n m+(2^budget n m)*((n+1)*2)) :
    (hit P Z).card≤2^(large n m-1) := by
  have e : 10000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have d : 9*height n/1000≤large n m := last a l
  have b : (n+1)*2≤2^(n+2) := by rw [pow_succ];exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have j : Z.card≤2^(budget n m+(n+2)+1) := by
    rw [pow_succ,pow_add]
    have r := Nat.mul_le_mul_left (2^budget n m) b
    have s := Nat.le_mul_of_pos_right (2^budget n m) (Nat.two_pow_pos (n+2))
    omega
  apply (countHit p Z).trans
  apply (Nat.mul_le_mul b (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ j))).trans
  unfold factor speed tol g budget
  rw [←pow_add,mul_comm 2 (2^_),←pow_succ,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem packing (a : 2^128≤n) (l : m≤32) (p : real P)
    (r : ℕ → ℕ) (s : ∀ y∈Y, r y∈rows P ∧ word (atRow P (r y))=y)
    (h : 2^large n m<Y.card) (z : Z.card≤2^budget n m) :
    ∃ W⊆Y,W.card=2^budget n m ∧
      (∀ y∈W,∀ x∈points P r y,∀ w∈Z,w∈shell n → Strong n w x) ∧
      ∀ y∈W,∀ v∈W,y≠v → ∀ x∈points P r y,∀ w∈points P r v,Strong n x w := by
  let A := points P r
  let L := 2^budget n m
  let K := fun y => y∈Y ∧ ∀ x∈A y,∀ w∈Z,w∈shell n → Strong n w x
  have g := p.1.2.2.2.2.2.2.2.1 P.v p.2.2
  have sh (y) (t : y∈Y) (x) (e : x∈A y) : x∈shell n := by
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp e
    exact (ForestPoolAvoid.far a g p.2.1 (mem_erase.mp (s y t).1).2 j b).1
  have pick (U : Finset ℕ) (u : U.card≤L*((n+1)*2)) :
      ∃ y,K y ∧ (A y).card≤(n+1)*2 ∧ ∀ w∈U,∀ x∈A y,w∈shell n → x∈shell n → Strong n w x := by
    have b := cap a l p (Z:=Z∪U) ((card_union_le ..).trans (Nat.add_le_add z u))
    obtain ⟨y,t,f⟩ := not_subset.mp (show ¬Y⊆hit P (Z∪U) from
      fun d => h.not_ge ((card_le_card d).trans (b.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))))
    have m0 (x) (c : x∈A y) (w) (d : w∈Z∪U) (b : w∈shell n) : Strong n w x := by
      obtain ⟨⟨j,o⟩,_,rfl⟩ := mem_image.mp c
      exact IslandPortRatioLotMask.clear a p (s y t).1 (by rwa [(s y t).2]) j o d b
    refine ⟨y,⟨t,fun x c w d => m0 x c w (mem_union_left _ d)⟩,?_,
      fun w d x c b _ => m0 x c w (mem_union_right _ d) b⟩
    exact card_image_le.trans (by simp)
  obtain ⟨f,u,v⟩ := ForestPoolPack.pack A K (fun w x => w∈shell n → x∈shell n → Strong n w x)
    (fun _ _ q i j => StripPoolAfter.symm (q j i)) L ((n+1)*2) _ le_rfl pick
  have d (i) (t : i<L) (j) (q : j<L) (e : i≠j) (x) (b : x∈A (f i)) (w) (o : w∈A (f j)) :=
    v i t j q e x b w o (sh _ (u i t).1 _ b) (sh _ (u j q).1 _ o)
  refine ⟨(range L).image f,?_,?_,?_,?_⟩
  · intro y t
    obtain ⟨i,b,rfl⟩ := mem_image.mp t
    exact (u i (mem_range.mp b)).1
  · rw [card_image_of_injOn,card_range]
    intro i b j o e
    by_contra h
    have m0 : (A (f i)).Nonempty := ⟨_,mem_image.mpr ⟨(0,false),mem_univ _,rfl⟩⟩
    obtain ⟨x,m1⟩ := m0
    have q := d i (mem_range.mp b) j (mem_range.mp o) h x m1 x (by rwa [←e])
    exact q.1 ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  · intro y t
    obtain ⟨i,b,rfl⟩ := mem_image.mp t
    exact (u i (mem_range.mp b)).2
  intro y t w o e
  obtain ⟨i,b,rfl⟩ := mem_image.mp t
  obtain ⟨j,c,rfl⟩ := mem_image.mp o
  exact d i (mem_range.mp b) j (mem_range.mp c) (fun h => e (congrArg _ h))
#print axioms packing
end
end IslandPortRatioFinePack
