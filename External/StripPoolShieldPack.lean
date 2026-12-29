-- Lean 4.30.0-rc2. Strengthen IslandPortRatioLotMask.clear and IslandPortRatioFinePack.packing.
-- Reuse their exact hit count. No new exclusions are charged.
import StripPoolShield
namespace StripPoolShieldPack
open IslandPortRatioLot IslandPortRatioOrdered IslandPortRatioLotKeys StripPoolBeyond
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest ForestPoolPairs StripPreSpan StripFuzzySpan
open IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioPoolWord
noncomputable section
variable {n : ℕ}

open StripPoolShield IslandPortRatioLotMask IslandPortRatioFinePack
variable {m : ℕ} {P : Pair n} {Y Z : Finset ℕ}
theorem clear {P : Pair n} {Z : Finset ℕ} {x : ℕ} (a : 2^128≤n) (p : real P)
    (u : x∈rows P) (b : word (atRow P x)∉hit P Z) (j : Fin (n+1)) (c : Bool)
    {z} (e : z∈Z) (s : z∈shell n) : Shield n z (out (atRow P x) j c) := by
  have h := p.1.2.2.2.2.2.2.2.1 P.v p.2.2
  have d := (ForestPoolAvoid.far a h p.2.1 (mem_erase.mp u).2 j c).1
  apply StripPoolShield.lift a (U:=Z) e s d
  intro y t _ q
  apply b
  refine mem_biUnion.mpr ⟨(j,c),mem_univ _,mem_image.mpr ⟨x,mem_filter.mpr ⟨u,?_⟩,rfl⟩⟩
  apply mem_biUnion.mpr
  refine ⟨y,t,mem_Icc.mpr ?_⟩
  change y-(tol n-1)≤out (atRow P x) j c ∧ out (atRow P x) j c≤y+(tol n-1)
  exact ⟨Nat.sub_le_iff_le_add.mpr q.1,q.2⟩

theorem packing (a : 2^128≤n) (l : m≤32) (p : real P)
    (r : ℕ → ℕ) (s : ∀ y∈Y, r y∈rows P ∧ word (atRow P (r y))=y)
    (h : 2^large n m<Y.card) (z : Z.card≤2^budget n m) :
    ∃ W⊆Y,W.card=2^budget n m ∧
      (∀ y∈W,∀ x∈points P r y,∀ w∈Z,w∈shell n → Shield n w x) ∧
      ∀ y∈W,∀ v∈W,y≠v → ∀ x∈points P r y,∀ w∈points P r v,Shield n x w := by
  let A := points P r
  let L := 2^budget n m
  let K := fun y => y∈Y ∧ ∀ x∈A y,∀ w∈Z,w∈shell n → Shield n w x
  have g := p.1.2.2.2.2.2.2.2.1 P.v p.2.2
  have sh (y) (t : y∈Y) (x) (e : x∈A y) : x∈shell n := by
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp e
    exact (ForestPoolAvoid.far a g p.2.1 (mem_erase.mp (s y t).1).2 j b).1
  have pick (U : Finset ℕ) (u : U.card≤L*((n+1)*2)) :
      ∃ y,K y ∧ (A y).card≤(n+1)*2 ∧ ∀ w∈U,∀ x∈A y,w∈shell n → x∈shell n → Shield n w x := by
    have b := IslandPortRatioFinePack.cap a l p (Z:=Z∪U) ((card_union_le ..).trans (Nat.add_le_add z u))
    obtain ⟨y,t,f⟩ := not_subset.mp (show ¬Y⊆hit P (Z∪U) from
      fun d => h.not_ge ((card_le_card d).trans (b.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))))
    have m0 (x) (c : x∈A y) (w) (d : w∈Z∪U) (b : w∈shell n) : Shield n w x := by
      obtain ⟨⟨j,o⟩,_,rfl⟩ := mem_image.mp c
      exact StripPoolShieldPack.clear a p (s y t).1 (by rwa [(s y t).2]) j o d b
    refine ⟨y,⟨t,fun x c w d => m0 x c w (mem_union_left _ d)⟩,?_,
      fun w d x c b _ => m0 x c w (mem_union_right _ d) b⟩
    exact card_image_le.trans (by simp)
  obtain ⟨f,u,v⟩ := ForestPoolPack.pack A K (fun w x => w∈shell n → x∈shell n → Shield n w x)
    (fun _ _ q i j => StripPoolShield.symm (q j i)) L ((n+1)*2) _ le_rfl pick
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
    exact q.1.1 ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  · intro y t
    obtain ⟨i,b,rfl⟩ := mem_image.mp t
    exact (u i (mem_range.mp b)).2
  intro y t w o e
  obtain ⟨i,b,rfl⟩ := mem_image.mp t
  obtain ⟨j,c,rfl⟩ := mem_image.mp o
  exact d i (mem_range.mp b) j (mem_range.mp c) (fun h => e (congrArg _ h))

#print axioms packing
end
end StripPoolShieldPack
