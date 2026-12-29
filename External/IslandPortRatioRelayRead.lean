-- Lean 4.30.0-rc2
import IslandPortRatioRelayTop
import IslandPortRatioRelayPool
import IslandPortRatioGroupJoint
namespace IslandPortRatioRelayRead
open ForestGateFamily Finset Classical FloorVisits StripPreSpan StripNearTest CrossScale Clock24
open IslandPortRatioRelayChain IslandPortRatioDirectPack IslandPortRatioRelayDrop
open IslandPortRatioGroupPrice IslandPortRatioRelayDensity IslandPortRatioRelayTop
open IslandPortRatioRelayMask GuardDualTable GuardLinkFlowReal IslandPortRatioRelayAvoid
noncomputable section
variable {n b z : ℕ} {D : ℕ → Data n} {V : Finset ℕ}

def read (b y : ℕ) := if h : ∃ t, run y t≤2^b then run y (Nat.find h) else y
theorem read_eq {x y t : ℕ} (p : Landing (2^b) x y t) : read b x=y := by
  have h : ∃ u,run x u≤2^b := ⟨t,by rw [p.1];exact p.2.1⟩
  rw [read,dif_pos h]
  have e : Nat.find h=t := le_antisymm (Nat.find_min' h (by rw [p.1];exact p.2.1))
    (le_of_not_gt fun e => (p.2.2 _ e).not_ge (Nat.find_spec h))
  rw [e,p.1]
def endB (n z : ℕ) := run z (height n)
theorem follow (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) (u : z∈shell n)
    (w : z∉blocked n) (l : b≤IslandPortRatioRelayTop.top n) (p : stop n≤b) :
    ∃ t,height n<t ∧ t≤5*height n ∧ Landing (2^b) z (read b (endB n z)) t ∧
      clean n b (run z t) ∧ run z (t+b)≤2^(4*b/5) := by
  obtain ⟨t,T,L,c,d⟩ := every u w (by unfold IslandPortRatioRelayTop.top at l;omega : b≤height n) p
  have v := late a r u l L.2.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v.le
  have M : Landing (2^b) (endB n z) (run z (height n+j)) j := by
    refine ⟨(shifted ..).symm,L.2.1,?_⟩
    intro i I
    unfold endB;rw [←shifted];exact L.2.2 _ (by omega)
  rw [read_eq M]
  exact ⟨_,v,T,L,c,d⟩
def Spread (D : ℕ → Data n) (V : Finset ℕ) :=
  ∀ X : ℕ → ℕ,(∀ i∈V,∃ j c,out (D i) j c=X i) →
    2^(IslandPortRatioRelayTop.top n)<(V.image (fun i => endB n (X i))).card*loss n ∧
    ∀ b,stop n≤b → b≤IslandPortRatioRelayTop.top n →
      2^b<(V.image (fun i => read b (endB n (X i)))).card*loss n
theorem spread (a : 2^128≤n) (o : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (s : V⊆range (sizeN n)) (h : (sizeN n-V.card)*factor n<sizeN n) : Spread D V := by
  intro X hx
  choose! j c e using hx
  have u i (I : i∈V) := mem_range.mp (s I)
  have sh : ∀ i∈V,X i∈shell n := by
    intro i I;rw [←e i I];exact StripPoolFour.inside a (o.1 i (u i I)).1 _ _
  have d b (p : stop n≤b) (l : b≤IslandPortRatioRelayTop.top n) :
      2^b<(V.image (fun i => read b (endB n (X i)))).card*loss n := by
    have R i (I : i∈V) := r i (u i I) (j i) (c i)
    choose! T H using fun i (I : i∈V) => follow a (z:=X i)
      (by rw [←e i I];exact (R i I).1) (sh i I) (by rw [←e i I];exact (R i I).2) l p
    apply IslandPortRatioRelayTop.density a h l (by unfold stop at p;omega) sh _
      (T:=T) (fun i I => ⟨(H i I).2.1,(H i I).2.2.1⟩)
    intro i I k K ne
    rw [←e i I,←e k K];exact o.2 i (u i I) k (u k K) ne _ _ _ _
  refine ⟨?_,d⟩
  have v := IslandPortRatioRelayAfter.size a
  have m := d _ (by unfold IslandPortRatioRelayTop.top;omega) (le_refl (IslandPortRatioRelayTop.top n))
  apply lt_of_lt_of_le m
  apply Nat.mul_le_mul_right
  simpa only [image_image,Function.comp_def] using
    (card_image_le (s:=V.image (fun i => endB n (X i))) (f:=read (IslandPortRatioRelayTop.top n)))
#print axioms spread
end
end IslandPortRatioRelayRead
