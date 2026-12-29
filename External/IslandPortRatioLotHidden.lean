-- Lean 4.30.0-rc2. Matched nonpivot outputs coexist with the Strong packing, outside its lots.
import IslandPortRatioLotKeys
namespace IslandPortRatioLotHidden
open IslandPortRatioLot IslandPortRatioOrdered IslandPortRatioLotKeys
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest ForestPoolPairs
open IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioPoolWord IslandPortRatioPoolJoint
noncomputable section
variable {n : ℕ}
def data (f : ℕ → Sample n) (v : ℕ → ℕ) (i : ℕ) := asPair (f i).1 (v i)
theorem hidden (a : 2^128≤n) {f : ℕ → Sample n} (p : Ordered (countB n) Twin f)
    {m : ℕ} (d : m≤24) :
    ∃ (v : ℕ → ℕ) (W E : Finset ℕ) (r : ℕ → ℕ → ℕ), W⊆range (countB n) ∧
      2^((97-4*m)*height n/100)<W.card ∧ E.card=m ∧
      (∀ i∈W,real (data f v i) ∧ (v i,((f i).1.D (v i)).i)∈(f i).2 ∧
        (∀ j b, out (row (data f v i)) j b∈lot (f i)) ∧
        Set.InjOn (r i) E ∧ ∀ y∈E,r i y∈rows (data f v i) ∧
          (v i,r i y)∉(f i).2 ∧ ∀ j b,∀ z∈lot (f i),
            Strong n z (out (atRow (data f v i) (r i y)) j b)) ∧
      ∀ i∈W,∀ k∈W,key (data f v i)=key (data f v k) ∧
        ∀ y∈E,∀ j b,out (atRow (data f v i) (r i y)) j b=
          out (atRow (data f v k) (r k y)) j b := by
  obtain ⟨v,V,h,q,t,c⟩ := pivots a p
  let D := data f v
  have ok : ∀ i∈V,real (D i) := fun i u => (t i u).1
  obtain ⟨E,e,W,u,w,s⟩ := chooseRows a q ok d
  have g : ∀ i∈W,∀ y∈E,∃ x∈rows (D i),word (atRow (D i) x)=y :=
    fun i r _ l => mem_image.mp (s i r l)
  choose! r b o using g
  have sameOut (i) (l : i∈W) (k) (k0 : k∈W) (y) (y0 : y∈E) (j) (d0 : Bool) :
      out (atRow (D i) (r i y)) j d0=out (atRow (D k) (r k y)) j d0 := by
    have z := same a (ok i (u l)) (ok k (u k0)) (c i (u l) k (u k0)) (b i l y y0)
      (b k k0 y y0) ((o i l y y0).trans (o k k0 y y0).symm) j
    cases d0;exact z.1;exact z.2
  have x := card_pos.mp ((Nat.two_pow_pos _).trans w)
  let k := W.max' x
  have j0 : k∈W := max'_mem _ _
  have k1 := mem_range.mp (h (u j0))
  refine ⟨v,W.erase k,E,r,((erase_subset ..).trans u).trans h,?_,e,?_,?_⟩
  · rw [card_erase_of_mem j0]
    have h0 : 10000≤height n := by
      have := Nat.le_self_pow (by decide : 6≠0) (n+1)
      unfold height;omega
    have z0 : (97-4*m)*height n/100<(98-4*m)*height n/100 := by
      rw [show 98-4*m=97-4*m+1 by omega,add_mul,one_mul];omega
    have := Nat.pow_lt_pow_right (by decide : 1<2) z0
    omega
  · intro i l
    obtain ⟨ne,li⟩ := mem_erase.mp l
    have lt : i<k := lt_of_le_of_ne (le_max' W i li) ne
    have I := (p.1 i (lt.trans k1)).1
    have A := (t i (u li)).2
    refine ⟨ok i (u li),A,fun j d0 => selected a I A j d0,?_,?_⟩
    · intro y o0 y' o1 g0
      exact (o i li y o0).symm.trans ((congrArg (fun x => word (atRow (D i) x)) g0).trans (o i li y' o1))
    intro y o0
    have R (j : Fin (n+1)) (d0 : Bool) :
        out (atRow (D i) (r i y)) j d0∈Universe (f k).1 := by
      rw [sameOut i li k j0 y o0 j d0]
      exact allRows a (p.1 k k1).1 (v:=v k) (x:=r k y)
        (ok k (u j0)).2.2 (mem_erase.mp (b k j0 y o0)).2 j d0
    exact ⟨b i li y o0,fun e0 => excluded p k1 lt (R 0 true) (selected a I e0 0 true),
      fun j d0 z m0 => p.2 k k1 i lt z m0 _ (R j d0)⟩
  intro i l j m0
  have il := (mem_erase.mp l).2
  have jl := (mem_erase.mp m0).2
  exact ⟨c i (u il) j (u jl),sameOut i il j jl⟩
#print axioms hidden
end
end IslandPortRatioLotHidden
