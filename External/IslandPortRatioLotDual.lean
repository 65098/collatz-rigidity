-- Lean 4.30.0-rc2. A legal history policy with Shield on all selected nonpivot rows.
import IslandPortRatioLotUnion
namespace IslandPortRatioLotDual
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolFork StripPoolSample StripPoolPolicy StripPoolOnline ForestPoolPairs
open IslandPortRatioPoolWord IslandPortRatioFinePack StripPoolShield StripPoolShieldHistory
noncomputable section
variable {n : ℕ}
open IslandPortRatioLotShield StripPoolShieldCap StripNearTest
open IslandPortRatioLotUnion
variable {f : ℕ → Sample n}
def Place (P : Sample n) (D : Data n) :=
  ∃ i∈rows (peer P.1), (pivot P.1,i)∈P.2 ∧ atRow (peer P.1) i=D
theorem member {P : Sample n} {D : Data n} (a : 2^128≤n) (v : Valid P) (s : Place P D) :
    Ok D ∧ ∀ j b,out D j b∈lot P := by
  obtain ⟨i,_,e,rfl⟩ := s
  exact ⟨(facts v e).1,IslandPortRatioLot.selected a v e⟩
theorem internal {P : Sample n} {D G : Data n} (u : Done (policy n) P)
    (p : Place P D) (q : Place P G) (ne : D.z 0≠G.z 0) :
    ∀ j b k c,Shield n (out D j b) (out G k c) := by
  obtain ⟨i,I,s,rfl⟩ := p
  obtain ⟨j,J,t,rfl⟩ := q
  obtain ⟨U,_,_,h,e⟩ := u
  have m (x) (X : x∈rows (peer P.1)) (r : (pivot P.1,x)∈P.2) : x∈U := by
    rw [congrArg Prod.snd e] at r
    obtain ⟨y,Y,E⟩ := mem_image.mp r
    have d : y=x := congrArg Prod.snd E
    rw [d] at Y
    exact (mem_insert.mp Y).resolve_left (mem_erase.mp X).1
  exact h i (m i I s) j (m j J t) (by rintro rfl;exact ne rfl)
def Bundle (f : ℕ → Sample n) (S : Finset ℕ) (D : ℕ → Data n) :=
  S.card=count n*num n ∧
  (∀ z∈S,(D z).z 0=z ∧ Ok (D z) ∧ ∃ i<count n,Place (f i) (D z) ∧
    ∀ j b,out (D z) j b∈lot (f i) ∧ out (D z) j b∈shell n) ∧
  ∀ z∈S,∀ w∈S,z≠w → ∀ j b k c,Shield n (out (D z) j b) (out (D w) k c)
theorem dual (a : 2^128≤n) (o : History (count n) f)
    (ch : Chose (rule n) f (count n)) : ∃ S D,Bundle f S D := by
  obtain ⟨S,h,g,_⟩ := pool a o ch (range (count n)) Subset.rfl
  rw [card_range] at h
  have v (z) (Z : z∈S) : ∃ i<count n,∃ D : Data n,Place (f i) D ∧ D.z 0=z := by
    obtain ⟨i,I,_,j,J,e,t⟩ := g z Z
    exact ⟨i,mem_range.mp I,_,⟨j,J,e,rfl⟩,t⟩
  have : Nonempty (Data n) := ⟨atRow (peer (f 0).1) 0⟩
  choose! i I D d e using v
  have l (z) (Z : z∈S) := member a (o.1 _ (I z Z)).1 (d z Z)
  refine ⟨S,D,h,?_,?_⟩
  · intro z Z
    exact ⟨e z Z,(l z Z).1,_,I z Z,d z Z,fun j b =>
      ⟨(l z Z).2 j b,inside a (o.1 _ (I z Z)).1 ((l z Z).2 j b)⟩⟩
  intro z Z w W ne j b k c
  by_cases r : i z=i w
  · have t := d z Z
    rw [r] at t
    exact internal (ch _ (I w W)) t (d w W) (by rwa [e z Z,e w W]) j b k c
  exact different o (I z Z) (I w W) r _ ((l z Z).2 j b) _ ((l w W).2 k c)
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D := by
  apply (StripPoolShieldResult.forced bad).mono
  rintro n ⟨a,g⟩
  obtain ⟨f,_,o,h,_⟩ := g _ (legal a)
  exact ⟨a,f,o,h,dual a o h⟩
#print axioms dual
#print axioms forced
end
end IslandPortRatioLotDual
