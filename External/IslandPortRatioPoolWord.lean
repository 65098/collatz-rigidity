-- Lean 4.30.0-rc2. One row word covers every projected column in the block.
import IslandPortRatioPoolMatch
import ForestCommonMany
namespace IslandPortRatioPoolWord
open ForestGateFamily ForestGateUniversal ForestPoolPairs GuardLinkFan GuardDualTable
open StripGateBridge StripGatePixel StripBucketJoint Finset Classical
open IslandPortRatioPalette IslandPortRatioPoolRange IslandPortRatioPoolMatch StripTriStamp
noncomputable section
variable {n : ℕ}
def cut (n : ℕ) := (n+1)^6-height n
def bits (n : ℕ) := (n+2)^6+1-cut n
def word (D : Data n) := D.y/2^cut n%2^bits n
theorem project {D : Data n} (u : Ok D) (j) :
    hi D j=word D%2^(D.h j+1-cut n)/2^(D.h j+1-precision n-cut n) := by
  have e := (u.2 j).1.1
  have l := (u.2 j).1.2
  have q : cut n≤D.h j+1-precision n := by unfold cut precision;omega
  unfold word
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by unfold bits;omega))]
  unfold hi digit X prefixAt
  conv_lhs =>
    arg 2
    rw [show D.h j+1-precision n=cut n+(D.h j+1-precision n-cut n) by omega,pow_add]
  rw [←Nat.div_div_eq_div_mul]
  conv_lhs =>
    arg 1;arg 1;arg 2
    rw [show D.h j+1=cut n+(D.h j+1-cut n) by omega,pow_add]
  rw [Nat.mod_mul_right_div_self]

def atRow (P : Pair n) (x : ℕ) := (rowPort P).D x
def rows (P : Pair n) := (rowPort P).S.erase (rowPort P).i
def words (P : Pair n) := (rows P).image fun x => word (atRow P x)

theorem info {P : Pair n} (t : real P) {x : ℕ} (s : x∈rows P) (j) :
    Ok (atRow P x) ∧ ((atRow P x).h j,tag (atRow P x) j)=(key P).2 j := by
  have g := t.1.2.2.2.2.2.2.1 P.v t.2.2
  have d := g.1.1.1.1
  have m := (mem_erase.mp s).2
  exact ⟨(GuardLinkSuffix.labels g m).1,Prod.ext (d.1.1.1.1.2.1 x m _ g.2.1 j).1
    (d.2.2.1 x m _ g.2.1 j)⟩
theorem same {P Q : Pair n} (a : 2^128≤n) (t : real P) (u : real Q)
    (h : key P=key Q) {x y : ℕ} (s : x∈rows P) (r : y∈rows Q)
    (e : word (atRow P x)=word (atRow Q y)) (j) :
    (atRow P x).z j=(atRow Q y).z j ∧ (atRow P x).v j=(atRow Q y).v j := by
  obtain ⟨p,b⟩ := info t s j
  obtain ⟨q,c⟩ := info u r j
  rw [h,←c] at b
  obtain ⟨l,o⟩ := Prod.mk.inj b
  apply determine (by omega) p q l o
  rw [project p,project q,e,l]

theorem supply {P : Pair n} (a : 2^128≤n) (p : real P) :
    words P⊆range (2^bits n) ∧ N n-1≤(words P).card := by
  constructor
  · intro z r
    obtain ⟨x,_,rfl⟩ := mem_image.mp r
    exact mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  have g := p.1.2.2.2.2.2.2.1 P.v p.2.2
  have m := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 (P.D P.v).c (P.D P.v).c).2
  have d : Set.InjOn (fun x => word (atRow P x)) (rows P) := by
    intro x s y t e
    exact m (mem_erase.mp s).2 (mem_erase.mp t).2 (same a p p rfl s t e _).2
  unfold words
  rw [card_image_of_injOn d,rows,rowPort,card_erase_of_mem g.2.1]
  exact Nat.sub_le_sub_right g.1.1.1.2.2 _
#print axioms supply
end
end IslandPortRatioPoolWord
