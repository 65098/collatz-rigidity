-- Lean 4.30.0-rc2. Every entry uses the clocks AND THE WITNESS
-- of its own actual row. No new choice of the edge or its realization.
import StripBucketMatrix
namespace StripBucketJoint
open StripBucketMatrix GuardDualTable GuardDualSync StripGateDual StripGatePixel
open StripGateBridge StripGateBuckets ForestGateFamily ForestGateUniversal
open GateTest Finset Filter Classical ForestDualGate
noncomputable section
variable {n : ℕ}

def timers (D : Data n) (j : Fin (n+1)) : StripGateFixed.Data :=
  ((D.m j,o D j),(D.t j,p D j))
def hi (D : Data n) (j : Fin (n+1)) := digit (D.h j) (precision n) (X D j)
def green (D : Data n) (j : Fin (n+1)) :=
  phase (D.h j) (precision n) (D.z j) (D.m j) (o D j)
def red (D : Data n) (j : Fin (n+1)) :=
  phase (D.h j) (precision n) (D.v j) (D.t j) (p D j)
def color (D : Data n) (j k : Fin (n+1)) : StripGateFixed.Color :=
  ((timers D j,timers D k),green D j-hi D j,red D k-hi D k)
def wordAt (D : Data n) (j k : Fin (n+1)) :=
  hi D j % 2^(precision n-(D.h j-D.h k))
def self (D : Data n) (j k : Fin (n+1)) :=
  bucket n (D.h j) (D.h k) (color D j k) (wordAt D j k)
def Safe (D : Data n) :=
  ∀ j k, D.h k<D.h j → (D.z j,D.v k)∈self D j k

theorem own {D : Data n} (a : 5000≤n) (u : Ok D) (t : Clean D)
    {j k} (l : D.h k<D.h j) :
    (D.z j,D.v k)∈StripGateCore.core n (D.h j) (D.h k) ∧
    (D.z j,D.v k)∈self D j k := by
  obtain ⟨pj,bj,fj,gj,mj,tj,cj,nj⟩ := u.2 j
  obtain ⟨pk,bk,fk,gk,mk,tk,ck,nk⟩ := u.2 k
  have x : prefixAt (X D j) (D.h k)=X D k :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))
  have e : bridge n (D.h j) (D.h k) (X D j) (D.z j) (D.v k) :=
    ⟨bj,x.symm ▸ bk,_,_,fj,by rw [x];exact gk⟩
  have r : X D j∈ForestCoreFilter.clean both (D.h j) :=
    Finset.mem_sdiff.mpr ⟨mem_inter.mpr ⟨bj,bj⟩,fun v => t j (mem_union_left _ v)⟩
  have orig := ForestCoreFilter.inside r pj a pk l e
  have w : X D j∉StripGateAvoid.loss StripGateBuckets.drop (D.h j) :=
    fun v => t j (mem_union_right _ v)
  have localPin (i) :
      hi D i≤green D i ∧ green D i≤hi D i+1 ∧ hi D i≤red D i ∧ red D i≤hi D i+2 := by
    obtain ⟨b,g,f,h,m,r,c,s⟩ := u.2 i
    exact pinBoth g (tune a b).1
      (show twin _ _ _ _ (green D i) (red D i) from ⟨_,_,_,_,f,h,m,r,c,s,rfl,rfl⟩)
  have v := localPin j
  have b := localPin k
  have H := Nat.mul_le_mul_left 6 l.le
  have A : color D j k∈StripGateFixed.colors (D.h j) :=
    mem_product.mpr ⟨mem_product.mpr ⟨StripGateFixed.stamp mj tj,
      StripGateFixed.stamp (mk.trans H) (tk.trans H)⟩,
      mem_product.mpr ⟨mem_range.mpr (show green D j-hi D j<2 by omega),
        mem_range.mpr (show red D k-hi D k<3 by omega)⟩⟩
  have J : StripGateFixed.left n (D.h j) (D.z j) (color D j k)=hi D j := by
    change green D j-(green D j-hi D j)=hi D j
    omega
  have K : StripGateFixed.right n (D.h k) (D.v k) (color D j k)=hi D k := by
    change red D k-(red D k-hi D k)=hi D k
    omega
  have P : StripGateFixed.realPair n (D.h j) (D.h k) (color D j k) (D.z j,D.v k) := by
    refine ⟨X D j,D.z k,D.v j,bj,?_,⟨fj,gj,rfl,rfl,cj,nj⟩,?_,J,?_⟩
    · rw [x];exact bk
    · rw [x];exact ⟨fk,gk,rfl,rfl,ck,nk⟩
    rw [x];exact K
  have y := StripGateBuckets.inside w a pj pk l e orig A P
  rw [StripGateFixed.topWord,J] at y
  exact ⟨orig,y⟩

theorem neighbors {D : Data n} (a : 5000≤n) (u : Ok D) (s : Safe D)
    {j k} (l : D.h k<D.h j) :
    (D.z j,D.v k)∈self D j k ∧ StripGateCore.stable (limit n (D.h j) (D.h k)) (self D j k) ∧
    ∀ e∈self D j k, e∈StripGateCore.core n (D.h j) (D.h k) ∧
      StripGateFixed.realPair n (D.h j) (D.h k) (color D j k) e ∧
      StripGateFixed.topWord n (D.h j) (D.h k) (color D j k) e.1=wordAt D j k ∧
      StripGateFixed.lowWord n (D.h j) (D.h k) (color D j k) e.2=wordAt D j k :=
  ⟨s j k l,StripGateBuckets.full a (u.2 j).1 (u.2 k).1 l _ _,
    fun _ m => StripGateBuckets.word a (u.2 j).1 (u.2 k).1 l m⟩

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Matrix S D ∧
      (∀ i∈S, ForestCoreMatrix.Deep (D i)) ∧ (∀ i∈S, Safe (D i)) ∧
      2^bits n < (S.card+1)*2^fee n := by
  apply ((StripBucketMatrix.forced bad).and_eventually (eventually_ge_atTop 5000)).mono
  rintro n ⟨⟨S,D,m,c,g⟩,a⟩
  exact ⟨S,D,m,fun i r _ _ l => (own a (m.1 i r) (c i r) l).1,
    fun i r _ _ l => (own a (m.1 i r) (c i r) l).2,g⟩
#print axioms own
#print axioms neighbors
#print axioms forced
end
end StripBucketJoint
