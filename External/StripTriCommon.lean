-- Lean 4.30.0-rc2. Neighbours common to TWO old buckets at once.
-- The two incidences are witnessed by the same replacement row.
import StripTriNetwork
namespace StripTriCommon
open StripTriNetwork StripTriGraph StripTriStamp StripTriCost StripBucketJoint
open GuardDualTable ForestLateTable ForestTriUnique Finset Classical
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

theorem sameBucket {F G : Data n} (a : 5000≤n) (u : Ok F) (v : Ok G)
    (w : Safe F) (t : Safe G) {j k x y : Fin (n+1)}
    (l : F.h k<F.h j) (p : F.h j=G.h x) (q : F.h k=G.h y)
    (c : tag F j=tag G x) (d : tag F k=tag G y)
    (b : F.z j=G.z x ∨ F.v k=G.v y) :
    self F j k=self G x y := by
  have r : color F j k=color G x y := by
    have e : timers F j=timers G x := congrArg Prod.fst c
    have f : timers F k=timers G y := congrArg Prod.fst d
    have i : green F j-hi F j=green G x-hi G x := congrArg (fun u : Tag => u.2.1.1) c
    have h : red F k-hi F k=red G y-hi G y := congrArg (fun u : Tag => u.2.1.2) d
    rw [color,color,e,f,i,h]
  have b' : G.h y<G.h x := by omega
  have L := (neighbors a u w l).2.2 _ (w _ _ l)
  have R := (neighbors a v t b').2.2 _ (t _ _ b')
  have e : wordAt F j k=wordAt G x y := by
    rcases b with z|z
    · rw [← L.2.2.1,← R.2.2.1,p,q,r]
      simp only [z]
    rw [← L.2.2.2,← R.2.2.2,p,q,r]
    simp only [z]
  rw [self,self,e,p,q,r]

def replace (F : Data n) (j r k : Fin (n+1)) (z v : ℕ) :=
  ∃ (W : Finset ℕ) (E : ℕ → Data n), live W E ∧
    ∃ i∈W, ∃ x y t, (E i).h x=F.h j ∧ (E i).h y=F.h r ∧ (E i).h t=F.h k ∧
      code (E i) x y t=code F j r k ∧ (E i).z y=F.z r ∧ (E i).v y=F.v r ∧
      (E i).z x=z ∧ (E i).v t=v

theorem lift {F : Data n} (a : 5000≤n) (s : Ok F) {j r k} {z v}
    (m : (z,v)∈slice F j r k) : replace F j r k z v := by
  obtain ⟨W,E,b,i,p,x,y,t,l,q,d,c,e⟩ := again m
  obtain ⟨g,h⟩ := middle a (ok (source b.1.1 p)) s q c
  exact ⟨W,E,b,i,p,x,y,t,l,q,d,c,g,h,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩

theorem bothWays {F : Data n} (a : 5000≤n) (u : Ok F) (s : Safe F) {j r k}
    (b : F.h k<F.h r) (l : F.h r<F.h j) {z v} (m : replace F j r k z v) :
    (z=F.z j → (z,v)∈self F j k ∧ (F.z r,v)∈self F r k) ∧
    (v=F.v k → (z,v)∈self F j k ∧ (z,F.v r)∈self F j r) := by
  obtain ⟨W,E,g,i,p,x,y,t,P,Q,R,c,d,e,rfl,rfl⟩ := m
  have o := ok (source g.1.1 p)
  have T := fit (source g.1.1 p)
  have A : tag F j=tag (E i) x := congrArg (fun w : Code => w.1.1) c.symm
  have B : tag F r=tag (E i) y := congrArg (fun w : Code => w.1.2.1) c.symm
  have C : tag F k=tag (E i) t := congrArg (fun w : Code => w.1.2.2) c.symm
  have L := sameBucket a u o s T (b.trans l) P.symm R.symm A C
  constructor
  · intro f
    rw [L (.inl f.symm),sameBucket a u o s T b Q.symm R.symm B C (.inl d.symm)]
    exact ⟨T x t (by omega),by rw [← d];exact T y t (by omega)⟩
  intro f
  rw [L (.inr f.symm),sameBucket a u o s T l P.symm Q.symm A B (.inr e.symm)]
  exact ⟨T x t (by omega),by rw [← e];exact T x y (by omega)⟩

def lows (F : Data n) (j r k : Fin (n+1)) :=
  (StripGateCore.row (slice F j r k) Prod.fst (F.z j,F.v k)).image Prod.snd
def highs (F : Data n) (j r k : Fin (n+1)) :=
  (StripGateCore.row (slice F j r k) Prod.snd (F.z j,F.v k)).image Prod.fst

theorem common (a : 5000≤n) (g : live S D) {i} (p : i∈S) {j r k}
    (b : (D i).h k<(D i).h r) (l : (D i).h r<(D i).h j) :
    let F := D i
    lim n (F.h j) (F.h r-F.h k)<(lows F j r k).card ∧
    lim n (F.h j) (F.h j-F.h r)<(highs F j r k).card ∧
    (∀ v∈lows F j r k, replace F j r k (F.z j) v ∧
      (F.z j,v)∈self F j k ∧ (F.z r,v)∈self F r k) ∧
    (∀ z∈highs F j r k, replace F j r k z (F.v k) ∧
      (z,F.v k)∈self F j k ∧ (z,F.v r)∈self F j r) := by
  have t := stable a g p b l _ (member g p j r k)
  have s := source g.1.1 p
  have u := ok s
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [lows,card_image_of_injOn]
    · exact t.1
    intro x q y h e
    exact Prod.ext ((mem_filter.mp q).2.trans (mem_filter.mp h).2.symm) e
  · rw [highs,card_image_of_injOn]
    · exact t.2
    intro x q y h e
    exact Prod.ext e ((mem_filter.mp q).2.trans (mem_filter.mp h).2.symm)
  · intro v m
    obtain ⟨⟨x,y⟩,t,rfl⟩ := mem_image.mp m
    obtain ⟨q,r⟩ := mem_filter.mp t
    change x=(D i).z j at r
    subst x
    have z := lift a u q
    exact ⟨z,(bothWays a u (fit s) b l z).1 rfl⟩
  intro z m
  obtain ⟨⟨x,y⟩,t,rfl⟩ := mem_image.mp m
  obtain ⟨q,r⟩ := mem_filter.mp t
  change y=(D i).v k at r
  subst y
  have v := lift a u q
  exact ⟨v,(bothWays a u (fit s) b l v).2 rfl⟩

#print axioms sameBucket
#print axioms lift
#print axioms bothWays
#print axioms common
end
end StripTriCommon
