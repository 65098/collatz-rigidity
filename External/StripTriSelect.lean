-- Lean 4.30.0-rc2. Generalize StripBucketWide / StripBucketMatrix to
-- allow an arbitrary summable family of forbidden sources, before selection.
import StripTriGraph
namespace StripTriClean
open ForestDualFilter StripGateClock Finset Classical
noncomputable section
variable (reject : ℕ → Finset ℕ)
def banned (j : ℕ) := StripBucketClean.banned j ∪ reject j
def clean (S : ℕ → Finset ℕ) (j : ℕ) := joint S j \ banned reject j
theorem retain (paid : Summable (scaled reject)) {S : ℕ → Finset ℕ} (s : ∀ j, S j ⊆ Good j)
    (v : ¬Summable (scaled S)) : ¬Summable (scaled (clean reject S)) := by
  intro a
  apply StripBucketClean.retain s v
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _ (a.add paid)
  intro j
  have sub : StripBucketClean.clean S j ⊆ clean reject S j ∪ reject j := by
    intro x m
    obtain ⟨u,t⟩ := mem_sdiff.mp m
    by_cases e : x∈reject j
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨u,fun h => (mem_union.mp h).elim t e⟩)
  unfold scaled
  rw [← add_div,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card sub).trans (card_union_le _ _))) (by positivity)) (by positivity)
end
#print axioms retain
end StripTriClean

namespace StripTriWide
open ForestGateFamily ForestGateUniversal IslandPortGateNormal IslandPortGateLists IslandPortGateDest
open GateTest FloorVisits CrossScale Clock24 Finset Classical Filter ForestDualGate StripGatePixel
variable (reject : ℕ → Finset ℕ)
def Free (n : ℕ) (Z F : Finset ℕ) :=
  ∃ (y : ℕ) (I : Finset ℕ), n<I.card ∧ ∀ j∈I, InBlock j n ∧
    prefixAt y j ∈ IslandPortDigitGate.pool j ∧ prefixAt y j ∉ StripGateRepeat.bad j ∧ prefixAt y j ∈ StripGateDual.both j ∧
    prefixAt y j ∉ StripTriClean.banned reject j ∧
    ∀ m z, Landing (2^height n) (prefixAt y j) z m →
      (ready n z ∧ dest n z∉Z) ∧ phase j (bits n) z m (Clock24.odds (prefixAt y j) m) ∉ F

theorem forced (paid : Summable (StripGateClock.scaled reject)) (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∀ Z F : Finset ℕ, Z.card≤cap n → F.card≤cap n → Free reject n Z F := by
  by_contra fail
  obtain ⟨N,h⟩ := eventually_atTop.mp ((not_frequently.mp fail).and (eventually_ge_atTop (2^128)))
  have ex (n : ℕ) : ∃ Z F : Finset ℕ, N≤n →
      Z.card ≤ cap n ∧ F.card≤cap n ∧ ¬Free reject n Z F := by
    by_cases l : N≤n
    · have a := (h n l).1
      push Not at a
      obtain ⟨Z,F,c,d,m⟩ := a
      exact ⟨Z,F,fun _ => ⟨c,d,m⟩⟩
    exact ⟨∅,∅,fun t => (l t).elim⟩
  choose Z F hz using ex
  let A := fun j n => N≤n ∧ InBlock j n
  let D : Book := fun j b => if t : ∃ n, A j n then
    if b=height t.choose then irregular t.choose else if b=lower t.choose then Z t.choose else ∅
    else ∅
  have small : ForestGateTrim.Small D := by
    apply Eventually.of_forall
    intro j b _ _
    unfold D
    split
    next t =>
      obtain ⟨l,u⟩ := t.choose_spec
      split
      next e => rw [e]; exact firstCost (h _ l).2 u
      split
      next e =>
        rw [e]
        exact (Nat.mul_le_mul_left _ (hz _ l).1).trans (ForestDualGate.secondCost u)
      simp
    simp
  have ns := survives small (h N le_rfl).2 (F:=F) (fun n l => (hz n l).2.1) bad
  have ns' := StripTriClean.retain reject paid (S:=U D N F)
    (fun j _ m => (mem_sdiff.mp (ForestGateKept.sub D j (mem_sdiff.mp m).1)).1) ns
  have s : ∀ j, StripTriClean.clean reject (U D N F) j ⊆ IslandPortLowShare.edge j :=
    fun j _ m => StripGateDual.edgeOf (mem_filter.mp (mem_inter.mp (mem_sdiff.mp m).1).2).1
  obtain ⟨n,⟨y,T,c,p⟩,l⟩ :=
    ((ForestGateHistory.often s ns').and_eventually (eventually_ge_atTop N)).exists
  apply (hz n l).2.2
  refine ⟨y,T,c,?_⟩
  intro j a
  obtain ⟨b,e,ox⟩ := p j a
  obtain ⟨o,dual⟩ := mem_inter.mp (mem_sdiff.mp ox).1
  obtain ⟨m,d⟩ := mem_sdiff.mp o
  have g : InBlock j n := ⟨b,e⟩
  have pool := ForestGateKept.sub D j m
  refine ⟨g,pool,fun z => d (mem_union_left _ z),dual,(mem_sdiff.mp ox).2,fun i z q =>
    ⟨?_,ForestDualGate.avoid o ⟨l,g⟩ q⟩⟩
  have t : ∃ k, A j k := ⟨n,l,g⟩
  obtain ⟨lo,k,hi,_⟩ := scale (h n l).2 g
  have conv := (mem_filter.mp (edgeSub _ _ m)).2.2.1
  have norm : normal n z := by
    have no := ForestGateKept.avoid m (lo.trans k.le) hi q
    unfold D at no
    rw [dif_pos t,ForestGateUniversal.unique t.choose_spec.2 g,if_pos rfl] at no
    exact fun u => no (mem_filter.mpr ⟨mem_range.mpr (q.2.1.trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))),u⟩)
  have large := (h n l).2
  obtain ⟨i',v,r,w,_⟩ := ForestGatePaths.single (show 20≤n by omega) b e pool
  have ip : 0 < i := (ForestGatePaths.time r q) ▸ w
  have readyZ : ready n z := ⟨norm,highSide q ip,by rw [← q.1];exact (WordCover.reach _ _).mp conv⟩
  obtain ⟨i0,b0⟩ := land (n:=n) conv
  have x := ForestGateKept.avoid m lo (k.le.trans hi) b0
  unfold D at x
  rw [dif_pos t,ForestGateUniversal.unique t.choose_spec.2 g,if_neg k.ne,if_pos rfl] at x
  have eq := carry (by omega : 20≤n) q readyZ (Nat.zero_le _)
  change dest n (y%2^(j+1))=dest n z at eq
  rw [eq] at x
  exact ⟨readyZ,x⟩


#print axioms forced
end StripTriWide

namespace StripTriMatrix
open StripTriWide ForestDualGate IslandPortGateDest IslandPortGateNormal
open StripGatePixel ForestGateFamily ForestGateUniversal ForestDualRight
open GateTest FloorVisits CrossScale Clock24 Filter Finset Classical
open GuardDualTable GuardDualSync ForestDualTriple
noncomputable section
variable {n : ℕ}
variable (reject : ℕ → Finset ℕ)
def Clean (D : Data n) := ∀ j, X D j∉StripTriClean.banned reject (D.h j)
def Row (n : ℕ) (T E V : Finset ℕ) :=
  ∃ D : Data n, Ok D ∧ Clean reject D ∧ ∀ j, D.z j∈T ∧ first D j∈E ∧ D.v j∈V
theorem chooseOne (a : 2^128≤n) {Z F W : Finset ℕ} (p : Free reject n Z (F ∪ block n W)) :
    ∃ T E V : Finset ℕ, T.card=n+1 ∧ E.card=n+1 ∧ V.card≤n+1 ∧
      Disjoint (T.image (dest n)) Z ∧ Disjoint E F ∧ Disjoint V W ∧ Row reject n T E V := by
  have a0 : 20≤n := by omega
  obtain ⟨y,J,c,f⟩ := p
  obtain ⟨I,u,l⟩ := le_card_iff_exists_subset_card.mp (show n+1≤J.card from c)
  have g (j) (v : j∈I) := f j (u v)
  have r (j) (v : j∈I) := ForestGatePaths.single a0 (g j v).1.1 (g j v).1.2 (g j v).2.1
  choose! m z h using r
  have w (j) (v : j∈I) := (g j v).2.2.2.2.2 (m j) (z j) (h j v).1
  have e (j) (v : j∈I) (k) (t : k∈I) (o : k<j) :=
    ForestGatePaths.apart a0 (g k t).1.1 (g j v).1.2 o (g j v).2.1 (g k t).2.1 (h j v).1 (h k t).1
  have ne (j) (v : j∈I) (k) (t : k∈I) (o : k<j) : z j≠z k := by
    rw [← (h j v).1.1,← (h k t).1.1]
    exact e j v k t o _ (Nat.le_add_right ..) _ (Nat.le_add_right ..)
  have ik : Set.InjOn z (I:Set ℕ) := by
    intro j v k t q
    rcases lt_trichotomy j k with b|b|b
    · exact (ne k t j v b q.symm).elim
    · exact b
    exact (ne j v k t b q).elim
  let R := ForestDualPacking.tags n y m z
  have diff (j) (v : j∈I) (k) (t : k∈I) (o : k<j) : R j≠R k := by
    intro q
    have b : prefixAt y j%2^(k+1) = prefixAt y k :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k+1≤j+1))
    have t1 := params a (g j v).1
    apply StripGateRepeat.distinct (y:=prefixAt y j) (p:=R j) o
      (Finset.mem_sdiff.mp (g j v).2.1).1 (by rw [b];exact (Finset.mem_sdiff.mp (g k t).2.1).1)
      (g j v).2.2.1 t1.1 (params a (g k t).1).1 ((show j/40≤j/20 by omega).trans (IslandPortGateLists.scale a (g j v).1).1)
    · exact ⟨z j,m j,(h j v).1,mem_singleton_self _⟩
    rw [b,q]
    exact ⟨z k,m k,(h k t).1,mem_singleton_self _⟩
  have ir : Set.InjOn R (I:Set ℕ) := by
    intro j v k t q
    rcases lt_trichotomy j k with b|b|b
    · exact (diff k t j v b q.symm).elim
    · exact b
    exact (diff j v k t b q).elim

  have other (j) (v : j∈I) : ∃ b t, Landing (2^height n) (prefixAt y j+1) b t ∧ t≤6*j ∧
      ¬Converges b ∧ Converges (z j) ∧ linked n (R j) b := by
    have H := (g j v).2.2.2.1
    obtain ⟨r,d⟩ := ForestDualLock.right a (g j v).1 H (h j v).1
    have S := d
    obtain ⟨_,t,_,b,_,q,_,s,_,e,_⟩ := d
    have conv := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp H).1)).2.2.1
    refine ⟨b,t,q,s,e,?_,j,_,r,(g j v).1,H,S,t,q,s,e⟩
    rw [← (h j v).1.1]
    exact (WordCover.reach _ _).mp conv
  choose! b t B using other
  let P := I.orderEmbOfFin l
  let D : Data n := ⟨y,P,m ∘ P,t ∘ P,z ∘ P,b ∘ P⟩
  have L (j) : P j∈I := I.orderEmbOfFin_mem l j
  refine ⟨I.image z,I.image R,I.image b,(card_image_of_injOn ik).trans l,
    (card_image_of_injOn ir).trans l,card_image_le.trans l.le,?_,?_,?_,
    D,⟨P.injective,?_⟩,fun j => (g _ (L j)).2.2.2.2.1,
    fun j => ⟨mem_image_of_mem z (L j),mem_image_of_mem R (L j),mem_image_of_mem b (L j)⟩⟩
  · apply disjoint_left.mpr
    intro x s
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    obtain ⟨j,mj,rfl⟩ := mem_image.mp v
    exact (w j mj).1.2
  · apply disjoint_left.mpr
    intro x s u
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    exact (w j v).2 (mem_union_left _ u)
  · apply disjoint_left.mpr
    intro x s u
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    exact (w j v).2 (mem_union_right _ (ForestDualRight.locate a (B j v).2.2.2.2 u))
  intro j
  have v := L j
  obtain ⟨i,r,e,c,_⟩ := B _ v
  exact ⟨(g _ v).1,(g _ v).2.2.2.1,(h _ v).1,i,(h _ v).2.2,r,c,e⟩

theorem table (a : 2^128≤n)
    (p : ∀ Z F : Finset ℕ, Z.card≤cap n → F.card≤cap n → Free reject n Z F) :
    ∃ D : ℕ → Data n, (∀ i<groups n, Ok (D i) ∧ Clean reject (D i)) ∧
      ∀ i<groups n,∀ j<groups n,i≠j → apart (D i) (D j) := by
  have one (Z F W : Finset ℕ) (d : Z.card≤groups n*(n+1)) (f : F.card≤groups n*(n+1))
      (w : W.card≤groups n*(n+1)) :=
    chooseOne reject (W:=W) (F:=F) a (p Z (F ∪ block n W)
      (d.trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))) (ForestDualTriple.budget f w))
  obtain ⟨f,g,k,h,b⟩ := ForestDualSelect3.select n _ (dest n) (Row reject n) one
  letI : Nonempty (Data n) := ⟨⟨0,0,0,0,0,0⟩⟩
  choose! D R using fun i v => (h i v).2.2.2
  refine ⟨D,fun i v => ⟨(R i v).1,(R i v).2.1⟩,?_⟩
  intro i u j v r l m
  obtain ⟨A,B,C⟩ := b i u j v r
  obtain ⟨x,y,z⟩ := (R i u).2.2 l
  obtain ⟨X,Y,Z⟩ := (R j v).2.2 m
  exact ⟨fun e => disjoint_left.mp A (mem_image_of_mem _ x) (e.symm ▸ mem_image_of_mem _ X),
    fun e => disjoint_left.mp B y (e.symm ▸ Y),fun e => disjoint_left.mp C z (e.symm ▸ Z)⟩

theorem forced (paid : Summable (StripGateClock.scaled reject)) (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Matrix S D ∧
      (∀ i∈S, Clean reject (D i)) ∧ 2^bits n < (S.card+1)*2^fee n := by
  apply ((StripTriWide.forced reject paid bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨g,a⟩
  obtain ⟨D,h,q⟩ := table reject a g
  obtain ⟨S,u,m,l⟩ := ForestCoreSync.extract D (fun i v => (h i v).1) q
  exact ⟨S,D,m,fun i v => (h i (mem_range.mp (u v))).2,GuardDualSync.budget a l⟩
#print axioms chooseOne
#print axioms table
#print axioms forced
end
end StripTriMatrix

