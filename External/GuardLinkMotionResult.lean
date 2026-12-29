-- Lean 4.30.0-rc2. Jointly synchronized, with displacement changing across every two columns.
import GuardLinkMotionMany
namespace GuardLinkMotionResult
open ForestGateFamily IslandPortRatioLotDual StripPoolSample GuardDualTable GuardPackShape
open Clock24 CrossScale Finset Classical ForestLotShare StripPoolPolicy
open StripPoolShieldHistory StripPoolOnline IslandPortRatioLotShield Filter GateTest
open GuardLinkMergeMotion GuardLinkMergeCode GuardLinkMotionMany ForestSyncResult
noncomputable section
variable {n : ℕ} {D : ℕ → Data n} {S W : Finset ℕ} {f : ℕ → Sample n} {t : Times n}

def Changes (D E : Data n) (b : Bool) :=
  ∃ L⊆range (base n),height n/200<L.card ∧ ∀ r∈L,
    (∀ j k,E.h j<E.h k →
      node E k b (r+1)+node D j b (r+1)≠node D k b (r+1)+node E j b (r+1)) ∧
    ((∀ j,5*node D j b (r+1)<4*node E j b (r+1)) ∨
      (∀ j,5*node E j b (r+1)<4*node D j b (r+1)))

theorem change (a : 2^128≤n) (h : Bundle f S D) {i j : ℕ} (I : i∈S) (J : j∈S)
    (v : Together (D i) (D j) t) (w : Together (D j) (D i) t) (b : Bool)
    (e : ¬GuardLinkMotionMany.Near (D i) (D j) b) : Changes (D i) (D j) b := by
  have p := (h.2.1 i I).2.1
  have q := (h.2.1 j J).2.1
  have ne : i≠j := by
    rintro rfl
    apply e
    simp [GuardLinkMotionMany.Near,GuardLinkMotionBall.agree,tally]
  let A := (range (base n)).filter fun r => tally (D j) b (r+1)=tally (D i) b (r+1)
  have small : A.card+height n/200<base n := lt_of_not_ge e
  refine ⟨range (base n) \ A,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset (show A⊆range (base n) from filter_subset ..),card_range];omega
  intro r R
  obtain ⟨l,x⟩ := mem_sdiff.mp R
  have u : r+1≤base n := mem_range.mp l
  have d : tally (D i) b (r+1)≠tally (D j) b (r+1) := fun y => x (mem_filter.mpr ⟨l,y.symm⟩)
  refine ⟨fun l k g eq => d ((GuardLinkMergeContrast.locked a p q v u g b).mp eq),?_⟩
  rcases d.lt_or_gt with z|z
  · exact .inl fun l => (order a p q v u l b (h.2.2 i I j J ne l b l b).1).1 z
  exact .inr fun l => (order a q p w u l b (h.2.2 j J i I ne.symm l b l b).1).1 z

def Moving (S : Finset ℕ) (D : ℕ → Data n) :=
  ∃ U⊆S,2^(988*height n/1000)<U.card ∧ Aligned U D ∧
    ∀ v∈U,∃ W⊆U,v∈W ∧ 2^(78*height n/1000)<W.card ∧ ∃ t : Times n,
      (∀ i∈W,∀ j∈W,Together (D i) (D j) t) ∧
      ∃ F : ℕ → ℕ,(∀ i<amount n,F i∈W) ∧
        ∀ i<amount n,∀ j<amount n,i≠j → F i≠F j ∧ ∀ b,Changes (D (F i)) (D (F j)) b

theorem moving (a : 2^128≤n) (h : Bundle f S D) : Moving S D := by
  obtain ⟨U,s,c,e,_⟩ := aligned a h
  refine ⟨U,s,c,e,?_⟩
  intro v V
  obtain ⟨W,w,l,g,t,d,_⟩ := e v V
  obtain ⟨F,p,q⟩ := many a h (w.trans s) d g
  refine ⟨W,w,l,g,t,d,F,p,?_⟩
  intro i I j J r
  have f := q i I j J r
  constructor
  · intro y
    apply f false
    rw [y]
    simp [GuardLinkMotionMany.Near,GuardLinkMotionBall.agree,tally]
  intro b
  exact change a h (s (w (p i I))) (s (w (p j J))) (d _ (p i I) _ (p j J))
    (d _ (p j J) _ (p i I)) b (f b)
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D ∧ Diffuse S D ∧ Moving S D := by
  apply (ForestLotShare.forced bad).mono
  rintro n ⟨a,f,o,h,S,D,t,_,w⟩
  exact ⟨a,f,o,h,S,D,t,w,moving a t⟩
#print axioms forced
end
end GuardLinkMotionResult
