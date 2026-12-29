-- Lean 4.30.0-rc2. Pack rectangles by an actual quiet endpoint, not just a shared word.
import StripPoolPeel
namespace StripPoolPin
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
open ForestHiddenPrefix ForestJointSafe GuardLinkJumpExtreme GuardDualSlope StripPoolAfter
open StripPoolPast StripPoolQuiet StripPoolPeel
noncomputable section
variable {n a i j y : ℕ} {f : ℕ → Sample n} {U V W E : Finset ℕ} {r : ℕ → MapRow}
def Pinned (f : ℕ → Sample n) (i j : ℕ) (t : Tile) :=
  Disjoint t.1 t.2 ∧ t.1.card=side n ∧ t.2.card=side n ∧
  ∃ a E, Before f a i E ∧ j∈E ∧ ∃ (r : ℕ → MapRow) (h : ℕ → ℕ → ℕ) (C : Finset (Col n)),
    (∀ y∈span t,Ticket f a i r E h y) ∧ n/2^100<C.card ∧
    ∃ k∈E,j≠k ∧ ∀ x∈t.1,∀ y∈t.2,∀ l∈C,∀ b,
      ¬jumps f h x y j k l b ∧ ¬jumps f h y x j k l b

theorem turn {h : ℕ → ℕ → ℕ} {x k : ℕ} {l : Col n} {b : Bool}
    (v : ¬jumps f h x y j k l b) : ¬jumps f h x y k j l b :=
  fun z => v (Ne.symm z)

theorem pin (q : i<count n) {L : ℕ → Finset ℕ} {A B : Finset ℕ} (p : RectWith L f a i r A B) :
    ∃ j∈range (count n), Pinned f i j (A,B) ∧ (∀ y∈A∪B,j∉L y) := by
    obtain ⟨m,l,u,E,e,h,C,b,v,w,s,S,t,T,ne,Z⟩ := p
    by_cases t0 : s=a
    · refine ⟨t,mem_range.mpr ((e.2.2 t T).1.trans q),
        ⟨m,l,u,a,E,e,T,r,h,C,v,w,s,S,ne.symm,?_⟩,fun y Y => b y Y t T (by omega)⟩
      intro x X y Y j J d
      have V := Z x X y Y j J d
      exact ⟨turn V.1,turn V.2.1⟩
    refine ⟨s,mem_range.mpr ((e.2.2 s S).1.trans q),
      ⟨m,l,u,a,E,e,S,r,h,C,v,w,t,T,ne,?_⟩,fun y Y => b y Y s S t0⟩
    intro x X y Y j J d
    have V := Z x X y Y j J d
    exact ⟨V.1,V.2.1⟩


theorem saturate (P : Tile → Prop) (V : Finset ℕ) :
    ∃ S, Fits P V S ∧ ∀ t, P t → (span t).Nonempty → ¬span t⊆V \ cover S := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases b : ∃ t, P t ∧ span t⊆V ∧ (span t).Nonempty
    swap
    · refine ⟨∅,by simp [Fits],?_⟩
      intro t p m s
      exact b ⟨t,p,s.trans sdiff_subset,m⟩
    obtain ⟨t,p,s,m⟩ := b
    have sub : V \ span t ⊂ V := by
      obtain ⟨z,z0⟩ := m
      exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (s z0))).2 z0⟩
    obtain ⟨S,⟨u,l⟩,q⟩ := ih _ sub
    have d (r) (g : r∈S) : Disjoint (span r) (span t) :=
      disjoint_left.mpr (fun _ a => (mem_sdiff.mp ((u r g).2 a)).2)
    refine ⟨insert t S,⟨?_,?_⟩,?_⟩
    · intro r g
      rcases mem_insert.mp g with rfl|f
      · exact ⟨p,s⟩
      exact ⟨(u r f).1,(u r f).2.trans sdiff_subset⟩
    · intro r g j e ne
      rcases mem_insert.mp g with rfl|w <;> rcases mem_insert.mp e with eq|w1
      · exact (ne eq.symm).elim
      · exact (d _ w1).symm
      · subst j;exact d _ w
      exact l _ w _ w1 ne
    intro r g nr l0
    refine q r g nr ?_
    intro z Z
    have R := l0 Z
    rw [StripPoolPeel.cover,biUnion_insert] at R
    obtain ⟨g,e⟩ := mem_sdiff.mp R
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨g,fun a => e (mem_union_left _ a)⟩,
      fun a => e (mem_union_right _ a)⟩
#print axioms pin
#print axioms saturate
end
end StripPoolPin
