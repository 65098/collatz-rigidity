-- Lean 4.30.0-rc2. Disjoint coverage under word-dependent restrictions.
import StripPoolQuiet
namespace StripPoolPeel
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
open ForestHiddenPrefix ForestJointSafe GuardLinkJumpExtreme GuardDualSlope StripPoolAfter
noncomputable section
variable {n a i y : ℕ} {f : ℕ → Sample n} {U V W E : Finset ℕ} {r : ℕ → MapRow}
open StripPoolPast StripPoolQuiet
abbrev Tile := Finset ℕ × Finset ℕ
def span (t : Tile) := t.1 ∪ t.2
def cover (S : Finset Tile) := S.biUnion span
def Fits (P : Tile → Prop) (V : Finset ℕ) (S : Finset Tile) :=
  (∀ t∈S,P t ∧ span t⊆V) ∧
  (∀ t∈S,∀ u∈S,t≠u → Disjoint (span t) (span u))

theorem peel (P : Tile → Prop) (k : ℕ) (V : Finset ℕ)
    (h : ∀ W⊆V,k<W.card → ∃ t, P t ∧ span t⊆W ∧ (span t).Nonempty) :
    ∃ S, Fits P V S ∧ (V \ cover S).card≤k := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases b : V.card≤k
    · exact ⟨∅,by simp [Fits],by simpa [cover] using b⟩
    obtain ⟨t,p,s,m⟩ := h V (Subset.refl _) (by omega)
    have sub : V \ span t ⊂ V := by
      obtain ⟨z,z0⟩ := m
      exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (s z0))).2 z0⟩
    obtain ⟨S,⟨u,l⟩,q⟩ := ih _ sub (fun W w => h W (w.trans sdiff_subset))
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
    apply le_trans _ q
    apply card_le_card
    intro z Z
    rw [cover,biUnion_insert] at Z
    obtain ⟨g,e⟩ := mem_sdiff.mp Z
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨g,fun a => e (mem_union_left _ a)⟩,
      fun a => e (mem_union_right _ a)⟩

def Available (f : ℕ → Sample n) (a i : ℕ) (r : ℕ → MapRow) (V : Finset ℕ) :=
  ∀ W⊆V, leftOver n<W.card → ∀ L : ℕ → Finset ℕ, (∀ y∈W,(L y).card<demand n/2) →
    ∃ t : Tile, RectWith L f a i r t.1 t.2 ∧ span t⊆W ∧ (span t).Nonempty
theorem available (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (q : i<count n) (g : good f i) (d : ∀ y∈W,DataAt f a U y (r y)) :
    Available f a i r (part r W i) := by
  intro V u h L c
  obtain ⟨A,w,B,v,t⟩ := rectAvoid a0 o q g (fun x X => d x (mem_filter.mp (u X)).1)
    (fun _ X => (mem_filter.mp (u X)).2) h L c
  refine ⟨(A,B),t,union_subset w v,?_⟩
  have p : A.Nonempty := card_pos.mp (by rw [t.2.1];exact Nat.two_pow_pos _)
  exact p.mono subset_union_left
theorem partition (p : Available f a i r V) (L : ℕ → Finset ℕ)
    (h : ∀ y∈V,(L y).card<demand n/2) :
    ∃ S, Fits (fun t => RectWith L f a i r t.1 t.2) V S ∧ (V \ cover S).card≤leftOver n :=
  peel _ _ V (fun W w m => p W w m L (fun y u => h y (w u)))

def Flexible (f : ℕ → Sample n) (a i : ℕ) (r : ℕ → MapRow) (V : Finset ℕ) (y : ℕ) :=
  ∀ L : Finset ℕ,L.card<demand n/2 → ∃ (K : ℕ → Finset ℕ) (t : Tile), K y=L ∧
    RectWith K f a i r t.1 t.2 ∧ span t⊆V ∧ y∈span t

theorem few (p : Available f a i r V) :
    (V.filter fun y => ¬Flexible f a i r V y).card≤leftOver n := by
  let X := V.filter fun y => ¬Flexible f a i r V y
  have h (y) (u : y∈X) : ∃ L : Finset ℕ,L.card<demand n/2 ∧
      ∀ (K : ℕ → Finset ℕ) (t : Tile), K y=L → RectWith K f a i r t.1 t.2 →
        span t⊆V → y∉span t := by
    have z := (mem_filter.mp u).2
    unfold Flexible at z
    push Not at z
    exact z
  choose! L c e using h
  by_contra! q
  have sub : X⊆V := filter_subset ..
  obtain ⟨t,m,s,x,u⟩ := p X sub q L c
  exact e x (s u) L t rfl m (s.trans sub) u
#print axioms peel
#print axioms available
#print axioms partition
#print axioms few
end
end StripPoolPeel
