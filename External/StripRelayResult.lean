-- Lean 4.30.0-rc2. Same arrays and same first-landing partners across all coordinates.
-- Selection uses IslandPortRatioRelayUnified (session 2) and GuardLinkSharpSelect (session 3).
import StripRelayStack
namespace StripRelayResult
open ForestGateFamily GuardDualTable GuardLinkFlowReal Finset Classical
open IslandPortRatioDirectPack IslandPortRatioRelayAvoid IslandPortRatioRelayDrop
open IslandPortRatioGroupTrim IslandPortRatioGroupJoint IslandPortRatioGroupLayer
open IslandPortRatioFutureCode IslandPortRatioRelayMatch IslandPortRatioRelayRead
open GateTest Clock24 CrossScale FloorVisits StripRelayGrid StripNearTest
noncomputable section
variable {n c b t z : ℕ} {D : ℕ → Data n} {S V : Finset ℕ} {f : ℕ → ℕ} {F : ℕ → Key n}

open GuardLinkSharpSelect ForestSharpDelay Filter StripRelayStack
open StripRelayGate (Family middle pivot)
def Narrow (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) (f : ℕ → ℕ) (S : Finset ℕ) :=
  ∀ i∈S,∃ A⊆S,i∈A ∧ 2^(height n/20000)<A.card ∧ ∀ l d,
    ∃ t,2001*height n<1000*t ∧ 1000*t<2002*height n ∧
    ∃ z q,∀ j∈A,∀ x∈cell V F (F (f j)),
      Landing (2^pivot n) (out (D x) l d) z t ∧ odds (out (D x) l d) t=q

theorem narrow (a : 2^128≤n) (h : Stack n D V F f S) : Narrow D V F f S := by
  obtain ⟨_,_,_,_,_,_,l,r⟩ := StripRelayGate.room a
  intro i I
  obtain ⟨A,u,J,q,g⟩ := h.2 (pivot n) l (by omega) i I
  refine ⟨A,u,J,lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) q,?_⟩
  intro j k
  obtain ⟨t,T,_,_,w⟩ := g j k
  have e := StripRelayStack.narrow a t T
  exact ⟨t,e.1,e.2,w⟩

def Result (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) :=
  ∃ S : Finset ℕ,2^(middle n-1)<S.card ∧ ∃ f : ℕ → ℕ,
    (∀ i∈S,f i∈V ∧ ∃ U⊆cell V F (F (f i)),2^(8*height n/1000000)<U.card ∧ Apart D U ∧ Diverse D U) ∧
    (∀ i∈S,∀ j∈S,i≠j → F (f i)≠F (f j) ∧
      ∀ x∈cell V F (F (f i)),∀ y∈cell V F (F (f j)),∀ l b k c,
      ∀ t≤2*height n,∀ u≤2*height n,
        run (out (D x) l b) t≠run (out (D y) k c) u) ∧
    Stack n D V F f S ∧ Narrow D V F f S

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      (∀ i<sizeN n,Stable (D i)) ∧ ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧ Result D V F := by
  apply (IslandPortRatioRelayUnified.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_,V,F,G,s,_,g,_,_,W,w,_,_,f,h⟩
  obtain ⟨lo,up,sz,_⟩ := StripRelayGate.room a.1
  obtain ⟨m,e⟩ := h _ lo up
  let A := range (IslandPortRatioRelayUnified.quota n (StripRelayGate.cut n))
  have big : 2^StripRelayGate.high n<A.card := by unfold A;rw [card_range];exact sz
  have M i (I : i∈A) := w (m i (mem_range.mp I))
  obtain ⟨S,u,d,y⟩ := stack a.1 p r s.1 g M big
  refine ⟨a.1,D,p,r,V,F,G,s,g,S,d,f,?_,?_,y,narrow a.1 y⟩
  · intro i I
    have X := M i (u I)
    refine ⟨X,GuardLinkSharpSelect.extract a.1 p (fun i I j c => (r i I j c).1)
      (fun _ h => s.1 (IslandPortRatioGroupTrim.mem.mp h).1) (s.2.2.2.1 _ X).1 ?_⟩
    intro x X y Y l b
    exact g x (IslandPortRatioGroupTrim.mem.mp X).1 y (IslandPortRatioGroupTrim.mem.mp Y).1
      ((IslandPortRatioGroupTrim.mem.mp X).2.trans (IslandPortRatioGroupTrim.mem.mp Y).2.symm) l b _ le_rfl
  intro i I j J ne
  have E := e i (mem_range.mp (u I)) j (mem_range.mp (u J)) ne
  refine ⟨E.1,?_⟩
  intro x X y Y l b k c t T v R eq
  obtain ⟨x1,x2⟩ := IslandPortRatioGroupTrim.mem.mp X
  obtain ⟨y1,y2⟩ := IslandPortRatioGroupTrim.mem.mp Y
  have track i (I : i∈V) l b t (T : t≤2*height n) :=
    (StripRelayGate.follow a.1 (StripPoolFour.inside a.1 (p.1 i (mem_range.mp (s.1 I))).1 l b)
      (r i (mem_range.mp (s.1 I)) l b).2 (b:=StripRelayGate.cut n) (by omega) le_rfl T).1
  apply (E.2 x x1 x2 y y1 y2 l b k c).1
  unfold mark
  exact (track x x1 l b t T).symm.trans
    ((congrArg (IslandPortRatioRelayRead.read (StripRelayGate.cut n)) eq).trans (track y y1 k c v R))
#print axioms narrow
#print axioms forced
end
end StripRelayResult
