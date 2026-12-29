import ForestTernaryStep
import ForestTernarySlice
import ForestTernaryUnit
namespace ForestTernarySync
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack ForestTreeCells IslandPortRatioRelayMatch ForestSharpEdge
variable {n b c i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

def exponent (n b c : ℕ) := 53*(c-b+height n/1000000)/84+53

def Layer (D : ℕ → Data n) (A : Finset ℕ) (i b c : ℕ) :=
  ∀ j d,∃ t≤5*height n,∃ q,
    (∀ x∈A,Landing (2^b) (mark c (D x) j d) (mark b (D i) j d) t ∧
      odds (mark c (D x) j d) t=q) ∧
    Set.InjOn (fun x => mark c (D x) j d%3^exponent n b c) A

theorem sync (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (h : Branches D U)
    (l : stop n≤b) (gap : b+35*height n/1000000≤c)
    (u : c≤IslandPortRatioRelayTop.top n) (I : i∈U) :
    ∃ A⊆cell D U b i,2^(c-(b+35*height n/1000000))<A.card ∧ Layer D A i b c := by
  have le : b≤c := by omega
  obtain ⟨S,v,g,_,d⟩ := ForestTreeLevels.lower a p r s h l (by omega) u I
  have sub (x) (X : x∈S) := mem_range.mp (s (mem_filter.mp (v X)).1)
  have ex (x) (X : x∈S) (j : Coord n) :
      ∃ t≤5*height n,Landing (2^c) (out (D x) j.1 j.2) (mark c (D x) j.1 j.2) t := by
    obtain ⟨t,_,w,k,_⟩ := IslandPortRatioRelayRead.follow a (r x (sub x X) j.1 j.2).1
      (StripPoolFour.inside a (p.1 x (sub x X)).1 j.1 j.2) (r x (sub x X) j.1 j.2).2 u (l.trans le)
    exact ⟨t,w,k⟩
  choose! T H using ex
  let Q := fun x (j : Coord n) => odds (out (D x) j.1 j.2) (T x j)
  obtain ⟨A,w,big,e⟩ := ForestTernarySlice.slice a gap g T Q
    (fun x X j => ⟨(H x X j).1,(ForestGateFiber.oddCount ..).trans (H x X j).1⟩)
  obtain ⟨k,K⟩ := card_pos.mp ((Nat.two_pow_pos _).trans big)
  refine ⟨A,w.trans v,big,?_⟩
  intro j f
  have J := mem_range.mp (s I)
  have sh := StripPoolFour.inside a (p.1 i J).1 j f
  obtain ⟨t,_,B,L,_⟩ := IslandPortRatioRelayRead.follow a (r i J j f).1 sh (r i J j f).2 (le.trans u) l
  let m := t-T k (j,f)
  let q := odds (out (D i) j f) t-Q k (j,f)
  have hit (x) (X : x∈A) :
      Landing (2^b) (mark c (D x) j f) (mark b (D i) j f) m ∧ odds (mark c (D x) j f) m=q := by
    obtain ⟨z,y,P,R,E⟩ := (mem_filter.mp (v (w X))).2 j f
    obtain ⟨rfl,rfl⟩ := ForestTreeKey.unique P L
    obtain ⟨_,a1,a2⟩ := ForestTernaryStep.segment le R (H x (w X) (j,f)).2
    obtain ⟨t1,q1⟩ := e k K x X (j,f)
    unfold m q
    rw [t1,q1,E]
    exact ⟨a1,a2⟩
  have lo : 2^(b-1)≤mark b (D i) j f := by
    have v0 := IslandPortRatioRelayChain.entry sh (by unfold IslandPortRatioRelayTop.top at u;omega : b≤height n)
      (by unfold stop at l;omega) (t:=t) (by rw [L.1];exact L)
    rw [L.1] at v0
    exact (mem_Icc.mp v0).1
  have mb : m≤5*height n := (Nat.sub_le ..).trans B
  refine ⟨m,mb,q,hit,?_⟩
  have near (x) (X : x∈A) (y) (Y : y∈A) :=
    ForestTernaryStep.close le lo (hit x X).1 (hit y Y).1
      ((hit x X).2.trans (hit y Y).2.symm) mb (H y (w Y) (j,f)).2.2.1
  intro x X y Y eq
  by_contra ne
  exact ForestTernaryMod.separate ((d x (w X) y (w Y) ne).2 j f j f)
    (near y Y x X) (near x X y Y) (ForestTernaryMod.width a le) eq

open Lean in
run_cmd do
  let n := `ForestTernarySync.sync
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestTreeLevels.lower,`IslandPortRatioRelayRead.follow,`StripPoolFour.inside,
      `ForestTernarySlice.slice,`ForestGateFiber.oddCount,`ForestTreeKey.unique,
      `ForestTernaryStep.segment,`IslandPortRatioRelayChain.entry,`ForestTernaryStep.close,
      `ForestTernaryMod.separate,`ForestTernaryMod.width] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestTernarySync
