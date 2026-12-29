import ForestGateBase
import ForestGateAvoidPrice
namespace ForestGateResult
open ForestGateFamily GuardDualTable Filter GateTest IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupJoint ForestGateAvoidPrice
open CrossScale Clock24 Finset Classical GuardLinkFlowReal IslandPortRatioRelayDrop
open ForestSharpEdge IslandPortRatioRelayResult IslandPortRatioFutureCode

def Screen {n : ℕ} (D : ℕ → Data n) (W : Finset ℕ) (F : ℕ → Key n) :=
  ∃ f : ℕ → ℕ, (∀ c : Coord n,∃ t≤5*height n,∃ z≤2^stop n,∃ q,
    ∀ x∈W,run (out (D x) c.1 c.2) t=z ∧ odds (out (D x) c.1 c.2) t=q) ∧
  ∀ b,height n/1000≤b → b≤IslandPortRatioRelayTop.top n →
    let S := range (2^(b-height n/100000))
    (∀ i∈S,f i∈W) ∧
    (∀ i∈S,∀ j∈S,i≠j → F (f i)≠F (f j) ∧
      ∀ x∈W,F x=F (f i) → ∀ y∈W,F y=F (f j) → ∀ l c k d,
        ∀ t≤deadline n b,∀ v≤deadline n b,run (out (D x) l c) t≠run (out (D y) k d) v) ∧
    ∃ A⊆S,2^expn n b<A.card ∧
      ∀ i∈A,∀ x∈W,F x=F (f i) → ∀ l c,∀ u≤deadline n b,∀ z≤2^expn n b,∀ t,
        run z t≠run (out (D x) l c) u

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧ ∃ V F G,Structure D V F G ∧
      TogetherAt D V F ∧ ∃ W⊆V,Screen D W F := by
  apply (ForestGateBase.forced bad).mono
  rintro n ⟨a,D,p,V,F,G,h,g,W,w,m,f,r⟩
  refine ⟨a,D,p,V,F,G,h,g,W,w,f,m,?_⟩
  choose t T z Z q Q using m
  intro b l u S
  obtain ⟨v,e⟩ := r b (ForestGateTimes.allowed a l) u
  have idx i (I : i∈S) := (mem_range.mp I).trans_le (ForestGateOrder.lower a l)
  refine ⟨fun i I => v i (idx i I),?_,?_⟩
  · intro i I j J ne
    have d := e i (idx i I) j (idx j J) ne
    exact ⟨d.1,fun x X H y Y K k c y' d' => (d.2 x X H y Y K k c y' d').2⟩
  let M := fun i => W.filter fun x => F x=F (f i)
  let Y := fun (_ : ℕ) x (c : Coord n) => out (D x) c.1 c.2
  let P := fun c => run (z c) (5*height n-t c)
  have endAt (i) (_ : i∈S) (x) (X : x∈M i) (c : Coord n) : run (Y i x c) (5*height n)=P c := by
    have L : run (Y i x c) (t c)=z c := (Q c x (mem_filter.mp X).1).1
    unfold P
    rw [←L,←shifted,Nat.add_sub_of_le (T c)]
  obtain ⟨A,U,R,H⟩ := GuardLinkTailClean.clean (S:=S) Y M (2^expn n b+1) Fin.val P
    (deadline n b) (5*height n) (by unfold deadline;omega)
    (fun i I j J ne x X y Y' c =>
      ((e i (idx i I) j (idx j J) ne).2 x (mem_filter.mp X).1 (mem_filter.mp X).2
        y (mem_filter.mp Y').1 (mem_filter.mp Y').2 c.1 c.2 c.1 c.2).2 _ le_rfl _ le_rfl) endAt
  have B := (price a l).2
  rw [show S.card=2^(b-height n/100000) from card_range _] at R
  refine ⟨A,U,by omega,?_⟩
  intro i I x X E j c k K y D' t'
  exact H i I x (mem_filter.mpr ⟨X,E⟩) ⟨y,Nat.lt_succ_of_le D'⟩ (j,c) t' k K

open Lean in
run_cmd do
  let n := `ForestGateResult.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestGateBase.forced,`ForestGateTimes.allowed,`ForestGateOrder.lower,
      `GuardLinkTailClean.clean,`ForestGateAvoidPrice.price,``shifted] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestGateResult
