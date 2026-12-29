import StripFuzzyExtra
import StripLooseProduct

namespace ForestFuzzyMix
open GuardDualTable ForestLateTable StripTriGraph StripTriNetwork ForestTriUnique Finset GuardLinkRect

theorem mix {n : ℕ} {F G : Data n} {j r k : Fin (n+1)} {z v : ℕ}
    (a : 2^128≤n) (d : Ok F) (e : Ok G) (w : StripFuzzyBand.Clear F)
    (p : F.h r=G.h r) (h : G.h k+14≤F.h j)
    (m : StripFuzzySpan.Around (F.z r) (G.z r) (StripFuzzyExtra.reach n))
    (u : z∈StripLooseProduct.left F j r k) (s : v∈StripLooseProduct.right G j r k) :
    GuardLinkRect.Protected n z v := by
  have ge : 5000≤n := by omega
  obtain ⟨⟨x,y⟩,q,rfl⟩ := mem_image.mp u
  obtain ⟨⟨X,Y⟩,q0,rfl⟩ := mem_image.mp s
  obtain ⟨W,E,g,i,t,b,c,l,h1,h2,_,eq,f⟩ := again q
  obtain ⟨U,D,g0,i0,t0,B,C,L,_,H2,H3,e0,f0⟩ := again q0
  have dx := ok (source g.1.1 t)
  have dy := ok (source g0.1.1 t0)
  have m1 := (middle ge dx d h2 eq).1
  have m0 := (middle ge dy e H2 e0).1
  change Protected n x Y
  rw [← (Prod.mk.inj f).1,← (Prod.mk.inj f0).2]
  refine StripFuzzyExtra.protect (A:=⟨c,C,false⟩) (i:=r) (j:=b) (k:=L) a w dx dy ?_ ?_ ?_
  · change StripFuzzySpan.Around (F.z r) ((E i).z c) (StripFuzzyExtra.reach n)
    rw [m1]
    exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  · change StripFuzzySpan.Around (F.z r) ((D i0).z C) (StripFuzzyExtra.reach n)
    rwa [m0]
  change (E i).h c+(D i0).h L+14≤(E i).h b+(D i0).h C
  omega

open Lean in
run_cmd do
  let n := `ForestFuzzyMix.mix
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripFuzzyExtra.protect, `StripTriNetwork.again, `StripTriGraph.middle] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestFuzzyMix
