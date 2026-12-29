import ForestTriEarlyResult
import ForestReuseLevels
import ForestReuseCap

namespace ForestReuseGraph
open ForestTriSimultaneous ForestGateFamily ForestOddTight ForestTriTwinHit ForestTriShared Finset

def Across (n t:ℕ) (V:Finset ℕ) (f:ℕ→ℕ) (X:Fin 4→ℕ→ℕ) (i k:Fin 4) (j:ℕ) :=
  height n/50<j ∧ j<height n/5 ∧ ∃ U⊆V,∃ W⊆V,
    2^(14*height n/100)<U.card ∧ 2^(14*height n/100)<W.card ∧
    U.card≤2*((2^gate n-1)/3^(j+1)+1) ∧
    ∀ q∈U,∀ v∈W,alt f q j v ∧ change (X i) q j t v ∧ change (X k) q j t v

theorem graph {n t:ℕ} {V:Finset ℕ} {f:ℕ→ℕ} {X:Fin 4→ℕ→ℕ}
    (h:2^128≤n) (I:Set.InjOn f V) (H:∀ q∈V,f q<2^gate n) (R:Rich n t V f X) :
    ∃ i k:Fin 4,i≠k ∧ ∃ J:Finset ℕ,height n/100≤J.card ∧ ∀ j∈J,Across n t V f X i k j := by
  classical
  obtain ⟨i,k,N,K,D,B,L⟩ := R
  let P := fun q j v => height n/50<j ∧ j<height n/5 ∧
    (∃ W⊆V,2^(14*height n/100)<W.card ∧ W=V.filter (fun w=>f w%3^(j+1)=v) ∧
      ∀ w∈W,alt f q j w ∧ change (X i) q j t w ∧ change (X k) q j t w)
  have pick (q j:ℕ) : ∃ v:ℕ, Layer n t V f X i k q j → P q j v ∧ v<3^(j+1) := by
    by_cases A:Layer n t V f X i k q j
    · obtain ⟨l,r,W,s,b,m,a⟩ := A
      obtain ⟨v,Y⟩ := card_pos.mp ((Nat.two_pow_pos _).trans b)
      refine ⟨f v%3^(j+1),fun _ => ⟨⟨l,r,W,s,b,?_,a⟩,Nat.mod_lt _ (by positivity)⟩⟩
      ext w
      exact ⟨fun u=>mem_filter.mpr ⟨s u,(m v Y w (s u)).mpr u⟩,fun u=>
        (m v Y w (mem_filter.mp u).1).mp (mem_filter.mp u).2⟩
    exact ⟨0,fun a=>(A a).elim⟩
  choose g G using pick
  have layers (q) (Q:q∈K) : ∃ J:Finset ℕ,height n/100≤J.card ∧
      ∀ j∈J,P q j (g q j) ∧ j<height n/5 ∧ g q j<3^(j+1) := by
    obtain ⟨J,b,A⟩ := L q Q
    exact ⟨J,b,fun j Y=>⟨(G q j (A j Y)).1,(A j Y).2.1,(G q j (A j Y)).2⟩⟩
  obtain ⟨J,b,A⟩ := ForestReuseLevels.levels h B (fun q j=>P q j (g q j)) g layers
  refine ⟨i,k,N,J,b,?_⟩
  intro j Y
  obtain ⟨U,S,u,v,Hv⟩ := A j Y
  have all (q) (Q:q∈U) : P q j v := (Hv q Q).2 ▸ (Hv q Q).1
  obtain ⟨q,Q⟩ := card_pos.mp ((Nat.two_pow_pos _).trans u)
  obtain ⟨l,r,W,s,w,e,_⟩ := all q Q
  have same (a) (Z:a∈U) : ∀ b∈W,alt f a j b ∧ change (X i) a j t b ∧ change (X k) a j t b := by
    obtain ⟨_,_,W',_,_,e',m⟩ := all a Z
    rwa [e,←e']
  obtain ⟨y,z⟩ := card_pos.mp ((Nat.two_pow_pos _).trans w)
  have sub : U⊆V := fun _ x=>D (S x)
  exact ⟨l,r,U,sub,W,s,u,w,ForestReuseCap.cap (I.mono sub) (fun a Z=>H a (sub Z))
    (fun a Z=>(same a Z y z).1),same⟩

open Lean in
run_cmd do
  let n := `ForestReuseGraph.graph
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestReuseLevels.levels,`ForestReuseCap.cap] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestReuseGraph
