import ForestOddTranslate
namespace ForestOddRigid
open ForestOddShared
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddTight IslandPortRatioRelayDrop

def Rigid (n : ℕ) :=
  let r := height n/3
  let a := gate n
  let loss := 41*height n/1000000
  ∃ W : Finset ℕ,2^(r+a-40*height n/1000000)<2*W.card ∧
    ∃ t≤5*height n,∃ q z,∃ u≤t,∃ p,
      Set.InjOn (fun x => (x%2^r,run x u)) W ∧
      (∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n) ∧ Landing (2^(stop n)) x z t ∧
        odds x t=q ∧ Landing (2^a) x (run x u) u ∧ odds x u=p ∧
        Landing (2^(stop n)) (run x u) z (t-u) ∧ odds (run x u) (t-u)=q-p ∧
        2^(a-loss)≤(W.filter fun y => y%2^r=x%2^r).card ∧
        2^(r-loss)≤(W.filter fun y => run y u=run x u).card) ∧
      ∀ x∈W,∃ v≤2^a,v≠run x u ∧ ∃ A⊆W,2^(r-83*height n/1000000)<A.card ∧
        Set.InjOn (fun y => y%2^r) A ∧
        ∃ y₀∈A,∃ w₀∈W,y₀≠w₀ ∧ y₀%2^r=w₀%2^r ∧
        ∀ y∈A,run y u=run x u ∧ ∃ w∈W,run w u=v ∧ y+w₀=y₀+w ∧
          ∀ j<r,run w j%2=run y j%2

theorem rigid {n : ℕ} (h : 2^128≤n) (S : Shared n) : Rigid n := by
  obtain ⟨W,B,t,T,q,z,u,U,p,P,L,H⟩ := S
  unfold Rigid
  intro r a loss
  refine ⟨W,B,t,T,q,z,u,U,p,P,L,?_⟩
  intro x X
  obtain ⟨v,b,ne,A,D,M,J,F⟩ := H x X
  obtain ⟨y₀,Y₀⟩ := card_pos.mp ((Nat.two_pow_pos _).trans M)
  obtain ⟨e₀,w₀,I₀,g₀,f₀⟩ := F y₀ Y₀
  have m := (ForestMixedPrefix.converse f₀).symm
  refine ⟨v,b,ne,A,D,M,J,y₀,Y₀,w₀,I₀,?_,m,?_⟩
  · intro eq
    exact ne (g₀.symm.trans ((congrArg (fun y => run y u) eq.symm).trans e₀))
  intro y Y
  obtain ⟨e,w,I,g,f⟩ := F y Y
  refine ⟨e,w,I,g,?_,f⟩
  have land (j) (i : j∈W) (s : ℕ) (E : run j u=s) : Landing (2^a) j s u :=
    E ▸ (L j i).2.2.2.1
  have count (j) (i : j∈W) := (L j i).2.2.2.2.1
  exact ForestOddTranslate.shift h (U.trans T) (land y (D Y) _ e) (land y₀ (D Y₀) _ e₀)
    (land w I _ g) (land w₀ I₀ _ g₀) (count _ (D Y)) (count _ (D Y₀)) (count _ I) (count _ I₀)
    (L _ (D Y)).1 (L _ (D Y₀)).1 (L _ I).1 (L _ I₀).1 (ForestMixedPrefix.converse f).symm m

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Rigid n :=
  (ForestOddShared.forced bad).mono fun _ h => ⟨h.1,rigid h.1 h.2⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddRigid.rigid, #[`ForestOddTranslate.shift,`ForestMixedPrefix.converse]),
      (`ForestOddRigid.forced, #[`ForestOddShared.forced,`ForestOddRigid.rigid])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddRigid
