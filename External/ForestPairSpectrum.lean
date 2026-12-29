import ForestPairDirect
import ForestPairLift
namespace ForestPairSpectrum
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddTight ForestPairBand

def Spectrum (n : ℕ) :=
  let r := height n/3
  let a := gate n
  ∃ W : Finset ℕ,2^(r+a-40*height n/1000000)<2*W.card ∧
    ∃ u≤5*height n, r≤u ∧ ∃ p,∀ x∈W,
      let V := (W.filter fun y => y%2^r=x%2^r).image (fun y => run y u)
      (Landing (2^a) x (run x u) u ∧ odds x u=p) ∧
      2^(a-41*height n/1000000)≤V.card ∧
      (∀ w∈V,Band n u p (run x u) w) ∧
      2^(height n/2000000)*(V.image fun w=>w%3^p).card≤3^p ∧
      (3^p≤2^a → 2^(height n/2000000)*V.card≤2*2^a)

theorem spectrum {n : ℕ} (h : 2^128≤n) (S : ForestPairResult.Split n) : Spectrum n := by
  obtain ⟨W,B,t,T,q,z,u,U,p,P,L,H⟩ := S
  have rle : height n/3≤u := by
    obtain ⟨x,X⟩ := card_pos.mp (show 0<W.card by
      have := (Nat.two_pow_pos _).trans B
      omega)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,d,l,_,e,_⟩ := H x X
    exact l.trans e.le
  unfold Spectrum
  intro r a
  refine ⟨W,B,u,U.trans T,rle,p,?_⟩
  intro x X V
  let A := W.filter fun y => y%2^r=x%2^r
  have inj : Set.InjOn (fun y=>run y u) A := by
    intro y Y w J e
    obtain ⟨i,g⟩ := mem_filter.mp Y
    obtain ⟨k,l⟩ := mem_filter.mp J
    exact P i k (Prod.ext (g.trans l.symm) e)
  have E : V.card=A.card := card_image_of_injOn inj
  have Q (i) (I : i∈W) := (L i I).2.2.2.2.1
  have R (i) (I : i∈W) := (L i I).2.2.2.1
  have banded : ∀ w∈V,Band n u p (run x u) w := by
    intro w J
    obtain ⟨y,Y,rfl⟩ := mem_image.mp J
    obtain ⟨I,e⟩ := mem_filter.mp Y
    exact ForestPairDirect.direct (U.trans T) (R x X) (R y I) (Q x X) (Q y I) e.symm rle
  have thin := ForestPairThin.thin h (U.trans T) (L x X).1 (R x X) (Q x X) rle
  have small := (Nat.mul_le_mul_left _ (ForestPairBand.count banded)).trans thin
  refine ⟨⟨R x X,Q x X⟩,((L x X).2.2.2.2.2.2.2.1.trans_eq E.symm),banded,small,
    ForestPairLift.bound ?_ small⟩
  intro w J
  obtain ⟨y,Y,rfl⟩ := mem_image.mp J
  exact (R y (mem_filter.mp Y).1).2.1

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Spectrum n :=
  (ForestPairResult.forced bad).mono fun _ h => ⟨h.1,spectrum h.1 h.2⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairSpectrum.spectrum, #[`ForestPairDirect.direct,`ForestPairThin.thin,`ForestPairBand.count,`ForestPairLift.bound]),
      (`ForestPairSpectrum.forced, #[`ForestPairResult.forced,`ForestPairSpectrum.spectrum])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairSpectrum
