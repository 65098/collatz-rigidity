import IslandPortRatioLotUnion
import StripPoolWeighted
namespace ForestLotMass
open GuardDualFuture ForestGateFamily StripNearTest StripPoolShield StripPoolPhase FloorVisits Clock24
open StripPoolQuadratic StripPoolWindows StripPoolLong StripPoolWeighted StripPoolFlow
open StripPoolPolicy Finset Classical
noncomputable section
variable {n s : ℕ} {S U : Finset ℕ} {C : ℕ → Finset ℕ} {R : ℕ → ℕ} {D : ℕ → ℤ} {w : ℕ → ℕ → ℝ}

/-- Each endpoint has its own odd-step budget. Scaling exponents are chosen per incidence. -/
def arc (n z R : ℕ) (D : ℤ) (C : Finset ℕ) :=
  ∃ x t p l : ℕ,Landing (2^height n) x z t ∧ odds x t≤R ∧
    D+odds x t≤(p:ℤ) ∧ (p:ℤ)≤D+odds x t+depth n ∧ 3^p*(2^l*x)∈C

def Visits (n : ℕ) (A : ℕ → ℕ → Prop) (S U : Finset ℕ) (R : ℕ → ℕ) (D : ℕ → ℤ) (C : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  (∀ i∈S,∀ j∈U,0≤w i j) ∧ (∀ j∈U,fine n (C j)) ∧
  ∀ i∈S,∀ j∈U,0<w i j → ∃ z, A i z ∧ arc n z (R i) (D j) (C j)

theorem mass (a : 2^128≤n) {A : ℕ → ℕ → Prop} (z : ∀ i∈S,∀ v,A i v → v∈shell n)
    (g : ∀ i∈S,∀ j∈S,i≠j → ∀ v u,A i v → A j u → Shield n v u) (H : (∑ i∈S,R i)≤2^s)
    (v : Visits n A S U R D C w) {M : ℝ} (pos : ∀ i∈S,0<row U w i)
    (cap : ∀ i∈S,row U w i≤M) :
    ∑ j∈U,(loadV S w j)^2 ≤ ((S.card+8*GuardLinkTopWindow.K n*(s+2):ℕ):ℝ)*M^2 := by
  obtain ⟨h,sz,r⟩ := v
  apply energy h pos cap
  intro F d
  have t (i) (I : i∈S) := r i I _ (d i I).1 (d i I).2
  unfold arc at t
  choose! Z valid X T P J L B lo hi u using t
  have align (v) (k : v∈U) : Aligned n (cell S F v) X T P J := by
    intro i I j G _
    obtain ⟨i0,i1⟩ := mem_filter.mp I
    obtain ⟨j0,j1⟩ := mem_filter.mp G
    have l := hi i i0
    have q := lo j j0
    rw [i1] at l
    rw [j1] at q
    have X1 := u i i0
    have X2 := u j j0
    rw [i1] at X1
    rw [j1] at X2
    exact ⟨by omega,sz v k _ X1 _ X2⟩
  exact_mod_cast (StripPoolWindows.total (Z:=Z) a (fun i I => z i I _ (valid i I))
    (fun i I j J ne => g i I j J ne _ _ (valid i I) (valid j J)) L ((sum_le_sum B).trans H)
    (fun i I => (d i I).1) align).1
end
open Lean in
run_cmd do
  let n := `ForestLotMass.mass
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestLotMass.Visits, `ForestLotMass.arc, `StripPoolFlow.energy, `StripPoolWindows.total, `Finset.sum_le_sum] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLotMass
