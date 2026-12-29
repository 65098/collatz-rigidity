import ForestPairSpace
import ForestPairResidue

namespace ForestPairBudget
open Clock24 CrossScale FloorVisits

theorem budget {C : Finset ℕ} {f : ℕ → ℕ} {a u p d k z w i : ℕ}
    (I : i∈C) (D : d<u)
    (S : ∀ j∈C,run i d+run (f j) d=run j d+run (f i) d)
    (L : ∀ j∈C,Landing (2^a) j z u ∧ odds j u=p ∧ odds j d=k)
    (R : ∀ j∈C,Landing (2^a) (f j) w u ∧ odds (f j) u=p ∧ j%2^d=f j%2^d ∧
      run j d%2≠run (f j) d%2) :
    let e := Nat.dist (2^(u-d)*z+3^(p-k)*run (f i) d) (2^(u-d)*w+3^(p-k)*run i d)
    k≤p ∧ e%2=1 ∧ 2^d*e=Nat.dist (2^u*z+3^p*f i) (2^u*w+3^p*i) ∧
    3*(3^(p-k)*((C.image fun j=>run j d).card-1)+e+(3^(p-k)-2^(p-k)))≤2^(u-d)*(p-k) := by
  have split {x y : ℕ} (A : Landing (2^a) x y u) (B : odds x u=p) (K : odds x d=k) :
      k≤p ∧ Landing (2^a) (run x d) y (u-d) ∧ odds (run x d) (u-d)=p-k := by
    obtain ⟨v,h⟩ := FloorVisits.label (r:=0) A D.le
    rw [B,K] at h
    exact ⟨by omega,v,by omega⟩
  have left (j) (J : j∈C) := split (L j J).1 (L j J).2.1 (L j J).2.2
  have right (j) (J : j∈C) := split (R j J).1 (R j J).2.1
    (((ForestMixedPrefix.prefix (R j J).2.2.1 d le_rfl).1.symm).trans (L j J).2.2)
  have kp := (left i I).1
  exact ⟨kp,ForestPairResidue.odd (Nat.sub_pos_of_lt D) (R i I).2.2.2,
    ForestPairResidue.scale (R i I).2.2.1 (L i I).2.2 D.le kp,
    ForestPairSpace.sharp (X:=fun j => run j d) (Y:=fun j => run (f j) d)
      I S (fun j J => (left j J).2) (fun j J => (right j J).2)⟩

open Lean in
run_cmd do
  let n := `ForestPairBudget.budget
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`FloorVisits.label,`ForestMixedPrefix.prefix,`ForestPairResidue.odd,
      `ForestPairResidue.scale,`ForestPairSpace.sharp] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPairBudget
