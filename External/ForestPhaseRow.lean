import ForestPhaseLift
import ForestPhaseCount

namespace ForestPhaseRow
open ForestGateFamily FloorVisits Clock24 CrossScale Finset ForestOddTight ForestPhaseLift

def err (r u p x : ℕ) := 2^(u-r)*run x u - 3^p*(x/2^r) - phase r p x

theorem row {n u p x : ℕ} {C : Finset ℕ} (U : height n/3≤u)
    (L : ∀ y∈C,Landing (2^gate n) y (run y u) u ∧ odds y u=p)
    (P : ∀ y∈C,y%2^(height n/3)=x%2^(height n/3)) :
    let m:=p-odds x (height n/3)
    (C.image fun y=>run y u%3^p).card ≤ 2^(u-height n/3)*m/3+1-(3^m-2^m) := by
  let r := height n/3
  let m := p-odds x r
  have c := @ForestPhaseCount.count (u-r) p (phase r p x) (3^m-2^m)
    (2^(u-r)*m/3) (C.image fun y => run y u)
  rw [image_image] at c
  apply c
  intro z Z
  obtain ⟨y,Y,rfl⟩ := mem_image.mp Z
  obtain ⟨e,lo,hi,E⟩ := ForestPhaseLift.lift (L y Y).1 (L y Y).2 U
  rw [(ForestMixedPrefix.prefix (P y Y) r le_rfl).1] at lo hi
  refine ⟨e,lo,by unfold r at hi; unfold m r; omega,?_⟩
  rw [E,phase_congr (P y Y),add_right_comm]
  unfold Nat.ModEq
  simp [r,Nat.add_mul_mod_self_left]

theorem triangle (r u p x y z : ℕ) :
    let a := Nat.dist (err r u p x) (err r u p y)
    let b := Nat.dist (err r u p y) (err r u p z)
    let c := Nat.dist (err r u p x) (err r u p z)
    a+b=c ∨ a+c=b ∨ b+c=a := by
  dsimp only [Nat.dist]
  omega

theorem residual {r u p x y a : ℕ} (U : r≤u) (P : x%2^r=y%2^r)
    (L : Landing (2^a) x (run x u) u) (E : odds x u=p) :
    2^(u-r)*run x u=phase r p y+3^p*(x/2^r)+err r u p x := by
  obtain ⟨e,_,_,w⟩ := ForestPhaseLift.lift L E U
  rw [←phase_congr P,err]
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseRow.row, #[`ForestPhaseCount.count,`ForestPhaseLift.lift,
        `ForestPhaseLift.phase_congr,`ForestMixedPrefix.prefix]),
      (`ForestPhaseRow.triangle, #[`ForestPhaseRow.err,`Nat.dist]),
      (`ForestPhaseRow.residual, #[`ForestPhaseLift.lift,`ForestPhaseLift.phase_congr])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseRow
