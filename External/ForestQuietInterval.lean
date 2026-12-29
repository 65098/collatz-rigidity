import ForestQuietReverse
import GuardLinkQuietOrder
namespace ForestQuietInterval
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpBox GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkJumpExtreme Finset Classical
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
  {x y z m : ℕ} {i : Arm n}

theorem side (a : 2^128≤n) (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (Z : z∈W) (M : m∈E) (h : Reach f r E W i i x y)
    (out : ¬Reach f r E W i i x z) : less f r m i x z ↔ less f r m i y z := by
  have fixed (u v : ℕ) (U : u∈W) (V : v∈E) (o : ¬Reach f r E W i i u z) :
      less f r m i u z ↔ less f r v i u z := by
    apply (ForestQuietTransfer.iffOrder p (g u U) (g z Z) M V i.1 i.2).mp
    intro e
    have b : active f r E i u z := ⟨m,M,v,V,e⟩
    exact o (.rel _ _ ⟨U,Z,b,b⟩)
  induction h with
  | refl => rfl
  | symm _ _ e ih => exact (ih (fun w => out (.trans _ _ _ (.symm _ _ e) w))).symm
  | trans _ _ _ e _ ih jh => exact (ih out).trans (jh (fun w => out (.trans _ _ _ e w)))
  | rel x y e =>
    have o : ¬Reach f r E W i i y z := fun w => out (.trans _ _ _ (.rel _ _ e) w)
    obtain ⟨X,Y,⟨u,U,v,V,b⟩,_⟩ := e
    have ne : y≠z := by rintro rfl;exact o (.refl _)
    have nx : x≠z := by rintro rfl;exact out (.refl _)
    have D := ForestQuietReverse.strict a (p u U) U (g y Y) (g z Z) ne i.1 i.2
    have F := ForestQuietReverse.strict a (p v V) V (g y Y) (g z Z) ne i.1 i.2
    have H := ForestQuietReverse.strict a (p u U) U (g x X) (g z Z) nx i.1 i.2
    have K := ForestQuietReverse.strict a (p v V) V (g x X) (g z Z) nx i.1 i.2
    have L := fixed x u X U out
    have R := fixed x v X V out
    have S := fixed y u Y U o
    have T := fixed y v Y V o
    by_contra q
    apply (ForestQuietTransfer.iffOrder p (g x X) (g y Y) U V i.1 i.2).mpr _ b
    unfold less at *
    omega

theorem interval (a : 2^128≤n) (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (Z : z∈W) (M : m∈E) (h : Reach f r E W i i x y)
    (l : less f r m i x z) (u : less f r m i z y) : Reach f r E W i i x z := by
  by_contra o
  exact (lt_asymm u) ((side a p g Z M h o).mp l)
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestQuietInterval.side, #[`ForestQuietTransfer.iffOrder, `ForestQuietReverse.strict,
        `GuardLinkJumpNetwork.Reach, `GuardLinkQuietOrder.less]),
      (`ForestQuietInterval.interval, #[`ForestQuietInterval.side, `lt_asymm])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestQuietInterval
