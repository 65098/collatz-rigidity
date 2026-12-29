import ForestQuietThreshold
import GuardLinkQuietFiber
namespace ForestQuietLex
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical GuardLinkJumpNetwork GuardLinkJumpChain GuardLinkQuietOrder
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y a m : ℕ} {i j : Arm n}

theorem order (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (M : m∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (X : x∈W) (Y : y∈W) (h : active f r E i x y) :
    let L := potential f r a O T w i j
    less f r m j x y ↔ L y < L x ∨ (L x=L y ∧ less f r m i x y) := by
  intro L
  by_cases e : L x=L y
  · rw [← GuardLinkQuietFiber.agree g k A M (p m M) b c X Y e,e]
    simp
  have stable (v) (N : v∈E) : less f r m j x y ↔ less f r v j x y := by
    apply (ForestQuietTransfer.iffOrder p (g x X) (g y Y) M N j.1 j.2).mp
    intro B
    exact e (conserved g k R A l b c ⟨X,Y,h,m,M,v,N,B⟩)
  let S := fun v (z : Arm n) => slot (F f v) (r x v) (r y v) z.1 z.2
  let u := weight (F f a) O T w j
  let v := weight (F f a) O T w i
  have sig (q) (Q : q∈E) (z : Arm n) : less f r q z x y ↔
      (S a z).A*diff (F f q) (r x q) (r y q)<(S a z).M*(S a z).Y := by
    have eq : S q z=S a z := pinned (k q Q a A) ((g x X).2 q Q a A z.1 z.2)
      ((g y Y).2 q Q a A z.1 z.2)
    rw [←eq]
    exact sign (i:=z) (p q Q) Q (g x X) (g y Y)
  have rel : ratio (S a i) (S a j) u v := same b c _ _
  have U : 0<u := (factor c (r x a) (r y a)).1
  have V0 : 0<v := (factor b (r x a) (r y a)).1
  have gap : L x-L y=v*(S a j).Y-u*(S a i).Y := by
    change L x-L y=v*(V f r a j x-V f r a j y)-u*(V f r a i x-V f r a i y)
    unfold L potential v u
    ring
  obtain ⟨q,Q,t,H,B⟩ := h
  have different : ¬(less f r q i x y ↔ less f r t i x y) :=
    fun z => (ForestQuietTransfer.iffOrder p (g x X) (g y Y) Q H i.1 i.2).mpr z B
  constructor
  · intro G
    left
    by_contra! no
    have back (o) (P : o∈E) : less f r o i x y :=
      (sig o P i).mpr (ForestQuietThreshold.push (show ratio (S a j) (S a i) v u from rel.symm)
        V0 U (by omega) _ ((sig o P j).mp ((stable o P).mp G)))
    exact different (iff_of_true (back q Q) (back t H))
  rintro (G|⟨z,_⟩)
  · have forward (o) (P : o∈E) (F0 : less f r o i x y) : less f r m j x y :=
      (stable o P).mpr ((sig o P j).mpr
        (ForestQuietThreshold.push rel U V0 (by omega) _ ((sig o P i).mp F0)))
    by_contra no
    exact different (iff_of_false (fun b => no (forward q Q b)) (fun b => no (forward t H b)))
  exact (e z).elim
end
open Lean in
run_cmd do
  let n := `ForestQuietLex.order
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardLinkQuietFiber.agree, `ForestQuietTransfer.iffOrder, `ForestQuietThreshold.push,
      ``conserved, ``pinned, ``sign, `GuardLinkJumpBox.same, ``factor] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietLex
