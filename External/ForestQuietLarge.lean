import ForestQuietMany
import ForestQuietTransfer
import ForestQuietRank
namespace ForestQuietLarge
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme GuardLinkPoolPhase
noncomputable section
variable {n : ℕ}

theorem large {f : ℕ → Sample n} {E Z W : Finset ℕ} {d : ℕ}
    (a : 2^128≤n) (D : height n/20000≤d) (ne : E.Nonempty)
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (h : Joint f E Z W d) :
    ∃ r : ℕ → ℕ → ℕ, (∀ x∈W, RowsAt f x E (r x) ∧ ∀ i∈E,∀ j b,∀ z,
      (z∈Z ∧ z∈shell n ∨ ∃ l, l ≤ i ∧ z∈lot (f l)) →
      Strong n z (out (atRow (F f i) (r x i)) j b)) ∧
    ∃ C : Finset (Col n), n/2^100<C.card ∧
      ∀ v : Fin 4 ↪ ℕ, (∀ i,v i∈E) →
      ∀ X⊆W,∀ Y⊆W, X.Nonempty → Y.Nonempty →
        ∃ i j : Fin 4, v i≠v j ∧ ∃ A⊆X,∃ B⊆Y,
          X.card≤2^(8*(n+1))*A.card ∧ Y.card≤2^(8*(n+1))*B.card ∧
          ∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y (v i) (v j) l b := by
  obtain ⟨r,g,C,c,t⟩ := extreme a D ne p k h
  refine ⟨r,g,C,c,?_⟩
  intro v u X s Y z b e
  let I := Fin 4 × Col n × Bool
  let L := fun (w : I) (x : ℕ) => rem0 (F f (v w.1)) w.2.1 w.2.2 (r x (v w.1))
  obtain ⟨A,sub,B,subB,H,K,o⟩ := ForestQuietMany.many univ X Y L
  have size : (univ : Finset I).card=8*(n+1) := by simp [I,Col];ring
  rw [size] at H K
  have pos {S T : Finset ℕ} (w : S.Nonempty) (q : S.card≤2^(8*(n+1))*T.card) : T.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0,card_empty,mul_zero] at q
    exact (card_pos.mpr w).not_ge q
  obtain ⟨x,hx⟩ := pos b H
  obtain ⟨y,hy⟩ := pos e K
  have X0 := (g x (s (sub hx))).1
  have Y0 := (g y (z (subB hy))).1
  obtain ⟨i,I0,j,_,U,P⟩ := t x (s (sub hx)) y (z (subB hy))
  obtain ⟨i,j,ij,R⟩ := ForestQuietRank.quiet p k X0 Y0 I0 U P v u
  refine ⟨i,j,v.injective.ne ij,A,sub,B,subB,H,K,?_⟩
  intro m M l N q Q d0
  apply (ForestQuietTransfer.iffOrder p (g m (s (sub M))).1 (g l (z (subB N))).1 (u i) (u j) q d0).mpr
  have r0 := (ForestQuietTransfer.iffOrder p X0 Y0 (u i) (u j) q d0).mp (R q Q d0)
  exact (o (i,q,d0) (mem_univ _) m M l N x hx y hy).trans
    (r0.trans (o (j,q,d0) (mem_univ _) m M l N x hx y hy).symm)
end
open Lean in
run_cmd do
  let n := `ForestQuietLarge.large
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardLinkJumpExtreme.extreme, `ForestQuietRank.quiet, `ForestQuietMany.many, `ForestQuietTransfer.iffOrder] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietLarge
