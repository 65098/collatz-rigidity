import GuardLinkCohort

namespace ForestMultiSync
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkCohort Finset

theorem restrict {n d c : ℕ} {D : ℕ → Port n} {i : ℕ → ℕ} {V W : Finset ℕ}
    (h : Sync d c D i V) (s : W ⊆ V) : Sync d c D i W := by
  obtain ⟨t,p,u,q,a,b⟩ := h
  exact ⟨t,p,u,q,fun v x => a v (s x),fun v x w y => b v (s x) w (s y)⟩

theorem extract {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V E : Finset ℕ}
    {z : ℕ} {D : ℕ → Port n} {i : ℕ → ℕ → ℕ}
    (a : 2^128≤n) (l : F.h k<F.h r) (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E,∀ v∈V,i y v∈(D v).S ∧ low (D v) (i y v)=y) {m : ℕ}
    (p : (cost n)^(2*E.card)*m<V.card) :
    ∃ W⊆V,m<W.card ∧ ∀ y∈E,∀ c≤1, Sync (depth n (F.h k)) c D (i y) W := by
  induction E using Finset.induction_on generalizing m with
  | empty =>
    exact ⟨V,Subset.refl _,by simpa using p,by simp⟩
  | @insert y E hy ih =>
    have b : cost n^(2*E.card)*(cost n*(cost n*m)) < V.card := by
      rw [card_insert_of_notMem hy,mul_add,mul_one,pow_add,pow_two] at p
      simpa only [mul_assoc] using p
    obtain ⟨U,u,q,g⟩ := ih (fun y t => s y (mem_insert_of_mem t)) b
    have sy := s y (mem_insert_self y E)
    obtain ⟨X,x,o,c0⟩ := GuardLinkCohort.extract (V:=U) (i:=i y) a l
      (fun v t => h v (u t)) (fun v t => sy v (u t)) (Nat.zero_le 1) q
    have xv := x.trans u
    obtain ⟨W,w,e,c1⟩ := GuardLinkCohort.extract (V:=X) (i:=i y) a l
      (fun v t => h v (xv t)) (fun v t => sy v (xv t)) (le_refl 1) o
    refine ⟨W,w.trans xv,e,?_⟩
    intro y' t c d
    rcases mem_insert.mp t with rfl|t
    · interval_cases c
      · exact restrict c0 w
      exact c1
    exact restrict (g y' t c d) (w.trans x)

open Lean in
run_cmd do
  let n := `ForestMultiSync.extract
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardLinkCohort.extract, `ForestMultiSync.restrict, `Finset.induction_on] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestMultiSync
