import DepthPool
import DepthClocks
import DepthGrid

namespace DepthPacking
open DepthPool DepthClocks IslandPortMulti IslandRestart GateTest Filter Classical
noncomputable section

def Frame (h L n : ℕ) (D : ℕ → ℕ) (T : Finset ℕ) (I J : ℕ → ℕ → ℕ) :=
  T ⊆ pool h ∧ 2^h < 128*(h+1)^2*T.card ∧ n*L ≤ h ∧
  (∀ d<n, D d ∈ band h) ∧ (∀ d<n, ∀ e<n, d<e → D d+L≤D e) ∧
  (∀ x∈T, ∀ d<n, First (D d) x (I x d) ∧ First (D d) (x+1) (J x d) ∧
    top I J x d ≤ h ∧ L ≤ top I J x d) ∧
  (∀ x∈T, ∀ d<n, ∀ e<n, d<e → top I J x d + L ≤ top I J x e) ∧
  ∀ x∈T, h ≤ 128*L*(good I J L x n).card

theorem buildFrom {h L : ℕ} {S : Finset ℕ} (sub : S ⊆ pool h) (l : 2^128≤h) (p : 0<L) (b : 128*L≤h)
    (w : L ≤ StripSigned.K (h/16)) (mass : 2^h < (h+1)^2*S.card) :
    ∃ n D T I J, T ⊆ S ∧ Frame h L n D T I J := by
  have ne : S.Nonempty := by
    by_contra! r
    simp [r] at mass
  obtain ⟨n,D,T,s,k,u,z,f,c⟩ := DepthGrid.grid ne p b (clean h) (fun _ e => enough (sub e))
  have keep {x} (e : x∈T) : StripClockCost.keep h x :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (sub (s e))).1).1).2
  have a (x d : ℕ) : ∃ i j, x∈T → d<n →
      First (D d) x i ∧ First (D d) (x+1) j := by
    by_cases r : x∈T ∧ d<n
    · obtain ⟨i,j,v⟩ := exists_pair l (keep r.1) (z d r.2)
      exact ⟨i,j,fun _ _ => v⟩
    exact ⟨0,0,fun e o => (r ⟨e,o⟩).elim⟩
  choose I J g using a
  refine ⟨n,D,T,I,J,s,s.trans sub,?_,u,z,f,?_,?_,?_⟩
  · exact mass.trans_le (by rw [mul_comm 128,mul_assoc]; exact Nat.mul_le_mul_left _ k)
  · intro x e d o
    obtain ⟨v,q⟩ := g x d e o
    have := (Finset.mem_Icc.mp (z d o)).1
    have := StripSigned.floor v
    exact ⟨v,q,bounded l (keep e) (z d o) v q,by unfold top;omega⟩
  · intro x e d o j a t
    have r := f d o j a t
    have i := advance (g x d e o).1 (g x j e a).1 (by omega)
    have m := advance (g x d e o).2 (g x j e a).2 (by omega)
    unfold top;omega
  intro x e
  apply (c x e).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro d o
  obtain ⟨m,r⟩ := Finset.mem_filter.mp o
  have i := Finset.mem_range.mp m
  obtain ⟨v,q⟩ := g x d e i
  exact Finset.mem_filter.mpr ⟨m,w.trans (separated l (keep e) (z d i) v q r.1 r.2).le⟩

theorem build {h L : ℕ} (l : 2^128≤h) (p : 0<L) (b : 128*L≤h)
    (w : L ≤ StripSigned.K (h/16)) (mass : 2^h < (h+1)^2*(pool h).card) :
    ∃ n D T I J, Frame h L n D T I J := by
  obtain ⟨n,D,T,I,J,_,f⟩ := buildFrom (Finset.Subset.refl _) l p b w mass
  exact ⟨n,D,T,I,J,f⟩

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`DepthPacking.buildFrom, #[`DepthGrid.grid, `DepthPool.enough, `DepthClocks.exists_pair,
        `DepthClocks.bounded, `DepthClocks.advance, `DepthClocks.separated, `StripSigned.floor]),
      (`DepthPacking.build, #[`DepthPacking.buildFrom])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end DepthPacking
