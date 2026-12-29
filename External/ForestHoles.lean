import GuardRankGap
import ForestPairs

namespace ForestHoles
open Finset ForestPairs Classical

theorem bound {h x : ℕ} (u : x<2^(h+1)) (b : ℕ) :
    let W := b+77*(h+1+b)+4
    (hits h W x).card + 2^b ≤ 2^W := by
  intro W
  let m := h+1+b
  let k := 77*m+4
  have w : W=b+k := by unfold W k m; omega
  have extend {a j z t : ℕ} (l : z<2^a) (v : t<2^j) : z+2^a*t<2^(a+j) := by
    have e := Nat.mul_le_mul_left (2^a) (Nat.succ_le_of_lt v)
    rw [Nat.mul_succ] at e
    rw [pow_add]
    omega
  have gap (t : ℕ) : ∃ r : ℕ, t<2^b → r<2^k ∧
      ∀ y : ℕ, y%2^(m+k)=x+2^(h+1)*t+2^m*r → ¬OrbitWindows.Boundary y := by
    by_cases e : t<2^b
    · obtain ⟨r,a,c⟩ := GuardRankGap.empty (extend u e)
      exact ⟨r,fun _ => ⟨a,c⟩⟩
    exact ⟨0,fun a => (e a).elim⟩
  choose r f using gap
  let F := fun t => t+2^b*r t
  have holes : 2^b ≤ ((range (2^W)) \ hits h W x).card := by
    rw [← card_range (2^b)]
    apply card_le_card_of_injOn F
    · intro t a
      have l := mem_range.mp a
      obtain ⟨v,e⟩ := f t l
      refine mem_sdiff.mpr ⟨mem_range.mpr (w.symm ▸ extend l v),?_⟩
      intro hit
      obtain ⟨j,_,y,p,eq⟩ := (mem_filter.mp hit).2
      have c : OrbitWindows.Boundary y :=
        (mem_filter.mp (mem_filter.mp (mem_filter.mp p).1).1).2.1.1.2
      apply e y _ c
      rw [show m+k=h+1+W by unfold m; omega,eq]
      unfold F m
      rw [pow_add 2 (h+1) b]
      ring
    intro t a s c eq
    have z := congrArg (fun y => y%2^b) eq
    simpa only [F,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp a),
      Nat.mod_eq_of_lt (mem_range.mp c)] using z
  have sub : hits h W x ⊆ range (2^W) := filter_subset _ _
  rw [card_sdiff_of_subset sub,card_range] at holes
  have s := (card_le_card sub).trans_eq (card_range _)
  omega

open Lean in
run_cmd do
  let n := `ForestHoles.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`GuardRankGap.empty, `Finset.card_le_card_of_injOn, `Finset.card_sdiff_of_subset] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestHoles
