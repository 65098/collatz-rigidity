import ForestFill

namespace ForestPairs
open Classical PrimitiveRoots SummitResidue

noncomputable def hits (h w x : ℕ) :=
  (Finset.range (2^w)).filter fun r => GuardSourceBloom.Ext DepthPool.pool w r h x

theorem count (h w : ℕ) (S : Finset ℕ) (sub : S⊆DepthPool.pool h) :
    (∑ x∈S, (hits h w x).card) ≤ tally (Bad (h+1+w)) (2^(h+1+w)) := by
  let m := h+1+w
  let B := (Finset.range (2^m)).filter (Bad m)
  have count : tally (Bad m) (2^m) = B.card := by
    suffices (tally (Bad m) (2^m) : ℝ) = B.card by exact_mod_cast this
    unfold B
    rw [GuardArmWalk.asSum,← Finset.sum_boole]
    simp [WordCover.bit]
  have low {x : ℕ} (p : x∈S) : x<2^(h+1) :=
    Finset.mem_range.mp (GuardBloomCost.fitsPool h (sub p))
  rw [count, ← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun z => z.1 + 2^(h+1)*z.2)
  · rintro ⟨x,r⟩ e
    obtain ⟨j,_,y,p,eq⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp e).2).2
    have c : OrbitWindows.Boundary y :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).1).2.1.1.2
    have z := SummitResidue.project (StripIntercept.never (fun v => c.2 (v.mp c.1)) m m)
    change y%2^m = x+2^(h+1)*r at eq
    change x+2^(h+1)*r ∈ B
    rw [← eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),z⟩
  · rintro ⟨x,r⟩ p ⟨y,s⟩ q eq
    change x+2^(h+1)*r=y+2^(h+1)*s at eq
    have a := congrArg (fun z => z%2^(h+1)) eq
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (low (Finset.mem_sigma.mp p).1),
      Nat.mod_eq_of_lt (low (Finset.mem_sigma.mp q).1)] at a
    change x=y at a
    subst y
    have rs : r=s := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel eq)
    rw [rs]

open Lean in
run_cmd do
  let n := `ForestPairs.count
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`ForestPairs.hits, `SummitResidue.project, `StripIntercept.never] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPairs
