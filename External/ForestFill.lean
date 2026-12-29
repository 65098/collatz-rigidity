import BandBranch
import ActiveSurvival

namespace ForestFill
open GuardSourceGrid GuardBloomWindow PrimitiveRoots SummitResidue

theorem fill {h w d H m : ℕ} (S : Finset ℕ) (sub : S ⊆ rows (clip H) w (d+1) h)
    (l : h+1≤m) (u : m≤h+1+w) :
    S.card * 2^(m-(h+1)) ≤ tally (Bad m) (2^m) := by
  classical
  let B := (Finset.range (2^m)).filter (Bad m)
  have count : tally (Bad m) (2^m) = B.card := by
    suffices (tally (Bad m) (2^m) : ℝ) = B.card by exact_mod_cast this
    unfold B
    rw [GuardArmWalk.asSum,← Finset.sum_boole]
    simp [WordCover.bit]
  let A := S ×ˢ Finset.range (2^(m-(h+1)))
  have low {x : ℕ} (p : x∈S) : x<2^(h+1) :=
    Finset.mem_range.mp (GuardBloomCost.fitsPool h (GuardBloomGrid.inside (sub p)).2)
  rw [count,show S.card * 2^(m-(h+1)) = A.card by simp [A]]
  apply Finset.card_le_card_of_injOn (fun z => z.1 + 2^(h+1)*z.2)
  · rintro ⟨x,r⟩ e
    obtain ⟨p,q⟩ := Finset.mem_product.mp e
    have a : r < 2^(m-(h+1)) := Finset.mem_range.mp q
    have sz : x+2^(h+1)*r < 2^m := by
      have b := Nat.mul_le_mul_left (2^(h+1)) a
      rw [Nat.mul_succ,← pow_add,Nat.add_sub_of_le l] at b
      have := low p
      omega
    obtain ⟨j,y,_,_,_,eq,_,c⟩ := GuardBloomGrid.branch (sub p) r
      (a.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
    have z := SummitResidue.project (StripIntercept.never (fun v => c.2 (v.mp c.1)) m m)
    rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 u),eq,Nat.mod_eq_of_lt sz] at z
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr sz,z⟩
  · rintro ⟨x,r⟩ p ⟨y,s⟩ q eq
    change x+2^(h+1)*r=y+2^(h+1)*s at eq
    have a := congrArg (fun z => z%2^(h+1)) eq
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (low (Finset.mem_product.mp p).1),
      Nat.mod_eq_of_lt (low (Finset.mem_product.mp q).1)] at a
    change x=y at a
    subst y
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel eq))

open Lean in
run_cmd do
  let n := `ForestFill.fill
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`GuardBloomGrid.branch, `SummitResidue.project, `StripIntercept.never] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestFill
