import ForestDualGate
import ForestDualCost
import GuardPackShape

namespace ForestDualRows
open ForestDualGate ForestGatePacking ForestGateFamily IslandPortDigitAfter GuardPackShape Finset

def remaining (n : ℕ) := bits n - 6 * clock ((n+2)^6)

theorem last {n : ℕ} : ForestGateUniversal.InBlock ((n+2)^6) n :=
  ⟨Nat.pow_lt_pow_left (by omega) (by decide),le_rfl⟩

theorem margin {n : ℕ} (a : 2^128≤n) :
    (n+1)^6/40 + 6 * clock ((n+2)^6) ≤ bits n := by
  obtain ⟨_,_,_,p,_⟩ := IslandPortGateLists.scale a last
  have t := Nat.le_self_pow (by decide : 6≠0) (n+1)
  unfold bits IslandPortGateNormal.lower height
  unfold extra at *
  omega

theorem rows {n : ℕ} (a : 2^128≤n) : 2^remaining n ≤ tight n := by
  obtain ⟨_,_,_,_,g,u,l⟩ := IslandPortGateLists.scale a last
  have b := margin a
  rw [tight,Nat.le_div_iff_mul_le (by positivity)]
  let k := clock ((n+2)^6)
  calc
    _ ≤ 2^remaining n * (2^k*(2^k)^4*2^k) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul (l.trans u) (Nat.pow_le_pow_left u _))
        (Nat.pow_le_pow_right (by decide) g))
    _ = 2^bits n := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      congr 1
      unfold remaining k
      omega

theorem bound {n : ℕ} (a : 2^128≤n) : copies n ≤ tight n := by
  apply le_trans _ (rows a)
  apply Nat.pow_le_pow_right (by decide)
  have := margin a
  unfold remaining
  omega

theorem surplus {n : ℕ} (a : 2^128≤n) :
    (shapes n).card * 2^(extra n+(remaining n-(n+1)^6/40)) < tight n := by
  have b := margin a
  apply lt_of_lt_of_le _ (rows a)
  rw [pow_add,← mul_assoc]
  apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (price (n:=n) (by omega)) (Nat.two_pow_pos _))
  rw [copies,← pow_add,Nat.add_sub_of_le (by unfold remaining;omega : (n+1)^6/40≤remaining n)]

def retained (n : ℕ) := remaining n - (2*width n + extra n + 1)

theorem sameShape {n : ℕ} (a : 2^128≤n) (f : ℕ → Finset ℕ × ℕ)
    (h : ∀ i<tight n, f i∈shapes n) :
    ∃ v∈shapes n, 2^retained n ≤ ((range (tight n)).filter fun i => f i=v).card := by
  have size : (shapes n).card = 2^(2*width n+extra n+1) := by
    rw [shapes,card_product,card_powerset,Nat.card_Icc,card_range,← pow_add]
    congr 1
    unfold width
    omega
  have k := price (n:=n) (by omega)
  rw [size,← pow_add,copies] at k
  have t := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp k
  have m := margin a
  have cost : (shapes n).card * 2^retained n ≤ tight n := by
    rw [size,← pow_add]
    apply le_trans _ (rows a)
    apply Nat.pow_le_pow_right (by decide)
    unfold retained remaining
    omega
  let F := fun v => (range (tight n)).filter fun i => f i=v
  have sub : range (tight n) ⊆ (shapes n).biUnion F := by
    intro i p
    exact mem_biUnion.mpr ⟨f i,h i (mem_range.mp p),mem_filter.mpr ⟨p,rfl⟩⟩
  by_contra! z
  have pos : (shapes n).Nonempty := card_pos.mp (by rw [size];positivity)
  have s : (∑ v∈shapes n, (F v).card) < ∑ _v∈shapes n, 2^retained n :=
    sum_lt_sum_of_nonempty pos z
  rw [sum_const,smul_eq_mul] at s
  have q := (card_le_card sub).trans card_biUnion_le
  rw [card_range] at q
  exact (s.trans_le cost).not_ge q

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualRows.last, #[`Nat.pow_lt_pow_left]),
      (`ForestDualRows.margin, #[`IslandPortGateLists.scale]),
      (`ForestDualRows.rows, #[`ForestDualRows.margin, `IslandPortGateLists.scale]),
      (`ForestDualRows.bound, #[`ForestDualRows.rows]),
      (`ForestDualRows.sameShape, #[`GuardPackShape.price, `ForestDualRows.rows]),
      (`ForestDualRows.surplus, #[`GuardPackShape.price, `ForestDualRows.rows])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestDualRows
