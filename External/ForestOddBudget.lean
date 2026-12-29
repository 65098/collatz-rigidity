import ForestDelayedResult
namespace ForestOddBudget
open ForestGateFamily Finset

theorem excess {n a c x y q Z r k : ℕ} (le : a≤c) (w : y≤2^c) (T : q≤5*height n)
    (lt : x<y) (p : x%2^r=y%2^r) (m : x%3^k=y%3^k)
    (big : 2^(c+2-a)*(5*height n+1)≤2^r*3^k) (_pos : 0<Z) (_base : 3^q*y≤Z) (upper : Z≤2*3^q*y)
    (F G : ℕ → ℕ) (ex : Z=3^q*x+∑ i∈range q,F i) (ey : Z=3^q*y+∑ i∈range q,G i) :
    ∃ i<q,G i<F i ∧ Z<3*2^a*F i := by
  by_contra! h
  have term (i) (I : i∈range q) : 3*2^a*F i ≤ 3*2^a*G i + Z := by
    rcases lt_or_ge (G i) (F i) with l|l
    · exact (h i (mem_range.mp I) l).trans (Nat.le_add_left _ _)
    exact (Nat.mul_le_mul_left _ l).trans (Nat.le_add_right _ _)
  have L := sum_le_sum term
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_range,smul_eq_mul] at L
  have g : (3*2^a)*y ≤ (3*2^a)*x+q*(2*y) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^q)
    linarith only [L,Nat.mul_le_mul_left (3*2^a) ex.le,
      Nat.mul_le_mul_left (3*2^a) ey.ge,Nat.mul_le_mul_left q upper]
  have u : 2*2^c≤3*2^a*2^(c+2-a) := by
    rw [mul_assoc,←pow_add,show a+(c+2-a)=c+2 by omega,pow_add]
    omega
  have v : q*(2*y)<3*2^a*(2^(c+2-a)*(5*height n+1)) := by
    rw [←mul_assoc (3*2^a),mul_comm q]
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 w).trans u)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le T) (by positivity))
  have near : y<x+2^(c+2-a)*(5*height n+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3*2^a)
    rw [mul_add]
    exact g.trans_lt (Nat.add_lt_add_left v _)
  exact ForestTernaryMod.separate lt.ne (lt.trans_le (Nat.le_add_right _ _)) near big
    ((Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow r k (by decide : Nat.Coprime 2 3))).mp ⟨p,m⟩)

open Lean in
run_cmd do
  let n := `ForestOddBudget.excess
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.sum_le_sum,`ForestTernaryMod.separate,`Nat.modEq_and_modEq_iff_modEq_mul] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddBudget
