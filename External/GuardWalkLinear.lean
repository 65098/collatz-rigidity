-- Lean 4.30.0-rc2. One linear time for every binary prefix, an exact conditional mass.
import GuardWalkLead
namespace GuardWalkLinear
open GuardWalkLead GuardWalkMass GuardWalkProb GuardRankNoise ActiveWalk SummitTree Classical
noncomputable section

def cutoff (n : ℕ) := 4*(n.sqrt+1)
def price (n x : ℕ) :=
  if AdjacentSmall.gap x n ≤ cutoff n then 1 else 5*AdjacentSmall.gap x n+1

theorem rise {a b : Arm} {k t T : ℕ} (l : t≤T)
    (e : 2^t ≤ 2^k*(wins a b t).card) : 2^T ≤ 2^k*(wins a b T).card := by
  induction T,l using Nat.le_induction with
  | base => exact e
  | succ T _ ih =>
    have z := GuardSourceTower.lift (S:=wins a b T) (m:=T) (Finset.filter_subset _ _)
      (Nat.le_succ T)
    have u : ((Finset.range (2^(T+1))).filter (fun i => i%2^T∈wins a b T))⊆wins a b (T+1) := by
      intro i p
      obtain ⟨m,q⟩ := Finset.mem_filter.mp p
      exact Finset.mem_filter.mpr ⟨m,fun w => (Finset.mem_filter.mp q).2 (parent a b T i w)⟩
    rw [show T.succ-T=1 by omega,pow_one] at z
    rw [pow_succ]
    apply (Nat.mul_le_mul_right 2 ih).trans
    rw [mul_assoc];exact Nat.mul_le_mul_left _ (z.trans (Finset.card_le_card u))

theorem linear : ∃ K : ℕ, ∀ n x : ℕ, x<2^n →
    let T := K*(n+1)
    2^T ≤ 2^(price n x)*((Finset.range (2^T)).filter (Sync x n T)).card := by
  obtain ⟨C,f⟩ := existsClock
  refine ⟨64*C^2+555,?_⟩
  intro n x _
  let M := 11*(n+1)
  let u := cutoff n
  let t := steps C u M
  let T := (64*C^2+555)*(n+1)
  have low : M≤u^2 := by
    have h := Nat.lt_succ_sqrt n
    unfold M u cutoff;nlinarith
  have high : u^2≤64*(n+1) := by
    have h := Nat.sqrt_le n
    unfold u cutoff;nlinarith [Nat.sqrt_le_self n]
  have room : t+5*n≤T := by
    unfold t steps M T
    rw [mul_pow]
    nlinarith only [Nat.mul_le_mul_left (C^2) high,Nat.zero_le n]
  obtain ⟨s,p,q,b⟩ := pair x n
  have g : AdjacentSmall.gap x n≤n := by
    unfold AdjacentSmall.gap
    have := oddsLe x n
    have z := oddsLe (x+1) n
    omega
  have v : GuardRankRoute.charge s.1 s.2 ≤5*AdjacentSmall.gap x n := by
    rw [← b];exact cost s
  have sz : size n n+5*AdjacentSmall.gap x n≤M := by
    have := Nat.log2_le_self n
    unfold size M;omega
  have a : ∀ r, GuardRankReal.small M r → r.1≤u → tree live t r≤1/2 :=
    fun r z => f M u r z (by unfold u cutoff;omega) low
  have step : 2^T≤2^(price n x)*(wins (arm x n) (arm (x+1) n) T).card := by
    unfold price
    split
    next l =>
      have w : GuardRankReal.small M s := by
        have h := pow_le_pow_right₀ (by decide : (1:ℤ)≤4) (show size n n≤M by omega)
        exact ⟨by have := q.1;omega,by have := q.2.1;omega,by have := q.2.2;omega⟩
      exact rise (t:=t) (by omega) (by rw [pow_one];exact cover p (a s w (b.trans_le l)))
    next =>
      obtain ⟨j,y,r⟩ := steer a p q v sz
      exact rise (t:=t+j) (by omega) (r.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega))))
  apply step.trans
  apply Nat.mul_le_mul_left
  exact Finset.card_le_card (fun _ r => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp r).1,sync r⟩)
#print axioms linear
end
end GuardWalkLinear
