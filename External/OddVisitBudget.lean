import LandingRate

namespace OddVisitBudget
open Finset OddCharge Clock24 CrossScale
noncomputable section

def left (F : Finset ℕ) (k : ℕ) := ∑ s ∈ F, if k ≤ s then 1 else 0
def mark (F : Finset ℕ) (k : ℕ) := if k ∈ F then 1 else 0

theorem next (F : Finset ℕ) (k : ℕ) :
    left F (k+1) + mark F k = left F k := by
  have e : mark F k = ∑ s ∈ F, if k = s then 1 else 0 := by simp [mark]
  unfold left
  rw [e,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  split_ifs <;> omega

def scale (f : ℕ → ℕ) (d : ℕ) := bill (fun i => f (odds i d)) (2^d)
def mass (f : ℕ → ℕ) (d : ℕ) : ℝ := (scale f d:ℝ)/2^d

theorem fork (f : ℕ → ℕ) (x d : ℕ) :
    f (odds x (d+1)) + f (odds (x+2^d) (d+1)) =
    f (odds x d) + f (odds x d+1) := by
  have g := DeepFork.shadow x 1 d
  simp only [Nat.mul_one] at g
  have t : 3^odds x d%2=1 := by
    generalize odds x d=j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  simp only [odds,g.1,g.2]
  by_cases a : run x d % 2 = 0
  · rw [a,show (run x d+3^odds x d)%2=1 by omega];simp
  rw [show run x d % 2=1 by omega,show (run x d+3^odds x d)%2=0 by omega]
  simp [add_comm]

theorem balance (F : Finset ℕ) (d : ℕ) :
    scale (left F) (d+1) + scale (mark F) d = 2*scale (left F) d := by
  unfold scale
  rw [pow_succ',SeedMass.parts,←TripleAverage.add,←TripleAverage.scale]
  apply Competition.sumEq
  intro i _
  rw [fork,add_assoc,next,two_mul]

theorem visits (F : Finset ℕ) (l r : ℕ) :
    ∑ d ∈ Icc l r, mass (mark F) d ≤ 2*F.card := by
  have e (m : ℕ) :
      ∑ d ∈ range m, mass (mark F) d + 2*mass (left F) m = 2*F.card := by
    induction m with
    | zero => simp [mass,scale,bill,odds,left]
    | succ m ih =>
      have j : mass (mark F) m + 2*mass (left F) (m+1) = 2*mass (left F) m := by
        have b := congrArg (fun n : ℕ => (n:ℝ)) (balance F m)
        unfold mass
        rw [pow_succ]
        push_cast at b
        field_simp
        linarith only [b]
      rw [sum_range_succ,add_assoc,j,ih]
  have sub : Icc l r ⊆ range (r+1) := fun i a =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp a).2)
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold mass; positivity)).trans
  exact (le_add_of_nonneg_right (by unfold mass; positivity : 0 ≤ 2*mass (left F) (r+1))).trans_eq (e _)
#print axioms visits
end
end OddVisitBudget
