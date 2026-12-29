-- Lean 4.30.0-rc2, imports IslandWindow from the external build.
import IslandWindow
import IslandTenLift
namespace IslandTenSeries
open IslandWindow IslandTenLift PrimitiveRoots FloorUnion IslandRules AdjacentSmall Classical CrossScale

def Source (n : ℕ) := ∃ k, n=162*k+19 ∧ diff n
def Target (y : ℕ) := Clean y ∧ Apart y ∧ ∃ k, Row k y ∧ diff (162*k+19)

theorem mass (h : ℕ) : block Source h 1 ≤ block Target (h+3) 5 := by
  unfold block
  rw [Nat.pow_succ, Nat.pow_add _ _ 5,Nat.pow_add _ _ 3,← Nat.one_mul (tally (fun y => _ ∧ Target y) _)]
  apply sumCover _ _ (fun y n => ∃ k, Row k y ∧ n=162*k+19)
  · rintro n l ⟨a,k,rfl,d⟩
    obtain ⟨y,p,q⟩ := project k d
    refine ⟨y,?_,⟨?_,⟨q,?_,?_⟩,apart p,k,p,d⟩,k,p,rfl⟩ <;>
      rcases p with u|u|u|u <;> omega
  intro y _ _
  apply cover _ (fun _ n => ∃ k, Row k y ∧ n=162*k+19)
  · exact fun n _ g => ⟨0,by decide,g⟩
  rintro i _ n _ m _ ⟨k,p,rfl⟩ ⟨l,q,rfl⟩
  rw [unique p q]

noncomputable def weight (P : ℕ → Prop) (h : ℕ) : ℝ := block P h 1 / (2:ℝ)^h

theorem push (s : ¬Summable (weight Source)) : ¬Summable (weight Target) := by
  intro t
  apply s
  apply Summable.of_nonneg_of_le (fun h => by unfold weight; positivity) _
    (((summable_nat_add_iff 3).mpr (widen Target t 5)).mul_left ((2:ℝ)^3))
  intro h
  unfold weight
  rw [pow_add (2:ℝ),← mul_div_assoc,mul_comm ((2:ℝ)^3),mul_div_mul_right _ _ (by positivity : (2:ℝ)^3≠0)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (mass h)) (by positivity)

theorem limit11 (k : ℕ) :
    let y := 2048*k+240
    run (2*y) 11=run (2*y+2) 11 := by
  have a := (DeepFork.shadow 480 (2*k) 11).2
  have b := (DeepFork.shadow 482 (2*k) 11).2
  rw [show run 480 11=20 by decide,show Clock24.odds 480 11=4 by decide] at a
  rw [show run 482 11=20 by decide,show Clock24.odds 482 11=4 by decide] at b
  dsimp only
  rw [show 2*(2048*k+240)=480+2^11*(2*k) by omega,
    show 480+2^11*(2*k)+2=482+2^11*(2*k) by omega,a,b]
#print axioms push
#print axioms limit11
end IslandTenSeries
