import ExitBatch
import GuardArmStrip
namespace ExitRecord
open GuardArmStrip GuardArmCommon GuardArmLayers ActiveExit Clock24 CrossScale
open SummitResidue GateTest Classical

def screen (r x : ℕ) := splitExit r x ∨ ∃ T n, Strip T n x

theorem lateActive {x t r : ℕ} (p : 1≤r) (z : 2^(t+r)≤x)
    (w : screen r x) : Bad t (x%2^t) := by
  rcases w with u | ⟨T,n,f⟩
  · exact badWord z u
  have g : Test T x := f ⟨0,by omega⟩
  have c := (Nat.two_pow_pos _).trans_le z
  have l : t≤T := by
    by_contra! a
    exact (not_lt_of_ge (z.trans (support g))) (pow_lt_pow_right₀ (by decide) (by omega))
  by_contra b
  have e := ((AdjacentLagExact.balancedMod x t).mpr b).1
  have a : run x T=run (x+1) T := by
    calc
      _ = run (run x t) (T-t) := by rw [← shifted,Nat.add_sub_of_le l]
      _ = _ := by rw [e,← shifted,Nat.add_sub_of_le l]
  have y := (witness c g).2.2
  rw [a] at y;omega

theorem pooled : ∃ C : ℝ, 0≤C ∧ ∀ {L : ℕ → ℕ}, Monotone L →
    ∀ R N H r h n : ℕ, 1≤H → 1≤r → H^2+r≤h →
      H * (∑ A ∈ Finset.range N, if lossAt R A then 0 else
        weight (Piece L R (screen r) A) h n) ≤ C*n := by
  obtain ⟨C,p,b⟩ := collective
  refine ⟨C,p,fun m R N H r h n a t u => ?_⟩
  exact b m R N H h n a (by omega) _ (fun x v =>
    lateActive t ((Nat.pow_le_pow_right (by decide) u).trans v))

#print axioms lateActive
#print axioms pooled
end ExitRecord
