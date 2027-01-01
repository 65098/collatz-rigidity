import GuardWalkLinear
namespace UniformLift
open GuardWalkLinear GuardWalkMass CrossScale Clock24 Classical Finset

def RealLift (x n t r : ℕ) : Prop :=
  ∀ u : ℕ, let y := x+2^n*r+2^(n+t)*u
           run y (n+t)=run (y+1) (n+t) ∧ odds y (n+t)=odds (y+1) (n+t)

theorem exact (x n t r : ℕ) (p : x<2^n) (q : r<2^t) :
    Sync x n t r ↔ RealLift x n t r := by
  have l : x+2^n*r<2^(n+t) := by
    rw [pow_add]
    have h := Nat.mul_le_mul_left (2^n) q
    rw [Nat.mul_succ] at h
    omega
  constructor
  · intro s u
    apply s
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  intro g y e
  have h := g (y/2^(n+t))
  simp only [←e,Nat.mod_add_div] at h
  exact h

theorem linearReal : ∃ K : ℕ, ∀ n x : ℕ, x<2^n →
    let t := K*(n+1)
    2^t ≤ 2^(price n x)*((range (2^t)).filter (RealLift x n t)).card := by
  obtain ⟨K,s⟩ := linear
  refine ⟨K,fun n x p => ?_⟩
  have h := s n x p
  dsimp only at h ⊢
  rwa [filter_congr (p:=Sync x n _) (q:=RealLift x n _) (fun r a => exact x n _ r p (mem_range.mp a))] at h
#print axioms exact
#print axioms linearReal
end UniformLift
