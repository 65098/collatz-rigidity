import FloorRayTest
import UnitUniform

/-! A small scaled class charge rules out short odd clocks from small
unit sources to any exit of that class. -/
namespace FloorRaySpeed
open CrossScale FloorCanonical EventualFloorFlow FloorRayTest UnitUniform
open StreamEdge Q1Retention NetSum
variable {a b x N j M : ℕ}

theorem same (o : a%2=1) (e : S^[j] a=b) : least b = least a := by
  obtain ⟨d,l,r⟩ := reach a (by omega) j
  rw [←e,←r]
  clear r l
  induction d with
  | zero => rfl
  | succ d ih => exact (FloorLaw.stable _).trans ih

theorem budget (h : least b = least x) (q : exit N b) :
    mass b ≤ net (fun y => least y = least x ∧ high N y) := by
  have d := FloorRayBudget.exits (A:={b}) (N:=N) (G:=fun y => least y = least x)
    (by intro y; dsimp; rw [FloorLaw.stable]) (by simpa using And.intro h q)
  simpa using d

theorem short (o : a%2=1) (u : a%3≠0) (h : least a = least x)
    (e : S^[j] a=b) (q : exit N b) (l : j ≤ depth b) :
    (N:ℝ)*eta ≤ a * scaled x N := by
  have v := triangle o u l
  rw [e] at v
  have g := v.trans (budget ((same o e).trans h) q)
  have p : 0 < (a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have m := mul_le_mul_of_nonneg_left ((div_le_iff₀ p).mp g) (Nat.cast_nonneg N)
  rw [scaled,mul_comm (a:ℝ),mul_assoc]
  exact m

theorem long (o : a%2=1) (u : a%3≠0) (h : least a = least x)
    (e : S^[j] a=b) (q : exit N b) (s : a<M)
    (r : (M:ℝ)*scaled x N ≤ N*eta) : depth b < j := by
  by_contra! l
  have p : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from (Nat.zero_le b).trans_lt q.1)
  have d := short o u h e q l
  have v : 0 < scaled x N := pos_of_mul_pos_right
    ((mul_pos p eta_pos).trans_le d) (Nat.cast_nonneg _)
  exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr s) v).not_ge (r.trans d)

#print axioms short
#print axioms long
end FloorRaySpeed
