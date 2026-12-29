import LogApprox
import TurnPath
import TurnMeshReal
import Proofs.TurnBudget

namespace TurnMesh
open TurnPath

def Dense (q : ℕ) : Prop := ∀ u v : ℝ, ∃ i : ℕ, i < q ∧
  ∃ z : ℤ, |(u+i*LogApprox.α) - v - z| ≤ 2/(q : ℝ)

theorem mesh {N q R : ℕ} (b : 2<q) (room : 4*N<q*R) (a : Dense q)
    (x : ℕ) (_hx : x<N) (y : ℕ) (hy : y<N) (l : R≤y) (h : y+R<N) :
    ∃ i<q, path N i x≤N+y+R ∧ N+y≤path N i x+R := by
  obtain ⟨i,hi,z,e⟩ := a (phase N x) (phase N y)
  let w := (phase N x + (i:ℝ)*alpha) - z
  have near : |w-phase N y|≤2/(q:ℝ) := by
    unfold w
    rw [sub_right_comm]
    exact e
  obtain ⟨hw,hw',up,lo⟩ := TurnMeshReal.localize
    (N:=(N:ℝ)) (R:=(R:ℝ)) (q:=(q:ℝ)) (y:=(y:ℝ))
    (by exact_mod_cast (show 0<N by omega)) (by exact_mod_cast b)
    (by exact_mod_cast room) (by exact_mod_cast l) (by exact_mod_cast h)
    (unphase hy) near
  have f : Int.fract (phase N x + (i:ℝ)*alpha) = w := by
    have p : Int.fract w=w := Int.fract_eq_self.mpr ⟨hw,hw'⟩
    unfold w at p
    rwa [Int.fract_sub_intCast] at p
  have eq : point N i x = (N:ℝ)*Real.exp (w*Real.log 2) := by
    unfold point
    rw [f]
  rw [← eq] at up lo
  have pos : 0≤point N i x := by rw [eq];positivity
  have low := Nat.floor_le pos
  have top := Nat.lt_floor_add_one (point N i x)
  refine ⟨i,hi,?_,?_⟩
  · unfold path
    exact_mod_cast low.trans up
  · have g : (N:ℝ)+y < (⌊point N i x⌋₊:ℝ)+R+1 := by linarith
    have t : N+y<⌊point N i x⌋₊+R+1 := by exact_mod_cast g
    exact Nat.le_of_lt_succ t

noncomputable def net {N q R : ℕ} (b : 2<q) (room : 4*N<q*R) (a : Dense q) :
    TurnBudget.Net N q R where
  pos := by omega
  path := TurnPath.path N
  start := fun _ h => TurnPath.start h
  inside := fun i _ _ h => TurnPath.inside i h
  step := fun i _ _ h => TurnPath.step i h
  thin := fun i _ y => TurnPath.thin N i y
  mesh := mesh b room a

end TurnMesh
