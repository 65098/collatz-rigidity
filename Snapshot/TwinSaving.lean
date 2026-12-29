-- Lean 4.19 and 4.30.0-rc2. Depends only on PortMinimum.
import PortMinimum
namespace TwinSaving
open LastOdd PortMinimum CrossScale Clock24 FloorRoot

theorem shift (k : Nat) : 2^(6*k)%27=(1+9*k)%27 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
    rw [show 2^6%27=10 by decide];omega

theorem bound {k w x u : Nat} (link : 2*w=3*u+1)
    (h : Min w (6*k) x)
    (good : (u+3*k)%9=2 ∨ (u+3*k)%9=8) :
    9*x+5≤4*(2^(6*k)*w) := by
  have mod : (2^(6*k)*w)%27=((1+9*k)*w)%27 := by
    rw [Nat.mul_mod,shift,Nat.mul_mod (1+9*k)]
  have val : (2^(6*k)*w)%27=(w+18*k)%27 := by
    rw [mod,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    have f : (9*(k*w))%27=(18*k)%27 := by
      have l : (k*w)%3=(k*2)%3 := by
        rw [Nat.mul_mod,show w%3=2 by omega,Nat.mul_mod k 2 3]
      omega
    rw [Nat.add_mod,f,← Nat.add_mod]
  have a : (2^(6*k)*w)%9=2 ∨ (2^(6*k)*w)%9=8 := by omega
  obtain ⟨i,p⟩ := (valid w (6*k)).mpr a
  have eq := p.2.2
  have residue : i%9=(u+3*k)%9 := by omega
  have b : (2^0*i)%9=2 ∨ (2^0*i)%9=8 := by
    rw [Nat.pow_zero,Nat.one_mul,residue]
    omega
  obtain ⟨y,q⟩ := (valid i 0).mpr b
  have d := h.2.2 y q.2.1 (PortCross.forward ⟨1,hit q⟩ ⟨1,step p⟩)
  have j := q.2.2
  rw [Nat.pow_zero,Nat.one_mul] at j
  omega
#print axioms bound
end TwinSaving

namespace TwinSaving
open PortMinimum
theorem pair {k a z v x y : Nat} (e : 2*z=3*a+1) (f : 2*v=3*z+1)
    (ma : a%3=1 ∨ a%9=5) (r : z%9=2 ∨ z%9=8) (p : Min z (6*k) x) (q : Min v (6*k) y) :
    (9*x+5≤4*(2^(6*k)*z) ∨ 9*y+5≤4*(2^(6*k)*v)) ∨
       (z%9=2 ∧ k%3=1) := by
  by_cases h : (z+3*k)%9=2 ∨ (z+3*k)%9=8
  · exact .inl (.inr (bound f q h))
  by_cases l : z%9=2
  · exact .inr ⟨l,by omega⟩
  exact .inl (.inl (bound e p (by omega)))
#print axioms pair
end TwinSaving
