import ColumnCrowd
namespace ColumnCriterion
open Finset Classical NearColumns ColumnBill ColumnCrowd NearLanding PooledSource
noncomputable section
variable {n k H c : ℕ}

theorem many (p : 2 ≤ k) (d : 20*k ≤ 100*n) (a : 160*c ≤ k)
    (q : 2^(100*n) ≤ 4*c*(origin n H).card) :
    k+1 ≤ 48*c*(dates n H k (1920*c)).card := by
  have h := NearCriterion.reserve p d (Nat.mul_le_mul_right k a) q
  have u := cover (H:=H) p d
  have g := control (H:=H) (D:=1920*c) d
  have pos := Nat.two_pow_pos (100*n)
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [Nat.mul_le_mul_left (k+1) h,Nat.mul_le_mul_left (8*c) u,g,pos]

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ c L : ℕ, ∀ n k : ℕ, L < k → 20*k ≤ 100*n → ∀ H,
      k+1 ≤ 48*c*(dates n H k (1920*c)).card := by
  obtain ⟨c,L,h⟩ := CollatzDensity.shellDensity bad
  refine ⟨c,5*(L+(204*c)^3+100*c+2+2^c)+160*c+2,?_⟩
  intro n k l d H
  have pc := Nat.two_pow_pos c
  have big : 100*n < 2^(100*n) := Nat.lt_two_pow_self
  exact many (by omega) d (by omega)
    (frequent (by omega : (204*c)^3+100*c+2+2^c ≤ n) H (h _ (by omega)))

def Bound := ∀ c L : ℕ, ∃ n k : ℕ, L < k ∧ 20*k ≤ 100*n ∧
  ∃ H ≥ 2, 48*c*(dates n H k (1920*c)).card < k+1

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨c,L,f⟩ := necessary ⟨x,h,e⟩
  obtain ⟨n,k,l,d,H,_,b⟩ := p c L
  exact b.not_ge (f n k l d H)
#print axioms sufficient
end
end ColumnCriterion
