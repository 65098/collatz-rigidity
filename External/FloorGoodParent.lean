import FloorGoodCylinder

/-! A uniformly bounded multiplicative jump to an odd parent in the
persistent good cylinder. -/
namespace FloorGoodParent
open CrossScale Q1Retention

theorem parent : ∃ C I : ℕ, ∀ b : ℕ, b%2=1 → b%3 ≠ 0 →
    ∃ y : ℕ, y%2=1 ∧ (b+4)*2^500 < y ∧ y ≤ C*b ∧ S y=b ∧
      ∀ i ≥ I, 1/4 ≤ UnitWord.G 500 i y := by
  obtain ⟨m,a,I,g⟩ := FloorGoodCylinder.cylinder
  refine ⟨2^(2*3^m+505),I,?_⟩
  intro b o u
  have v : 2^505*b%3 ≠ 0 := by
    rw [Nat.mul_mod,show (2:ℕ)^505%3=2 by decide +kernel]
    omega
  obtain ⟨y,e,p,r,l,t⟩ := UnitCylinder.lift m a _ v
  have w : 3*y+1 = 2^(e+1+505)*b := by
    rw [pow_add,pow_succ',mul_assoc,mul_assoc,←t]
    unfold T
    split <;> omega
  refine ⟨y,p,?_,?_,?_,fun i h => g i h y r⟩
  · have f := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2)
      (show 506≤e+1+505 by omega))
    rw [←w] at f
    omega
  · have f := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.add_le_add_right l 505))
    rw [←w] at f
    omega
  · have d (j : ℕ) : oddPart (2^j*b)=b := by
      induction j with
      | zero => simpa using od b o
      | succ j ih => rw [pow_succ',mul_assoc,ev,ih]
    rw [S,t,←mul_assoc,←pow_add,d]

#print axioms parent
end FloorGoodParent
