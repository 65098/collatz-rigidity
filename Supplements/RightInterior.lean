import RightWide
namespace RightInterior
open Clock24 StripCoupledWide
theorem positive {j x : ℕ} (p : 2^48≤j) (q : x∈pool j) : 0<x := by
  by_contra! h
  have e := (balanced p q (by decide : 0≤1) (le_refl (40000*j))).2
  rw [show x=0 by omega,X,mul_zero,Nat.add_zero,Nat.add_zero] at e
  have b : odds (2^(40000*j)) (40000*j)=0 := by
    have t := (DeepFork.shadow 0 1 (40000*j)).1
    simpa only [mul_one,zero_add,(ExplicitStart.zeroPair _).2] using t
  rw [b] at e
  omega

theorem interior {j x : ℕ} (p : 2^48≤j) (q : x∈pool j) :
    2^(40000*j)<X j x ∧ X j x+1<2^(40000*j+1) := by
  have z := positive p q
  exact ⟨Nat.lt_add_of_pos_right (by positivity : 0<2^(4*j)*x),
    (RightWide.shell (by omega : 0<j) (StripInterval.normal q).1 (le_refl 1)).2⟩
#print axioms positive
#print axioms interior
end RightInterior
