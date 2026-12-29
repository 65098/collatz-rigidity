import PooledCertificate

namespace Competition
open TernaryEnergy HeightPool OddCharge WordCover HeightGain

structure PositiveTables (F : Nat → Nat → Nat) (C k : Nat) : Prop where
  positive : 0<C
  recurrence : Tables F C (k+1)
  layers : ∀ i≤k, layer (F (i+1)) i

variable {F : Nat → Nat → Nat} {C k : Nat}

theorem initialScale (h : PositiveTables F C k) :
    0<F 1 1 ∧ C=3*F 1 1 ∧ E (F 1) 3=5*(F 1 1*F 1 1) := by
  have l : Atom 1 (F 1) := h.layers 0 (Nat.zero_le _)
  have z : F 1 0=0 := l.2.1 0
  have a : 2*F 1 1=F 1 2 := l.2.2 0
  have b : F 1 4=F 1 1 := l.1 1
  have c : 2*F 1 2=F 1 4+C := by
    simpa [prev,h.recurrence.1] using h.recurrence.2 0 (by omega) 2
  have p := h.positive
  refine ⟨by omega,by omega,?_⟩
  simp [E,bill,sq,z,← a]
  rw [show 2*F 1 1*(2*F 1 1)=4*(F 1 1*F 1 1) by rw [show 4=2*2 by decide];ac_rfl]
  omega

/-- Cancel the proven positive base scale, retaining only counts and powers. -/
theorem normalizedPool (h : PositiveTables F C k) (D lo : Nat) :
    let n := 3*3^k
    let M := bill (fun i => weight (n+i) lo D) (2*n)
    let K := bill (fun i => bit (¬Safe (2^(lo+1)) (n+i))) (2*n)
    9*7^k*M^2 ≤ 40*K*4^D*3^k := by
  intro n M K
  obtain ⟨p,c,e⟩ := initialScale h
  have r : 7^k*((C*M)*(C*M)) ≤ (8*K*(2^D*2^D))*(3^k*E (F 1) 3) :=
    PooledCertificate.certificate F C k D lo h.recurrence h.layers
  rw [c,e] at r
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos p p)
  rw [show 9=3*3 by decide,show 40=8*5 by decide,show 4=2*2 by decide,
    Nat.mul_pow,Nat.pow_two M]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans r (Nat.le_of_eq (by ac_rfl)))

end Competition
