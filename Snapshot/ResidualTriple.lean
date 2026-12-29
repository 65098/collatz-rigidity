import TripleAverage
namespace ResidualTriple
open OddCharge HubVariance TripleAverage

-- A can be any residual weight chosen before selecting this round's shifts.
theorem relative (A : Nat → Nat) (B C : Nat → Nat → Nat) (n m Q R : Nat)
    (pn : 0<n) (pm : 0<m)
    (y : ∀ a<n, m≤Q*bill (B a) m) (z : ∀ a<n, n≤R*bill (C a) n) :
    ∃ q<m, ∃ d<n, bill A n ≤ (Q*R)*score A B C n q d := by
  obtain ⟨q,hq,d,hd,g⟩ := select A B C n m pn pm
  refine ⟨q,hq,d,hd,?_⟩
  have h := mono (fun a => (m*n)*A a)
      (fun a => (Q*R)*(A a*(bill (B a) m*bill (C a) n))) n (by
    intro a ha
    have e := Nat.mul_le_mul_right (A a) (Nat.mul_le_mul (y a ha) (z a ha))
    apply Nat.le_trans e
    exact Nat.le_of_eq (by ac_rfl))
  rw [scale,scale] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pm pn)
  exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left (Q*R) g)
    (Nat.le_of_eq (by ac_rfl)))

theorem decay (M : Nat → Nat) (D : Nat)
    (step : ∀ i, M i ≤ D*(M i-M (i+1))) (down : ∀ i, M (i+1) ≤ M i)
    (t : Nat) : D^t*M t ≤ (D-1)^t*M 0 := by
  induction t with
  | zero => simp
  | succ i ih =>
    have h : D*M (i+1) ≤ (D-1)*M i := by
      have h := step i
      rw [Nat.mul_sub] at h
      have l := Nat.mul_le_mul_left D (down i)
      rw [Nat.sub_mul, Nat.one_mul]
      omega
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [Nat.mul_right_comm ((D-1)^i) (D-1) (M 0), Nat.mul_comm _ (D-1)]
    apply Nat.le_trans _ (Nat.mul_le_mul_left (D-1) ih)
    exact Nat.le_of_eq (by ac_rfl)
#print axioms relative
#print axioms decay
end ResidualTriple
