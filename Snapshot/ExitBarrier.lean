import Proofs.ReverseExact
import SlowCylinder
import InverseExit
/- Lean 4.19.0. Finite consequence of the minimum for ONE fixed exit.
   No hypothesis that a whole orbit diverges, or that any integer is bad. -/
namespace ExitBarrier
open CrossScale Clock24 OddCharge InverseExit ReverseSieve

def Least (A a b : Nat) :=
  b%3 ≠ 0 ∧ b≤A ∧ (∃ t, FirstHigh A b a t) ∧
    ∀ y t, y%3 ≠ 0 → y≤A → FirstHigh A y a t → b≤y

theorem before {A a b y d : Nat} (m : Least A a b)
    (u : y%3≠0) (small : y<b) (e : run y d=b) :
    ∃ i<d, High A (run y i) := by
  apply Classical.byContradiction
  intro g
  obtain ⟨t,h⟩ := m.2.2.1
  have z : FirstHigh A y a (d+t) := by
    refine ⟨by rw [shifted,e,h.1],h.2.1,?_⟩
    intro i l hit
    by_cases q : i<d
    · exact g ⟨i,q,hit⟩
    have p := h.2.2 (i-d) (by omega)
    rw [←e,←shifted,Nat.add_sub_of_le (by omega)] at p
    exact p hit
  exact Nat.not_le_of_gt small (m.2.2.2 y _ u (Nat.le_trans (Nat.le_of_lt small) m.2.1) z)

theorem backwards (x j : Nat) : x ≤ 2^j*run x j := by
  have h := ordered x j
  exact Nat.le_trans (by
    change x ≤ 3^odds x j*x
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right x
      (show 1≤3^odds x j from Nat.pow_pos (by decide))) h

theorem excursion {A a b y d : Nat} (m : Least A a b)
    (u : y%3≠0) (small : y<b) (e : run y d=b) :
    A*A < 2^d*(y*b) := by
  obtain ⟨i,t,h⟩ := before m u small e
  have r := backwards (run y i) (d-i)
  rw [←shifted,Nat.add_sub_of_le (Nat.le_of_lt t),e] at r
  calc
    A*A < run y i * run y i := Nat.mul_lt_mul_of_lt_of_lt h.1 h.1
    _ ≤ (2^i*y)*(2^(d-i)*b) := Nat.mul_le_mul (SlowCylinder.upper _ _) r
    _ = (2^i*2^(d-i))*(y*b) := by ac_rfl
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt t)]

theorem noShortRow {A a b d : Nat} (m : Least A a b) (cap : 2^d*(b*b)≤A*A) :
    ¬∃ r, Valid r ∧ r.depth=d ∧ b%modulus r=r.residue := by
  intro q
  obtain ⟨y,u,e,h⟩ := (exactDepth b d).mpr q
  have p := ordered y d
  unfold top base at p
  rw [e] at p
  have s : y<b := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (show 0<y by omega)) p)
  exact Nat.not_le_of_gt (excursion m u s e)
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt s))) cap)

#print axioms before
#print axioms excursion
#print axioms noShortRow
end ExitBarrier
