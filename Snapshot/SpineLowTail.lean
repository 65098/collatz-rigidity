-- Lean 4.19 / 4.30-rc2. Low odd depth, arbitrary elapsed time and source cutoff.
import SpineLowWords
namespace SpineLowTail
open SpineLowMass SpineLowWords CrossScale Clock24 FloorRoot OddCharge WordCover Classical
noncomputable def raw (a d L N : Nat) := bill (fun i =>
  bit (Hits (2^d+i) a)*bill (words L (d/252) (2^d+i)) N) (2^d)

theorem shell (a d L N : Nat) :
    2^(d/252)*raw a d L N≤92*2^d*2^L := by
  apply Nat.le_trans _ (joint a d L (d/252) (by omega))
  apply Nat.mul_le_mul_left
  unfold raw total
  apply HubVariance.mono
  intro i _
  exact Nat.mul_le_mul_left _ (bound _ _ _ _)

-- R is any clearing denominator for the outer normalization 1/2^d.
-- L,N may vary arbitrarily by shell, and even subfamilies are allowed.
def Paid (a R : Nat) (F : Nat → Nat) :=
  ∀ d, ∃ L N, 2^d*2^L*F d ≤ R*raw a d L N

theorem one {a R : Nat} {F : Nat → Nat} (p : Paid a R F) (d : Nat) :
    2^(d/252)*F d ≤ 92*R := by
  obtain ⟨L,N,w⟩ := p d
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d*2^L from
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ w)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (shell _ _ _ _))
  exact Nat.le_of_eq (by ac_rfl)

def block (F : Nat → Nat) (r : Nat) := bill (fun i => F (252*r+i)) 252

theorem blockBound {a R : Nat} {F : Nat → Nat} (p : Paid a R F) (r : Nat) :
    2^r*block F r ≤ 23184*R := by
  have h (n : Nat) (l : n≤252) :
      2^r*bill (fun i => F (252*r+i)) n≤n*(92*R) := by
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      have y := one p (252*r+n)
      rw [show (252*r+n)/252=r by omega] at y
      rw [bill,Nat.mul_add,Nat.succ_mul n]
      exact Nat.add_le_add (ih (by omega)) y
  have v := h 252 (Nat.le_refl _)
  unfold block;omega

def tail (F : Nat → Nat) (r m : Nat) := bill (fun i => block F (r+i)) m

theorem jointTail {a R : Nat} {F : Nat → Nat} (p : Paid a R F) (r m : Nat) :
    2^r*tail F r m ≤ 46368*R := by
  have shift (r m : Nat) : tail F r (m+1)=block F r+tail F (r+1) m := by
    induction m with
    | zero => simp [tail,bill]
    | succ m ih =>
      unfold tail at *
      rw [bill,ih,bill,
        show r+m.succ=r+1+m by omega,Nat.add_assoc]
  induction m generalizing r with
  | zero => simp [tail,bill]
  | succ m ih =>
    have v := ih (r+1)
    rw [Nat.pow_succ,Nat.mul_right_comm] at v
    rw [shift,Nat.mul_add]
    have := blockBound p r
    omega
#print axioms shell
#print axioms jointTail
end SpineLowTail
