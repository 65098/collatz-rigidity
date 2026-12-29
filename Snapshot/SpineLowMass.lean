-- Lean 4.19 / 4.30.0-rc2. Floored inverse mass on all distinct future sites.
import StableEntry
namespace SpineLowMass
open CrossScale Clock24 FloorRoot FloorVisits FloorBand FloorUnion OddCharge WordCover
open PrimitiveRoots FoldShell Classical

-- Includes the empty word and every prefix. Divisor 2^L. No cutoff on
-- the number of even steps except total length L, uniform in L.
def mass (L q z : Nat) : Nat :=
  match L with
  | 0 => 1
  | n+1 => 2^(n+1) + mass n q (2*z) +
      if z%3=2 ∧ 0<q then 3*mass n (q-1) ((2*z-1)/3) else 0

theorem cap (L q z : Nat) :
    mass L q z + 2*2^L ≤ 4*2^q*2^L ∧
    (z%3≠2 → mass L q z ≤ 2*2^q*2^L) := by
  induction L generalizing q z with
  | zero =>
    have : 0<2^q := Nat.pow_pos (by decide)
    simp only [mass,Nat.pow_zero,Nat.mul_one]
    omega
  | succ n ih =>
    obtain ⟨e,f⟩ := ih q (2*z)
    rw [mass,Nat.pow_succ 2 n]
    simp only [Nat.mul_assoc] at *
    rw [← Nat.mul_assoc (2^q) (2^n) 2]
    split
    next h =>
      have v := f (by omega)
      have b := (ih (q-1) ((2*z-1)/3)).1
      have g : 2^q*2^n=2*(2^(q-1)*2^n) := by
        rw [← Nat.mul_assoc,← Nat.pow_succ',show (q-1).succ=q by omega]
      omega
    · have l := Nat.le_mul_of_pos_left (2^n) (show 0<2^q from Nat.pow_pos (by decide))
      omega

theorem ceiling (L q z : Nat) : mass L q z ≤ 4*2^q*2^L := Nat.le_trans (Nat.le_add_right _ _) (cap L q z).1

noncomputable def sites (a d : Nat) := tally (fun i => Hits (2^d+i) a) (2^d)

theorem thin (a d k : Nat) : sites a d ≤ lost d k+9*k := by
  apply Nat.le_trans _ (Nat.add_le_add_left (visits (radius d k) (9*k) a (2^d) (2^d)) _)
  unfold sites lost sum tally
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i _
  by_cases g : Core (radius d k) (9*k) (2^d+i)
  · simp [bit,Hit,g,Hits] <;> exact Nat.le_refl _
  · simp [bit,g];split <;> omega

theorem sparseSites (a d r : Nat) (l : 252*r≤d) :
    2^r*2^r*sites a d ≤ 23*2^d := by
  have f : 2^r*2^r*19^(28*r)≤20^(28*r) := by
    rw [← Nat.mul_pow,Nat.pow_mul 19,Nat.pow_mul 20,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have e := Nat.le_trans (Nat.mul_le_mul_right (lost d (28*r)) f)
    (loss (28*r) d (by omega))
  rw [Nat.mul_right_comm (2^r*2^r),Nat.mul_left_comm 22] at e
  have b := Nat.le_of_mul_le_mul_right (by
    rw [Nat.mul_comm (22*2^d)];exact e :
    2^r*2^r*lost d (28*r)*19^(28*r)≤22*2^d*19^(28*r)) (by exact Nat.pow_pos (by decide))
  have y : 2^r*2^r*(9*(28*r))≤2^d := by
    by_cases h : r=0
    · simp [h]
    have g : 9*(28*r)≤2^8*2^r := by have := Nat.lt_two_pow_self (n:=r);omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ g)
    simp only [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t := Nat.mul_le_mul_left (2^r*2^r) (thin a d (28*r))
  rw [Nat.mul_add] at t
  omega

noncomputable def total (a d L q : Nat) := bill (fun i =>
    bit (Hits (2^d+i) a)*mass L q (2^d+i)) (2^d)

theorem joint (a d L q : Nat) (g : 252*q≤d) :
    2^q*total a d L q≤92*2^d*2^L := by
  have b : total a d L q≤(4*2^q*2^L)*sites a d := by
    unfold total sites tally
    rw [← TripleAverage.scale]
    apply HubVariance.mono
    intro i _
    rw [Nat.mul_comm (bit _)]
    exact Nat.mul_le_mul_right _ (ceiling _ _ _)
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  have v := Nat.mul_le_mul_right (2^L) (Nat.mul_le_mul_left 4 (sparseSites a d q g))
  rw [← Nat.mul_assoc 4 23] at v
  apply Nat.le_trans _ v
  exact Nat.le_of_eq (by ac_rfl)
#print axioms cap
#print axioms joint
end SpineLowMass
