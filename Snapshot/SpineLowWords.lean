-- Lean 4.19 / 4.30-rc2. Real inverse multiplicities, kernel bound by SpineLowMass.mass.
import SpineLowMass
namespace SpineLowWords
open SpineLowMass CrossScale Clock24 GateTest OddCharge WordCover TripleAverage Classical

def atom (L q z y s : Nat) :=
  if run y s=z ∧ odds y s≤q then 2^(L-s)*3^(odds y s) else 0

def words (L q z y : Nat) := bill (fun r => atom L q z y (L-r)) (L+1)

theorem recStep (n q z y : Nat) :
    words (n+1) q z y =
      (if y=z then 2^(n+1) else 0) + words n q (2*z) y +
      if z%3=2 ∧ 0<q then 3*words n (q-1) ((2*z-1)/3) y else 0 := by
  have h (s : Nat) : atom (n+1) q z y (s+1) = atom n q (2*z) y s +
      (if z%3=2 ∧ 0<q then 3 else 0)*atom n (q-1) ((2*z-1)/3) y s := by
    unfold atom
    rw [run,odds,Nat.succ_sub_succ_eq_sub]
    by_cases a : run y s%2=0
    · have b : T (run y s)=z ↔ run y s=2*z := by unfold T;split <;> omega
      simp only [b,a,Nat.add_zero]
      by_cases l : z%3=2 ∧ 0<q
      · rw [if_neg (show ¬(run y s=(2*z-1)/3 ∧ odds y s≤q-1) by omega)]
        simp
      · rw [if_neg l];simp
    · have o : run y s%2=1 := by omega
      rw [o,Nat.pow_succ,if_neg (show ¬(run y s=2*z ∧ odds y s≤q) by omega)]
      unfold T
      split
      · contradiction
      split
      next l =>
        rw [if_pos (show z%3=2 ∧ 0<q by omega),
          if_pos (show run y s=(2*z-1)/3 ∧ odds y s≤q-1 by omega),Nat.zero_add]
        ac_rfl
      · split <;> split <;> first | omega | simp
  have b : bill (fun r => atom (n+1) q z y (n+1-r)) (n+1) =
      words n q (2*z) y + (if z%3=2 ∧ 0<q then 3 else 0)*words n (q-1) ((2*z-1)/3) y := by
    unfold words
    rw [← scale,← TripleAverage.add]
    apply Competition.sumEq
    intro r g
    rw [show n+1-r=n-r+1 by omega,h]
  unfold words at *
  rw [bill,b,Nat.sub_self]
  simp only [atom,run,odds,Nat.zero_le,and_true,Nat.sub_zero,Nat.pow_zero,Nat.mul_one]
  split <;> split <;> omega

theorem bound (L q z N : Nat) :
    bill (words L q z) N ≤ SpineLowMass.mass L q z := by
  have single (z L : Nat) : bill (fun y => if y=z then 2^L else 0) N ≤ 2^L := by
    have h : bill (fun y => bit (y=z)) N ≤ 1 := by
      apply FloorUnion.cover _ (fun _ y => y=z)
      · exact fun y _ e => ⟨0,by decide,e⟩
      · exact fun _ _ _ _ _ _ a b => a.trans b.symm
    have u := Nat.mul_le_mul_left (2^L) h
    rw [Nat.mul_one,← scale] at u
    apply Nat.le_trans _ u
    apply HubVariance.mono
    intro i _
    by_cases p : i=z <;> simp [bit,p]
  induction L generalizing q z with
  | zero =>
    rw [SpineLowMass.mass]
    have e : words 0 q z=fun y => if y=z then 2^0 else 0 := by funext y;simp [words,bill,atom,run,odds]
    rw [e];exact single z 0
  | succ n ih =>
    have f := Nat.add_le_add (single z (n+1)) (ih q (2*z))
    rw [SpineLowMass.mass]
    by_cases p : z%3=2 ∧ 0<q
    · rw [if_pos p]
      apply Nat.le_trans _ (Nat.add_le_add f (Nat.mul_le_mul_left 3 (ih (q-1) ((2*z-1)/3))))
      rw [← scale,← TripleAverage.add,← TripleAverage.add]
      apply HubVariance.mono
      intro i _
      rw [recStep,if_pos p];exact Nat.le_refl _
    · rw [if_neg p,Nat.add_zero]
      apply Nat.le_trans _ f
      rw [← TripleAverage.add]
      apply HubVariance.mono
      intro i _
      rw [recStep,if_neg p,Nat.add_zero];exact Nat.le_refl _
#print axioms bound
end SpineLowWords
