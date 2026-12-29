-- Lean 4.30-rc2. Same-shell triple and upper-bound criterion.
import GuardRunPrefix
namespace GuardRunTriple
open GateTest OrbitBirth GuardRunBoundary GuardRunStack GuardRunEscape GuardRunPrefix
open PrimitiveRoots CrossScale

def Hard (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h t : ℕ) :=
  (((keep M Z h t ∧ Strong h t) ∧ Dense h 0 t) ∧ Dense h 1 t) ∧ Dense h 2 t

noncomputable def count (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h : ℕ) :=
  tally (Hard M Z h) (2*2^h)

theorem series (bad : ∃ x, 0<x ∧ ¬Converges x) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (room : ∀ h, M h≤2^(h/4)) : ¬Summable (rate (Hard M Z)) := by
  have a : ¬Summable (rate (keep M Z)) := GuardRunIsland.deep bad M Z room
  have b := GuardRunStack.transfer _ (fun _ _ p => p.1.1.1.1) a
  have c := GuardRunPrefix.transfer _ (fun _ _ p => p.1.1.1.1.1) b 0
  have d := GuardRunPrefix.transfer _ (fun _ _ p => p.1.1.1.1.1.1) c 1
  exact GuardRunPrefix.transfer _ (fun _ _ p => p.1.1.1.1.1.1.1) d 2

theorem peaks (bad : ∃ x, 0<x ∧ ¬Converges x) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (room : ∀ h, M h≤2^(h/4)) (C H : ℕ) :
    ∃ h≥H, C*2^h<h^2*count M Z h := by
  have s := (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left (C:ℝ)
  by_contra! no
  apply series bad M Z room
  apply (summable_nat_add_iff (H+1)).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold rate;positivity) _ ((summable_nat_add_iff (H+1)).mpr s)
  intro i
  let h := i+(H+1)
  change (count M Z h:ℝ)/2^h≤(C:ℝ)*(1/(h:ℝ)^2)
  have p : 0<h := by unfold h;omega
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (count M Z h:ℝ)]
  exact_mod_cast no h (by unfold h;omega)

theorem atOne {M Z h t d i r} (w : Hard M Z h t) (u : d≤2)
    (p : Path r (2*t+d) 1 i) :
    h+1≤ i ∧ cut h < (h+1)/2+4*r := by
  have a : 2^h≤t := w.1.1.1.1.1.1.1.1
  have l : h+1≤ i := by
    have g := OddCharge.ordered (2*t+d) i
    unfold OddCharge.base OddCharge.top at g
    rw [GuardRunBoundary.sound p,mul_one] at g
    have s := Nat.le_mul_of_pos_left (2*t+d) (Nat.pow_pos (by decide : 0<3) (n:=Clock24.odds (2*t+d) i))
    by_contra! b
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤h)
    have := Nat.two_pow_pos h
    omega
  have g : Dense h d t := by
    rcases (by omega : d=0 ∨ d=1 ∨ d=2) with e|e|e <;> subst d
    · exact w.1.1.2
    · exact w.1.2
    · exact w.2
  exact ⟨l,g _ _ _ l p⟩

theorem finish (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4))
    (C H : ℕ) (bound : ∀ h≥H, h^2*count M Z h≤C*2^h) :
    ∀ x, 0<x → Converges x := by
  intro x l
  by_contra e
  obtain ⟨h,a,g⟩ := peaks ⟨x,l,e⟩ M Z room C H
  exact Nat.not_lt_of_ge (bound h a) g

#print axioms atOne
#print axioms peaks
#print axioms finish
end GuardRunTriple
