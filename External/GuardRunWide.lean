-- Lean 4.30-rc2. External/IslandEscape and GuardRunTriple.
import IslandEscape
import GuardRunTriple
namespace GuardRunWide
open GateTest GuardRunPrefix GuardRunStack PrimitiveRoots

def extra (P : ℕ → ℕ → Prop) (h t : ℕ) :=
  (((P h t ∧ Strong h t) ∧ Dense h 0 t) ∧ Dense h 1 t) ∧ Dense h 2 t

theorem transfer (P : ℕ → ℕ → Prop) (p : ∀ h t, P h t → 2^h≤t)
    (a : ¬Summable (rate P)) : ¬Summable (rate (extra P)) := by
  have b := GuardRunStack.transfer P p a
  have c := GuardRunPrefix.transfer _ (fun h t u => p h t u.1) b 0
  have d := GuardRunPrefix.transfer _ (fun h t u => p h t u.1.1) c 1
  exact GuardRunPrefix.transfer _ (fun h t u => p h t u.1.1.1) d 2

def Both (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (R : ℕ → ℕ) :=
  extra (fun h t => IslandEscape.safe M Z h t ∧ IslandGap.Wide (R h) h t)

theorem series (bad : ∃ x, 0<x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4))
    (R : ℕ → ℕ) (s : Summable (IslandEscape.activeRate R)) :
    ¬Summable (rate (Both M Z R)) :=
  transfer _ (fun _ _ u => u.1.1.1.1.1) (IslandEscape.deep bad M Z room R s)

theorem finish (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4))
    (R : ℕ → ℕ) (s : Summable (IslandEscape.activeRate R))
    (C H : ℕ) (upper : ∀ h≥H, h^2*tally (Both M Z R h) (2*2^h)≤C*2^h) :
    ∀ x, 0<x → Converges x := by
  intro x l
  by_contra e
  apply series ⟨x,l,e⟩ M Z room R s
  have a := (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left (C:ℝ)
  apply (summable_nat_add_iff (H+1)).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold rate;positivity) _ ((summable_nat_add_iff (H+1)).mpr a)
  intro i
  let h := i+(H+1)
  change (tally (Both M Z R h) (2*2^h):ℝ)/2^h≤(C:ℝ)*(1/(h:ℝ)^2)
  have p : 0<h := by unfold h;omega
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (tally (Both M Z R h) (2*2^h):ℝ)]
  exact_mod_cast upper h (by unfold h;omega)

#print axioms transfer
#print axioms finish
end GuardRunWide
