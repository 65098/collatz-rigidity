-- Lean 4.30.0-rc2. Exact reduced recurrence, independently of changes of leader.
import IslandPortRatioSieve
namespace IslandPortRatioReset
open IslandPortRatioReduced IslandPortRatioProduct CrossScale Clock24 OddCharge ChargeLanding
def peak (x t : ℕ) := max (odds x t) (odds (x+1) t)
def remnant (x t L : ℕ) : ℤ :=
  3^(odds (x+1) (t+L)-odds x (t+L))*(loss (run x t) L:ℤ) -
  3^(odds x (t+L)-odds (x+1) (t+L))*(loss (run (x+1) t) L:ℤ)
theorem recurrence (x t L : ℕ) :
    (2:ℤ)^L*diff x (t+L) = 3^(peak x (t+L)-peak x t)*diff x t+remnant x t L := by
  have e (z : ℕ) :
      (2:ℤ)^L*(run z (t+L):ℤ)=loss (run z t) L+3^odds (run z t) L*(run z t:ℤ) := by
    rw [shifted]
    exact_mod_cast (ForkCollision.lossEq (run z t) L).symm
  have f (a b c d : ℕ) :
      (b+d-(a+c))+c=(max (a+c) (b+d)-max a b)+(b-a) := by omega
  have g (a b c d : ℕ) :
      (a+c-(b+d))+d=(max (a+c) (b+d)-max a b)+(a-b) := by omega
  unfold diff peak remnant
  rw [mul_sub,mul_left_comm (2^L:ℤ),mul_left_comm (2^L:ℤ),e,e,splitOdds,splitOdds,
      mul_add,mul_add,← mul_assoc _ _ (run x t:ℤ),← mul_assoc _ _ (run (x+1) t:ℤ),
      ← pow_add,← pow_add,f,g,pow_add,pow_add]
  ring

theorem unitLoss {X L : ℕ} (a : X%2=1) (l : 0 < L) : loss X L%3≠0 := by
  induction L,l using Nat.le_induction with
  | base => rw [exactLoss,run,a];simp [loss,top,base,odds,run]
  | succ j _ ih =>
    rw [exactLoss]
    split
    · exact ih
    have f : ¬3 ∣ (2:ℕ)^j := fun e => (by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow e)
    rw [Nat.dvd_iff_mod_eq_zero] at f
    omega
theorem boundLoss (X L : ℕ) : loss X L+2^L≤3^L := by
  induction L with
  | zero => simp [loss,top,base,odds,run]
  | succ j ih =>
    rw [exactLoss,pow_succ,pow_succ]
    split <;> omega
theorem bound (x t L : ℕ) :
    |remnant x t L| < (3:ℤ)^(gap x (t+L)+L) := by
  have h (z k : ℕ) (p : k≤gap x (t+L)) :
      (3:ℤ)^k*(loss z L:ℤ)<3^(gap x (t+L)+L) := by
    rw [pow_add]
    exact_mod_cast Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<3) p)
      (show loss z L < 3^L by have := boundLoss z L;have := Nat.two_pow_pos L;omega) (by positivity)
  unfold remnant
  have r := h (run x t) _ (Nat.le_add_right (odds (x+1) (t+L)-odds x (t+L)) _)
  have s := h (run (x+1) t) _ (Nat.le_add_left (odds x (t+L)-odds (x+1) (t+L)) _)
  rw [abs_lt]
  constructor <;> linarith [show (0:ℤ)≤3^(odds (x+1) (t+L)-odds x (t+L))*(loss (run x t) L:ℤ) by positivity,
    show (0:ℤ)≤3^(odds x (t+L)-odds (x+1) (t+L))*(loss (run (x+1) t) L:ℤ) by positivity]

theorem reset {x t L r R : ℕ} (a : run x t%2=1) (l : 0 < L) (v : 0 < r)
    (p : (2:ℤ)^r ∣ diff x t) (u : (2:ℤ)^R ∣ diff x (t+L)) (w : r≤L+R)
    (s : 3^(gap x (t+L)+L) ≤ (2:ℕ)^r) :
    odds x (t+L)=odds (x+1) (t+L) ∧
    loss (run x t) L=loss (run (x+1) t) L := by
  have b := (IslandPortRatioOrder.parity
    (dvd_trans (dvd_pow_self _ v.ne') p)).symm.trans a
  have h : (2:ℤ)^r ∣ 2^L*diff x (t+L) := by
    apply dvd_trans (pow_dvd_pow 2 w)
    rw [pow_add];exact mul_dvd_mul_left _ u
  rw [recurrence] at h
  have m := (dvd_add_right (dvd_mul_of_dvd_right p _)).mp h
  have e : remnant x t L=0 := by
    by_contra f
    have q := Int.le_of_dvd (abs_pos.mpr f) (show (2:ℤ)^r ∣ |remnant x t L| by rcases le_total 0 (remnant x t L) with j|j; rwa [abs_of_nonneg j]; rwa [abs_of_nonpos j,dvd_neg])
    exact ((bound x t L).trans_le (by exact_mod_cast s : (3:ℤ)^(gap x (t+L)+L)≤2^r)).not_ge q
  rw [remnant,sub_eq_zero] at e
  have n : 3^(odds (x+1) (t+L)-odds x (t+L))*loss (run x t) L=
      3^(odds x (t+L)-odds (x+1) (t+L))*loss (run (x+1) t) L := by exact_mod_cast e
  rcases lt_trichotomy (odds x (t+L)) (odds (x+1) (t+L)) with j|j|j
  · rw [Nat.sub_eq_zero_of_le j.le,pow_zero,one_mul] at n
    have d : 3∣loss (run (x+1) t) L := n ▸ dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega : odds (x+1) (t+L)-odds x (t+L)≠0)) _
    exact False.elim (unitLoss b l (Nat.dvd_iff_mod_eq_zero.mp d))
  · exact ⟨j,by simpa [j] using n⟩
  rw [Nat.sub_eq_zero_of_le j.le,pow_zero,one_mul] at n
  have d : 3∣loss (run x t) L := n.symm ▸ dvd_mul_of_dvd_left
    (dvd_pow_self _ (by omega : odds x (t+L)-odds (x+1) (t+L)≠0)) _
  exact False.elim (unitLoss a l (Nat.dvd_iff_mod_eq_zero.mp d))

theorem exampleFive : loss 23 5=loss 5 5 ∧ odds 23 5=odds 5 5+1 ∧
    (3:ℤ)*IslandPortRatioReturn.tag 23 5 5=IslandPortRatioReturn.tag 5 23 5 := by decide
#print axioms recurrence
#print axioms reset
#print axioms exampleFive
end IslandPortRatioReset
