-- Lean 4.30.0-rc2. A shared budget for the real adjacent gaps.
import GuardArmWalk
import IslandDiagonal
namespace GuardArmRange
open CrossScale Clock24 GuardArmWalk GuardRunStack Real AdjacentSmall
noncomputable section

def move (t d h : ℕ) : ℝ := od t d (h+1)-od t d h
theorem unit (t d h : ℕ) : 0≤move t d h ∧ move t d h≤1 := by
  unfold move od
  rw [odds,Nat.cast_add,add_sub_cancel_left]
  exact ⟨by positivity,by exact_mod_cast (show run (2*t+d) (h+1)%2≤1 by omega)⟩

theorem incEq (s : ℝ) (t h : ℕ) :
    inc s t h=move t 0 h-move t 1 h+s*(move t 2 h-move t 1 h) := by
  unfold inc D move;ring

theorem energy (t h : ℕ) :
    (inc 1 t h)^2+(inc (-1) t h)^2 =
      2*((move t 0 h-move t 1 h)^2+(move t 2 h-move t 1 h)^2) := by
  rw [incEq,incEq];ring

theorem square (x y : ℝ) (p : 0≤x ∧ x≤1) (q : 0≤y ∧ y≤1) : (x-y)^2≤1 := by
  nlinarith [mul_nonneg (by linarith : 0≤1-(x-y)) (by linarith : 0≤1+(x-y))]

theorem budget (t h : ℕ) : V 1 t h + V (-1) t h ≤4*h ∧ V (-1) t h≤h ∧
    0≤V 1 t h ∧ 0≤V (-1) t h := by
  induction h with
  | zero => simp [V]
  | succ h ih =>
    simp only [V,Nat.cast_add,Nat.cast_one]
    have a := square _ _ (unit t 0 h) (unit t 1 h)
    have b := square _ _ (unit t 2 h) (unit t 1 h)
    have c := square _ _ (unit t 0 h) (unit t 2 h)
    have e : inc (-1) t h=move t 0 h-move t 2 h := by rw [incEq]; ring
    have g := energy t h
    rw [← e] at c
    refine ⟨by linarith [ih.1], by linarith [ih.2.1],?_,?_⟩ <;>
      exact add_nonneg (by first | exact ih.2.2.1 | exact ih.2.2.2) (sq_nonneg _)

def Safe (a : ℝ) (h t : ℕ) :=
  (((OK 1 a h t ∧ OK 1 (-a) h t) ∧ OK (-1) a h t) ∧ OK (-1) (-a) h t)

theorem transfer (P : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) (a : ℕ → ℝ) :
    ¬Summable (rate (fun h t => P h t ∧ Safe (a h) h t)) := by
  have f := GuardArmWalk.transfer _ d 1 a
  have g := GuardArmWalk.transfer _ f 1 (fun h => -a h)
  have j := GuardArmWalk.transfer _ g (-1) a
  have k := GuardArmWalk.transfer _ j (-1) (fun h => -a h)
  simpa only [Safe,and_assoc] using k

theorem absGap (x n : ℕ) : (gap x n : ℝ)=|(odds x n:ℝ)-odds (x+1) n| := by
  unfold gap
  rcases le_total (odds x n) (odds (x+1) n) with p|p
  · rw [Nat.sub_eq_zero_of_le p,zero_add,Nat.cast_sub p,abs_of_nonpos
      (sub_nonpos.mpr (Nat.cast_le.mpr p))];ring
  rw [Nat.sub_eq_zero_of_le p,add_zero,Nat.cast_sub p,abs_of_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr p))]

def G (h t : ℕ) := gap (2*t) (h+1)+gap (2*t+1) (h+1)

theorem envelope {a : ℝ} {h t : ℕ} (g : Safe a h t) (l : 0≤a) :
    a*(G h t:ℝ) ≤ 2*a+2*log (h+1:ℝ)+2*a^2*h := by
  obtain ⟨⟨⟨p,q⟩,r⟩,s⟩ := g
  have b := budget t h
  have v := mul_le_mul_of_nonneg_left (show V 1 t h≤4*h by linarith [b.1,b.2.2.2]) (sq_nonneg a)
  have w := mul_le_mul_of_nonneg_left b.2.1 (sq_nonneg a)
  unfold OK D at p q r s
  unfold G
  rw [Nat.cast_add,absGap,absGap]
  change a*(|od t 0 h-od t 1 h|+|od t 1 h-od t 2 h|) ≤ _
  rcases le_total (od t 0 h) (od t 1 h) with x|x <;>
    rcases le_total (od t 1 h) (od t 2 h) with y|y <;>
    first | rw [abs_of_nonpos (sub_nonpos.mpr x)] | rw [abs_of_nonneg (sub_nonneg.mpr x)]
  all_goals first | rw [abs_of_nonpos (sub_nonpos.mpr y)] | rw [abs_of_nonneg (sub_nonneg.mpr y)]
  all_goals linarith [mul_nonneg (sq_nonneg a) (Nat.cast_nonneg (α:=ℝ) h)]

def tilt (h : ℕ) := Real.sqrt (log (h+1:ℝ)/(h:ℝ))
def Moderate (h t : ℕ) := (G h t:ℝ)≤2+4*Real.sqrt (h*log (h+1:ℝ))

theorem moderate {h t : ℕ} (g : Safe (tilt h) h t) : Moderate h t := by
  by_cases z : h=0
  · subst h
    have a : gap (2*t) 1=1 := by simp [gap,odds,run]
    have b : gap (2*t+1) 1=1 := by simp [gap,odds,run];omega
    unfold Moderate G;rw [a,b];norm_num
  have u : (0:ℝ)<h := by positivity
  have w : 0<log (h+1:ℝ) := log_pos (by linarith)
  have a : 0<tilt h := by unfold tilt;positivity
  have b : (tilt h)^2*h=log (h+1:ℝ) := by
    unfold tilt;rw [Real.sq_sqrt (by positivity)];field_simp
  have c : tilt h * h=Real.sqrt (h*log (h+1:ℝ)) := by
    rw [eq_comm,Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    rw [mul_pow,← b];ring
  unfold Moderate
  apply le_of_mul_le_mul_left _ a
  rw [← c]
  linarith [envelope g a.le]

theorem band (P : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) :
    ¬Summable (rate (fun h t => P h t ∧ Moderate h t)) := by
  intro q
  apply transfer P d tilt
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ q
  intro h
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold PrimitiveRoots.tally
  apply HubVariance.mono
  intro t _
  by_cases b : P h t ∧ Safe (tilt h) h t
  · simp [WordCover.bit,b.1,b.2,moderate b.2]
  · simp [WordCover.bit,b]

theorem joint (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4))
    (R : ℕ → ℕ) (s : Summable (IslandEscape.activeRate R)) :
    ¬Summable (rate (fun h t =>
      (IslandJoint.joint M Z h t ∧ IslandGap.Wide (R h) h t) ∧ Moderate h t)) :=
  band _ (IslandJoint.wide bad M Z room R s)

#print axioms budget
#print axioms joint
end
end GuardArmRange
