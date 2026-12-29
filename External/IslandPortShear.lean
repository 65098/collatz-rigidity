-- Lean 4.30.0-rc2. Charges the transverse intercept against longitudinal freedom.
import IslandPortFees
namespace IslandPortShear
open IslandPortAverage IslandPortMean IslandPortPhase CrossScale Clock24
noncomputable section
def skew (x D i j : ℕ) := err (x+1) D j - err x D i
def weight (x D i j : ℕ) := err (x+1) D j + err x D i

theorem sync {x X D i j : ℕ} (e : odds x i=odds X i) (f : odds (x+1) j=odds (X+1) j)
    (l : (run (X+1) j:ℝ)-run (x+1) j =
      factor D x i j*((run X i:ℝ)-run x i)) :
    skew x D i j=skew X D i j := by
  have a := intercept x D i j
  have b := intercept X D i j
  have c : scale D x i=scale D X i := by unfold scale;rw [e]
  have d : scale D (x+1) j=scale D (X+1) j := by unfold scale;rw [f]
  have g : factor D x i j=factor D X i j := by unfold factor;rw [c,d]
  rw [← g,← d] at b
  apply mul_left_cancel₀ (show scale D (x+1) j≠0 by unfold scale;positivity)
  unfold skew
  linarith

theorem shear {x X D i j : ℕ} (e : odds x i=odds X i)
    (s : skew x D i j=skew X D i j) :
    2*(((run X i:ℝ)-run x i)/scale D x i-((X:ℝ)-x)/2^D) =
      weight X D i j-weight x D i j := by
  have c : scale D x i=scale D X i := by unfold scale;rw [e]
  rw [basic X D i,basic x D i,← c,← mul_sub,mul_div_cancel_left₀ _ (by unfold scale;positivity)]
  unfold weight
  unfold skew at s
  rw [sub_div];linarith

theorem lower (x D i j : ℕ) : |skew x D i j|≤weight x D i j := by
  unfold skew weight
  rw [abs_le]
  constructor <;> linarith [IslandPortAverage.pos x D i,IslandPortAverage.pos (x+1) D j]

theorem bound {x X D i j : ℕ} {W : ℝ} (e : odds x i=odds X i)
    (s : skew x D i j=skew X D i j)
    (a : weight x D i j≤W) (b : weight X D i j≤W) :
    2*|((run X i:ℝ)-run x i)/scale D x i-((X:ℝ)-x)/2^D|+
      |skew x D i j|≤W := by
  have w := lower X D i j
  rw [← s] at w
  rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),shear e s,← le_sub_iff_add_le,abs_le]
  constructor <;> linarith [lower x D i j]

theorem toll {x X D i j : ℕ} (e : odds x i=odds X i)
    (s : skew x D i j=skew X D i j) :
    2*|((run X i:ℝ)-run x i)/scale D x i-((X:ℝ)-x)/2^D|+
      2*|skew x D i j|≤weight x D i j+weight X D i j := by
  have w := lower X D i j
  rw [← s] at w
  rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    shear e s,← le_sub_iff_add_le,abs_le]
  constructor <;> linarith [lower x D i j]

theorem exact {x X D i j : ℕ} (e : odds x i=odds X i) (f : odds (x+1) j=odds (X+1) j)
    (l : (run (X+1) j:ℝ)-run (x+1) j =
      factor D x i j*((run X i:ℝ)-run x i)) (a : Good x D i j) (b : Good X D i j) :
    2*|((run X i:ℝ)-run x i)/scale D x i-((X:ℝ)-x)/2^D|+
      |skew x D i j|≤384 := by
  apply bound e (sync e f l)
  · unfold weight;rw [add_comm];exact a
  unfold weight;rw [add_comm];exact b
#print axioms exact
#print axioms toll
end
end IslandPortShear
