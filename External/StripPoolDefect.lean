-- Lean 4.30.0-rc2. Different endpoints pay separate affine defects inside the same interval.
import StripPoolSum
namespace StripPoolDefect
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical

def err (x t : ℕ) : ℝ := 1-3^odds x t*(x:ℝ)/(2^t*(run x t:ℝ))
def bin (n x t : ℕ) := ⌊4*(GuardLinkTopWindow.K n:ℝ)*err x t⌋₊
theorem bound (L : Landing (2^height n) x z t) (h : 0<z) :
    0≤err x t ∧ err x t≤toll x t ∧
    (1-err x t)*(2^t*(run x t:ℝ))=3^odds x t*(x:ℝ) := by
  have pos : 0<run x t := L.1.trans_gt h
  have u : (0:ℝ)<2^t*(run x t:ℝ) := by positivity
  have e : (1-err x t)*(2^t*(run x t:ℝ))=3^odds x t*(x:ℝ) := by
    rw [err,sub_sub_cancel,div_mul_cancel₀ _ u.ne']
  have k : (3:ℝ)^odds x t*(x:ℝ)≤2^t*(run x t:ℝ) := by
    exact_mod_cast (show 3^odds x t*x≤2^t*run x t from OddCharge.ordered x t)
  refine ⟨?_,?_,e⟩
  · apply le_of_mul_le_mul_right _ u;linarith only [e,k]
  apply le_of_mul_le_mul_right _ u;linarith only [e,affine x t]

theorem algebra {k A B d e : ℝ} (b : 0≤B) (h : 2*d≤1) (u : 0≤e)
    (v : 4*k*d≤4*k*e+1)
    (w : 4*k*(1-d)*A≤(4*k+1)*(1-e)*B) : k*A≤(k+1)*B := by
  apply le_of_mul_le_mul_left _ (by linarith only [h] : 0<4*(1-d))
  linarith only [w,mul_le_mul_of_nonneg_right h b,mul_nonneg u b,mul_le_mul_of_nonneg_right v b]

theorem side (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (X : 0<z) (Y : 0<v) (d : 2*err x t≤1) (w : bin n x t=bin n y u)
    (h : shiftedClose n x y p q l m) :
    GuardLinkTopWindow.K n*(3^(p+odds y u)*(2^(t+l)*z)) ≤
      (GuardLinkTopWindow.K n+1)*(3^(q+odds x t)*(2^(u+m)*v)) := by
  obtain ⟨a,_,b⟩ := bound L X
  obtain ⟨c,_,e⟩ := bound R Y
  have k : 4*(GuardLinkTopWindow.K n:ℝ)*err x t≤4*(GuardLinkTopWindow.K n:ℝ)*err y u+1 := by
    have s := Nat.lt_floor_add_one (4*(GuardLinkTopWindow.K n:ℝ)*err x t)
    unfold bin at w
    rw [w] at s
    exact s.le.trans (add_le_add_left (Nat.floor_le (by positivity)) _)
  have g : 4*(GuardLinkTopWindow.K n:ℝ)*(3^p*(2^l*(x:ℝ))) ≤
      (4*(GuardLinkTopWindow.K n:ℝ)+1)*(3^q*(2^m*(y:ℝ))) := by exact_mod_cast h.1
  rw [L.1] at b
  rw [R.1] at e
  have r : (GuardLinkTopWindow.K n:ℝ)*(3^(p+odds y u)*(2^(t+l)*(z:ℝ))) ≤
      ((GuardLinkTopWindow.K n:ℝ)+1)*(3^(q+odds x t)*(2^(u+m)*(v:ℝ))) := by
    apply algebra (by positivity) d c k
    rw [pow_add 3 p,pow_add 3 q,pow_add 2 t,pow_add 2 u]
    let K0 := (GuardLinkTopWindow.K n:ℝ)
    linarith only [mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ)≤3^odds x t*3^odds y u),
      congrArg (fun w => 4*K0*3^p*3^odds y u*2^l*w) b,
      congrArg (fun w => (4*K0+1)*3^q*3^odds x t*2^m*w) e]
  exact_mod_cast r

theorem separated (S : Shield n z v)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (X : 0<z) (Y : 0<v) (a0 : p+odds y u ≤ q+odds x t+depth n)
    (b0 : q+odds x t ≤ p+odds y u+depth n)
    (d : 2*err x t≤1) (e : 2*err y u≤1) (h : shiftedClose n x y p q l m) :
    bin n x t≠bin n y u := by
  intro w
  have g := side L R X Y d w h
  have h' : shiftedClose n y x q p m l := ⟨h.2,h.1⟩
  have k := side R L Y X e w.symm h'
  let d := min (p+odds y u) (q+odds x t)
  have c : Landing (2^height n) z z 0 := ⟨rfl,L.2.1,by intro i h;omega⟩
  have b : Landing (2^height n) v v 0 := ⟨rfl,R.2.1,by intro i h;omega⟩
  apply S.2 z 0 v 0 c b (Nat.zero_le _) (Nat.zero_le _)
    (p+odds y u-d) (by unfold d;omega) (q+odds x t-d) (by unfold d;omega) (t+l) (u+m)
  apply StripPoolScale.cancel (by positivity : 0<3^d)
  rw [←mul_assoc,←mul_assoc (3^d) (3^(q+odds x t-d)),←pow_add,←pow_add,
    Nat.add_sub_of_le (min_le_left ..),Nat.add_sub_of_le (min_le_right ..)]
  exact ⟨g,k⟩


#print axioms bound
#print axioms separated
end
end StripPoolDefect
