import StripRelayBlock
import StripRelayCode
-- Lean 4.30.0-rc2. Uses the real first-landing screen of IslandPortRatioRelayMask.
namespace StripRelayDrop
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioFutureTail
open Clock24 CrossScale GateTest FloorVisits Finset StripNearTest Classical GuardClockTail
noncomputable section
variable {n z b t k i m r : ℕ}

open StripRelayClock StripRelayBlock
def Range (n r : ℕ) := height n/80≤r ∧ r≤78*height n/100

theorem rate (a : 2^128≤n) (g : Ready n z) (s : Range n r) :
    1000*odds (run z (height n)) r≤501*r := by
  have d := tiny a
  have p := positive n
  unfold Range at s
  have e : Space n (height n) r := by unfold Space;omega
  obtain ⟨i,l,t⟩ := StripRelayLocal.error g.1 g.2.2 (by omega : height n≤5*height n) (high a g e)
  have u : 4000000*Real.log (level n)≤r := by
    have b : 8000*(width n:ℝ)≤r := by exact_mod_cast (by omega : 8000*width n≤r)
    have := size n
    have h : (0:ℝ)≤width n := by positivity
    linarith only [this,b,h]
  have w (j : ℕ) (k : j≤2*r) : radius j (level n)≤(r:ℝ)/1000 := by
    have q : (j:ℝ)≤2*r := by exact_mod_cast k
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_left q (Nat.cast_nonneg r)]⟩
  have v := (le_abs_self _).trans (t.trans (add_le_add (w _ (by omega)) (w _ (by omega))))
  unfold dev at v
  exact_mod_cast (show 1000*(odds (run z (height n)) r:ℝ)≤501*r by linarith only [v])

theorem drop (a : 2^128≤n) (g : Ready n z) (s : Range n r) :
    run z (height n+r)≤2^(793*height n/1000-r/5) := by
  have v := rate a g s
  have h := IslandPortRatioFutureDrop.drop a g.2.1 (mem_Ioc.mp g.1).2
  let x := run z (height n)
  let k := odds x r/41+1
  have w : 3^odds x r≤2^(65*k) := by
    apply (Nat.pow_le_pow_right (by decide : 0<3) (show odds x r≤41*k by unfold k;omega)).trans
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 3^41≤2^65) _
  rw [shifted]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
  apply (Nat.le_add_right _ _).trans (IslandPortRatioFutureDrop.affine x r |>.trans _)
  apply (Nat.mul_le_mul w (Nat.add_le_add h (Nat.pow_le_pow_right (by decide : 0<2)
    (show r≤793*height n/1000 by unfold Range at s;omega)) )).trans
  rw [←two_mul,←pow_succ',←pow_add,←pow_add]
  have := tiny a
  have := positive n
  apply Nat.pow_le_pow_right (by decide)
  unfold k x
  unfold Range at s
  omega
#print axioms drop
end
end StripRelayDrop
