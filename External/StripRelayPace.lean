import StripRelayBlock
import ForestReverseRelay
import ForestReversePrice
set_option exponentiation.threshold 720
set_option maxRecDepth 800
set_option maxHeartbeats 600000
-- Lean 4.30.0-rc2. Uses the real first-landing screen of IslandPortRatioRelayMask.
namespace StripRelayPace
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioFutureTail
open Clock24 CrossScale GateTest FloorVisits Finset StripNearTest Classical GuardClockTail
noncomputable section
variable {n z b t k i m r : ℕ}

open IslandPortRatioRelayDrop IslandPortRatioFutureScale

def step (n : ℕ) := 5000000000*((level n).log2+1)
def gain (n : ℕ) := 1037500000*((level n).log2+1)
def loss (n : ℕ) := 1037700000*((level n).log2+1)
theorem sizes (n : ℕ) :
    5000000000≤step n ∧ stop n≤step n ∧ 400*gain n=83*step n ∧ 100000*loss n=20754*step n := by
  unfold step stop gain loss;omega

theorem small (a : 2^128≤n) : 1000000000*step n ≤ height n := by
  have h := ForestReversePrice.cap a
  have k : 1000000000*(5000000000*(10*E n+8))≤height n := by
    unfold E height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have s : 100000000≤n := by omega
    clear a h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le s
    ring_nf;omega
  have h0 : step n=10000*stop n := by unfold step stop;ring
  omega

theorem rate (q : clean n b z) (p : step n≤b) (l : t≤step n) :
    100000*odds z t≤50001*step n ∧ 50000*t≤100000*odds z t+step n := by
  have v : 5000000000*Real.log (level n)≤step n := by
    have e := StripRelayClock.size n
    unfold StripRelayClock.width at e
    unfold step
    push_cast at e ⊢
    linarith only [e]
  have y : radius t (level n)≤(step n:ℝ)/50000 := by
    have u : (t:ℝ)≤step n := by exact_mod_cast l
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (step n))]⟩
  have f := abs_le.mp ((q t (l.trans p)).trans y)
  unfold dev at f
  have : (t:ℝ)≤step n := by exact_mod_cast l
  exact_mod_cast (show 100000*(odds z t:ℝ)≤50001*step n ∧
    50000*(t:ℝ)≤100000*odds z t+step n by constructor <;> linarith)

theorem project {d a : ℕ} (p : d≤b) (h0 : 5000000000≤d) (h1 : 400*a=83*d)
    (u : z≤2^b) (h : 100000*odds z d≤50001*d) : run z d≤2^(b-a) := by
  let k := odds z d/306+1
  have g : 3^odds z d≤2^(485*k) := by
    apply (Nat.pow_le_pow_right (by decide : 0<3) (show odds z d≤306*k by unfold k;exact (Nat.lt_mul_div_succ _ (by decide : 0<306)).le)).trans
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 3^306≤2^485) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply (Nat.le_add_right _ _).trans (IslandPortRatioFutureDrop.affine z d |>.trans _)
  apply (Nat.mul_le_mul g (Nat.add_le_add u (Nat.pow_le_pow_right (by decide : 0<2) p))).trans
  rw [←two_mul,←pow_succ',←pow_add,←pow_add]
  have h2 := Nat.div_mul_le_self (odds z d) 306
  have h3 : b-a+a=b := Nat.sub_add_cancel (by omega)
  apply Nat.pow_le_pow_right (by decide)
  unfold k
  linarith only [h0,h1,h2,h3,h]

theorem protect {d a' : ℕ} (p : d≤b) (h0 : 5000000000≤d) (h1 : 100000*a'=20754*d)
    (u : 2^(b-1)≤z) (l : t≤d) (o : 50000*t≤100000*odds z t+d) :
    2^(b-a')<run z t := by
  by_contra! h
  have v : 2^(569*(odds z t/359))≤3^odds z t := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^569≤3^359) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le ..)
  have c := (Nat.mul_le_mul v u).trans ((OddCharge.ordered z t).trans (Nat.mul_le_mul_left _ h))
  rw [←pow_add,←pow_add] at c
  have a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp c
  have h2 := Nat.mod_add_div (odds z t) 359
  have h3 := Nat.mod_lt (odds z t) (by decide : 0<359)
  have h4 : b-a'+a'=b := Nat.sub_add_cancel (by omega)
  have h5 : b-1+1=b := Nat.sub_add_cancel (by omega)
  linarith only [a,o,l,h0,h1,h2,h3,h4,h5]
theorem drop (q : clean n b z) (p : step n≤b) (u : z≤2^b) :
    run z (step n)≤2^(b-gain n) :=
  project p (sizes n).1 (sizes n).2.2.1 u (rate q p le_rfl).1

theorem floor (q : clean n b z) (p : step n≤b) (u : 2^(b-1)≤z) (l : t≤step n) :
    2^(b-loss n)<run z t :=
  protect p (sizes n).1 (sizes n).2.2.2 u l (rate q p l).2
#print axioms small
#print axioms drop
#print axioms floor
end
end StripRelayPace
