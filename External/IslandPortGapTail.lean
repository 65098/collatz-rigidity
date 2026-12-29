-- Lean 4.30.0-rc2. General initial state version of ActiveWalk.Sharp.atSquare.
import ActiveSharpTail
import StripWeighted
import ForestLow
namespace ActiveWalk.Sharp.IslandPortGapTail

noncomputable section

def mult (b : Budget) : ℝ := 14*(50+(b.B+100)*29)
theorem positive (b : Budget) : 0≤mult b := by unfold mult;linarith [b.pos]

theorem start (b : Budget) (H : ℕ) (p : 1≤H) (s : S) :
    liftCost b H s ≤ (50*psi s+(b.B+100)*28*height b s)*(H:ℝ) := by
  have c := capCharge b H s
  have e : 1≤(H:ℝ) := by exact_mod_cast p
  have w : ActiveWalk.Sharp.cost H ≤ 28*(H:ℝ) := by
    have t := (capCost H).2
    unfold width at t;linarith
  have q : ((min s.1 H:ℕ):ℝ) ≤ level s := by unfold level;exact_mod_cast min_le_left _ _
  have t := mul_le_mul_of_nonneg_right w (add_nonneg (b.free s) (Nat.cast_nonneg (min s.1 H)))
  have f := mul_le_mul_of_nonneg_left q (show (0:ℝ)≤28*H by positivity)
  have z : charge b H s≤28*height b s*H := by unfold height;linarith only [c,t,f]
  unfold liftCost
  linarith only [mul_le_mul_of_nonneg_left z (show 0≤b.B+100 by linarith [b.pos]),
    mul_le_mul_of_nonneg_right e (ampPos s)]

theorem atSquare (b : Budget) (k H : ℕ) (p : 1≤H) (u : S) :
    (H:ℝ)*tree (charge b k) (H^2) u ≤ (14*(50*psi u+(b.B+100)*29*height b u))*width k^2 := by
  let a := 14*width k^2
  have ap : 0≤a := by unfold a width;positivity
  let g (s : S) := a*H*liftCost b H s
  let z (s : S) := a*(b.B+100)*height b s
  have g0 (s) : 0≤g s := mul_nonneg (mul_nonneg ap (by positivity)) (liftFree _ _ _)
  have hf (s) : mean (charge b k) s ≤ charge b k s := by
    have e : 0≤flag k s := by unfold flag;split <;> norm_num
    linarith [(fee b k s).2]
  have hz (s) : mean z s≤z s := by
    have e := mul_le_mul_of_nonneg_left (stable b s)
      (mul_nonneg ap (show 0≤b.B+100 by linarith [b.pos]))
    unfold mean at *;unfold z;linarith only [e]
  have link (s) : (H:ℝ)*charge b k s ≤ g s-mean g s+z s := by
    have j := mul_le_mul_of_nonneg_left (bridge b H s) ap
    have l := mul_le_mul_of_nonneg_left (chargeMax b k s) (show 0≤(H:ℝ) by positivity)
    unfold mean at *
    unfold g z
    change (H:ℝ)*charge b k s ≤ (H:ℝ)*(a*_) at l
    linarith only [j,l]
  have w := trade (by positivity) g0 hf hz link (H^2) u
  push_cast at w
  have m := mul_le_mul_of_nonneg_left (start b H p u) (mul_nonneg ap (show 0≤(H:ℝ) by positivity))
  have h : 0<(H:ℝ) := by exact_mod_cast p
  apply le_of_mul_le_mul_left _ (pow_pos h 2)
  unfold g z at w
  unfold a at w m
  linarith only [w,m]


theorem tail (b : Budget) {s : S} (q : psi s ≤ 1) (k H n : ℕ) (p : 1≤H) :
    (H:ℝ)*(∑ i ∈ Finset.range n, tree (flag k) (H^2+i) s) ≤
      mult b*(1+b.B)*(1+level s)*width k^2 := by
  apply le_trans (mul_le_mul_of_nonneg_left (delay b k n _ s) (Nat.cast_nonneg _))
  apply (atSquare b k H p s).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have l : 0≤level s := Nat.cast_nonneg _
  have bp : 0≤b.B := by linarith [b.pos]
  have v : live s≤1 := by unfold live;split <;> norm_num
  have g : height b s≤(1+b.B)*(1+level s) := by
    unfold height;linarith [b.capOne s,mul_le_mul_of_nonneg_left v bp,mul_nonneg bp l]
  unfold mult
  linarith only [mul_le_mul_of_nonneg_left g (by linarith : 0≤b.B+100),
    q,bp,l,mul_nonneg bp l]
#print axioms tail
end
end ActiveWalk.Sharp.IslandPortGapTail
