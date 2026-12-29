-- Lean 4.30.0-rc2. Arithmetic model only, not a Collatz source.
import IslandPortRatioDegreeSlack
namespace IslandPortRatioJumpModel
open GuardLinkJump GuardLinkJumpSafe GuardLinkJumpBox ForestGateFamily ForestPoolPairs
open IslandPortRatioPoolWord StripTriStamp StripPreSpan IslandPortRatioAnchorSelect
noncomputable section
variable {n O T w d R k : ℕ} {P : Pair n}
def center (n O T w : ℕ) : ℤ := (2:ℤ)^(T+w)*tol n/3^O
def step (P : Pair n) (O T w : ℕ) (i : Arm n) : ℤ :=
  weight P O T w i * tol n
def model (P : Pair n) (O T w : ℕ) (i : Arm n) (x : ℤ) : Slot :=
  { slot P 0 0 i.1 i.2 with Y := step P O T w i*x }

theorem cross {i : Arm n} (h : Box P O T w i) {x : ℤ} (u : 0<x) :
    up (model P O T w i x) ((center n O T w+1)*x) ((center n O T w-1)*x) := by
  let S := slot P 0 0 i.1 i.2
  have a := (factor h 0 0).2.2
  have r : 0<(3:ℤ)^O := by positivity
  have v := (Int.ediv_mul_le ((2:ℤ)^(T+w)*tol n) r.ne')
  have b := (Int.ediv_lt_iff_lt_mul r).mp
    (lt_add_one ((2:ℤ)^(T+w)*tol n/3^O))
  change center n O T w*3^O≤_ at v
  change _ < (center n O T w+1)*3^O at b
  have e : S.A*(center n O T w-1)<S.M*step P O T w i ∧
      S.M*step P O T w i≤S.A*(center n O T w+1) := by
    change weight P O T w i * 3^O*S.M=S.A*2^(T+w) at a
    unfold step
    constructor
    · apply lt_of_mul_lt_mul_right _ r.le
      linarith only [mul_le_mul_of_nonneg_left v S.ha.le,mul_pos S.ha r,
        congrArg (fun z => z*(tol n:ℤ)) a]
    apply le_of_mul_le_mul_right _ r
    linarith only [mul_lt_mul_of_pos_left b S.ha,congrArg (fun z => z*(tol n:ℤ)) a]
  exact ⟨by simpa only [mul_assoc] using mul_lt_mul_of_pos_right e.1 u,
    by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right e.2 u.le⟩
theorem realize (a : 2^128≤n) (p : real P)
    (hd : R+d+2≤cut n) (hk : R+3*w+g n≤height n-k)
    {i : Arm n} (h : Box P O T w i) {x : ℤ} (u : 0<x) (v : x≤2^R) :
    let s := model P O T w i x
    let l := (center n O T w+1)*x
    let r := (center n O T w-1)*x
    up s l r ∧ tight s l r (2^d) (radix n) ∧ (tol n:ℤ)≤s.Y ∧ s.Y≤2^(height n-k) := by
  have G : (radix n:ℤ) ∣ (tol n:ℤ) := by
    have e := IslandPortRatioPoolRange.slack a
    unfold radix tol
    push_cast
    exact pow_dvd_pow _ (by omega)
  have ok : GuardDualTable.Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  have Z := slopeLift (L:=0) a p (fun j => by have := (ok.2 j).1.1;omega) i.1 i.2
  let S := slot P 0 0 i.1 i.2
  change S.A*2^(cut n+0)≤S.M at Z
  have z : 2^d*(2*x)<(2:ℤ)^(cut n+0) := by
    have l := pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (show d+(1+R)<cut n+0 by omega)
    rw [pow_add,pow_add,pow_one] at l
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by omega : 2*x≤2*2^R) (by positivity)) l
  have W := factor h 0 0
  refine ⟨cross h u,⟨?_,dvd_mul_of_dvd_left (dvd_mul_of_dvd_right G _) _⟩,?_,?_⟩
  · change 2^d*|S.A*(_-_)|<S.M
    rw [show (center n O T w+1)*x-(center n O T w-1)*x=2*x by ring,
      abs_of_pos (mul_pos S.ha (by positivity))]
    exact (by linarith only [mul_lt_mul_of_pos_left z S.ha,Z])
  · have A : (1:ℤ)≤weight P O T w i := W.1
    change _≤weight P O T w i * (tol n:ℤ) * x
    exact (le_mul_of_one_le_left (Int.natCast_nonneg _) A).trans
      (le_mul_of_one_le_right (mul_nonneg W.1.le (Int.natCast_nonneg _)) u)
  change weight P O T w i*(tol n:ℤ)*x≤_
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right W.2.1 (Int.natCast_nonneg (tol n)))
    v u.le (by positivity))
  unfold tol
  push_cast
  rw [←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)
#print axioms realize
end
end IslandPortRatioJumpModel
