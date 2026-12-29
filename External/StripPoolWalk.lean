-- Lean 4.30.0-rc2. The endpoints need not lie in a common clock box.
import StripPoolToll
namespace StripPoolWalk
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
noncomputable section
variable {n a y O T w H : ℕ} {f : ℕ → Sample n} {U W : Finset ℕ} {r : ℕ → MapRow}
open GuardLinkJumpSafe GuardLinkJump StripTriStamp StripPoolDegree
variable {i j z : Arm n} {x : ℕ}
def Link (P : Pair n) (i j : Arm n) :=
  ∃ O T w, 3*w ≤ precision n ∧ Box P O T w i ∧ Box P O T w j
inductive Path (f : ℕ → Sample n) (a : ℕ) (r : ℕ → MapRow) (x y : ℕ) (i : Arm n) : Arm n → Prop
  | start : Changes f a r x y i → Path f a r x y i i
  | step {j k} : Path f a r x y i j → Link (F f a) j k →
      Changes f a r x y k → Path f a r x y i k
def Y (P : Pair n) (x y : ℕ) (i : Arm n) := (slot P x y i.1 i.2).Y
def Match (P : Pair n) (x y : ℕ) (i j : Arm n) :=
  (3:ℤ)^oddN P i*2^timeN P j*Y P x y j = (3:ℤ)^oddN P j*2^timeN P i*Y P x y i

theorem localMatch {P : Pair n} (h : Box P O T w i) (g : Box P O T w j)
    (e : weight P O T w i*Y P x y j = weight P O T w j*Y P x y i) :
    Match P x y i j := by
  have u : (3:ℤ)^O*2^timeN P i * weight P O T w i = 3^oddN P i*2^(T+w) := by
    unfold weight
    rw [mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2.2.2]
  have v : (3:ℤ)^O*2^timeN P j * weight P O T w j = 3^oddN P j*2^(T+w) := by
    unfold weight
    rw [mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le g.1,Nat.add_sub_of_le g.2.2.2]
  unfold Match
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^(T+w)≠0)
  linear_combination
    -(2:ℤ)^timeN P j*Y P x y j*u + (2:ℤ)^timeN P i*Y P x y i*v +
    (3:ℤ)^O*2^timeN P i*2^timeN P j*e

theorem extend {P : Pair n} (p : Match P x y i j) (q : Match P x y j z) :
    Match P x y i z := by
  unfold Match at *
  apply mul_left_cancel₀ (by positivity : (3:ℤ)^oddN P j*2^timeN P j≠0)
  linear_combination
    (3:ℤ)^oddN P z*2^timeN P j*p + (3:ℤ)^oddN P i*2^timeN P j*q

theorem far (d : StripPoolMap.Pairwise f a (r x) (r y))
    (c : Path f a r x y i j) :
    Changes f a r x y j ∧ Match (F f a) (r x).first (r y).first i j := by
  induction c with
  | start h => exact ⟨h,rfl⟩
  | step _ l b ih =>
    obtain ⟨O,T,w,u,h,g⟩ := l
    exact ⟨b,extend ih.2 (localMatch h g ((StripPoolDiv.test d.2.2.1 u h g ih.1).mp b))⟩
theorem multiple (p : real (F f a)) (e : ∀ x∈W,DataAt f a U x (r x))
    (d : StripPoolMap.Pairwise f a (r x) (r y)) (u : x∈W) (v : y∈W)
    (b : Path f a r x y i j) (c : Path f a r x y i z) :
    (fee (F f a) i j z:ℤ) ∣ (coord f a r i x:ℤ)-coord f a r i y := by
  have r0 {P : Pair n} {x y : ℕ} (p : real P) (s : x∈rows P) (t : y∈rows P) (z : Arm n) :
      (radix n:ℤ) ∣ Y P x y z := by
    have H := congrArg Prod.snd ((info p t z.1).2.trans (info p s z.1).2.symm)
    have q : Nat.ModEq (radix n) (value P z.1 z.2 y) (value P z.1 z.2 x) := by
      rcases z with ⟨v,b0⟩
      cases b0
      · exact congrArg (fun v : Tag => v.2.2.1) H
      exact congrArg (fun v : Tag => v.2.2.2) H
    exact Nat.modEq_iff_dvd.mp q
  have q := r0 p (e x u).2.2.1.1 (e y v).2.2.1.1
  have R : 0<radix n := Nat.two_pow_pos _
  have L := ForestJumpDiv.two R (q i) (q j) (far d b).2
  have M := ForestJumpDiv.three R (q i) (q z) (far d c).2
  unfold fee
  push_cast
  exact ForestJumpDiv.combine R L M
#print axioms localMatch
#print axioms extend
#print axioms far
#print axioms multiple
end
end StripPoolWalk
