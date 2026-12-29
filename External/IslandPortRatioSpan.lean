-- Lean 4.30.0-rc2. Exact cancellation imposes a second bound at the START.
import IslandPortRatioReset
namespace IslandPortRatioSpan
open IslandPortRatioReduced IslandPortRatioReset IslandPortAverage
open CrossScale Clock24 GateTest IslandRestart OddCharge ChargeLanding

theorem sandwich {X L : ℕ} (a : X%2=1) (l : 0 < L) :
    3^odds X L ≤ 3*loss X L ∧ 3*loss X L < 3^odds X L*2^L := by
  induction L,l using Nat.le_induction with
  | base =>
    rw [exactLoss,run,a,odds,run,a]
    simp [loss,top,base,odds,run]
  | succ j v ih =>
    rw [exactLoss,odds,pow_succ,← mul_assoc]
    split
    next e => rw [e,add_zero];omega
    next e =>
      rw [show run X j%2=1 by omega,pow_succ]
      have k : 1≤odds X j := by have t := IslandPortRatioProduct.mono (x:=X) (show 1≤j by omega);rw [odds,run,a] at t;omega
      have b := Nat.mul_le_mul_right (2^j) (Nat.pow_le_pow_right (by decide : 0<3) k)
      rw [pow_one] at b
      rw [mul_right_comm (3^_) 3]
      omega

theorem ratio {X Y L q : ℕ} (a : X%2=1) (b : Y%2=1) (l : 0 < L)
    (p : loss X L=loss Y L) (e : odds X L=odds Y L+q) : 3^q<2^L := by
  have u := (sandwich a l).1
  rw [e,pow_add,p] at u
  exact Nat.lt_of_mul_lt_mul_left (u.trans_lt (sandwich b l).2)

theorem cheap {x t L r R : ℕ} (a : run x t%2=1) (l : 0 < L) (v : 0 < r)
    (p : (2:ℤ)^r ∣ diff x t) (u : (2:ℤ)^R ∣ diff x (t+L)) (w : r≤L+R)
    (s : 3^(gap x (t+L)+L) ≤ (2:ℕ)^r) : 3^gap x t<2^L := by
  obtain ⟨e,f⟩ := reset a l v p u w s
  have b := (IslandPortRatioOrder.parity
    (dvd_trans (dvd_pow_self _ v.ne') p)).symm.trans a
  rw [splitOdds,splitOdds] at e
  rcases le_total (odds x t) (odds (x+1) t) with h|h
  · exact ratio a b l f (by unfold gap;omega)
  exact ratio b a l f.symm (by unfold gap;omega)

theorem short {x d i j L r R : ℕ} (c : ¬(Converges x ↔ Converges (x+1)))
    (f : First d x i) (g : First d (x+1) j) (m : IslandPortMean.Good x d i j)
    (a : run x (min i j)%2=1) (l : 0 < L) (v : 0 < r)
    (p : (2:ℤ)^r ∣ diff x (min i j)) (u : (2:ℤ)^R ∣ diff x (min i j+L)) (w : r≤L+R)
    (s : 3^(gap x (min i j+L)+L) ≤ (2:ℕ)^r) : L≤14 := by
  have h := cheap a l v p u w s
  have b := good c f g m p
  have z : 3^L < 385*2^L := by
    have t := Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_add_left L (gap x (min i j+L)))
    omega
  by_contra! e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 15≤L by omega)
  rw [pow_add,pow_add] at z
  have := Nat.pow_le_pow_left (by decide : 2≤3) k
  omega
#print axioms short
#print axioms cheap
end IslandPortRatioSpan
