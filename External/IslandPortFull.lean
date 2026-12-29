-- Lean 4.30.0-rc2. Uniform one-sided cover and its actual ledger cost.
import IslandPortFloor
namespace IslandPortFull
open IslandPortTower IslandPortCharge IslandLadderLog IslandRestart
open Classical CrossScale Clock24
noncomputable section

theorem rangeBound {h x i y : ℕ} (a : Ready h)
    (w : First (depth h+step h) x i) (l : x≤2^(h+1)) (u : i≤6*h)
    (g : run x i=y) : y<2^(7*step h+2) := by
  let D := depth h+step h
  have m : D+7*step h=h := by unfold D depth;have := a.1;omega
  have z := out w
  rw [g] at z
  have c := u.trans (a.2.trans (Nat.pow_le_pow_right (by decide)
    (show step h≤7*step h by omega)))
  have e := Nat.mul_le_mul_left (2^D) c
  rw [← pow_add,m] at e
  apply Nat.lt_of_mul_lt_mul_left (a:=2^D)
  rw [← pow_add,← add_assoc,m,pow_add 2 h 2]
  rw [pow_succ] at l
  change 2^D*y≤x+i*2^D at z
  rw [mul_comm i] at z
  have := Nat.two_pow_pos h
  omega

def full (h : ℕ) (a : Ready h) : Cover h where
  Y := Finset.range (2^(7*step h+2))
  Z := ∅
  w := fun _ => 1
  u := fun _ => 0
  pos := fun _ => by norm_num
  nonneg := fun _ => le_rfl
  hit := by
    rintro y z ⟨x,l,_,⟨i,u,_,_,f,g⟩,_⟩
    simp only [add_zero] at f g
    exact ⟨fun _ => Finset.mem_range.mpr (rangeBound a f
      (by rw [pow_succ'];omega) u g),by simp,by simp⟩

theorem fullCost (h : ℕ) (a : Ready h) :
    4*(6*step h+2:ℝ)≤cost (full h a) := by
  have e : mass (full h a)=(2:ℝ)^(7*step h+2) := by
    change (∑ _ ∈ Finset.range (2^(7*step h+2)), (1:ℝ))+(∑ _ ∈ (∅ : Finset ℕ), (0:ℝ))=_
    rw [Finset.sum_empty,add_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  unfold cost
  rw [e,pow_add (2:ℝ) _ 2]
  apply (mul_le_mul_of_nonneg_left (IslandPortFloor.fullLoss a) (by norm_num : (0:ℝ)≤4)).trans
  exact le_of_eq (by ring)
#print axioms fullCost
end
end IslandPortFull
