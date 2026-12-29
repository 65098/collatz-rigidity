import HeightPool
import Proofs.AtomBridge

namespace HeightPool
open Competition TernaryBand WordCover OddCharge Clock24 CrossScale TripleAverage
open Classical

theorem subBill (f g : Nat → Nat) (b B Y : Nat) (cap : b+2*B≤Y)
    (h : ∀ i<B, g i ≤ f (b+2*i+1)) : bill g B ≤ bill f Y := by
  have mono (n m : Nat) (p : n≤m) : bill f n ≤ bill f m := by
    induction m with
    | zero => rw [show n=0 by omega];omega
    | succ m ih =>
      by_cases a : n=m+1
      · rw [a];omega
      · rw [bill]; have := ih (by omega);omega
  apply Nat.le_trans _ (mono _ _ cap)
  clear cap
  induction B with
  | zero => simp [bill]
  | succ n ih =>
    have u := ih (fun i p => h i (by omega))
    have v := h n (by omega)
    rw [show b+2*(n+1)=b+2*n+1+1 by omega,bill,bill,bill]
    omega

theorem freshCount (Y z s d : Nat) (a : Band (s+1) z) (cap : 2^(d+2)≤Y) :
    fresh z d ≤ exactCount Y (s+1) z (d+1) := by
  rw [exactCount,if_neg (by omega)]
  unfold fresh
  apply subBill _ _ (2^(d+1)) _ _ (by rw [Nat.pow_succ,Nat.pow_succ] at cap;rw [Nat.pow_succ];omega)
  intro i hi
  let x := 2^(d+1)+2*i+1
  change bit (run x (d+1)=z) ≤ cell (s+1) z (d+1) x
  by_cases e : run x (d+1)=z
  · have q : Shell (d+1) x := by unfold Shell x; rw [Nat.pow_succ];omega
    have t := band q
    rw [e] at t
    have o := unique t a
    have p : x%2=1 := by unfold x;rw [Nat.pow_succ];omega
    simp [cell,bit,p,e,o]
  · simp [bit,e]

theorem atomSucc (Y n z D : Nat) :
    atom Y n z (D+1) = 2*atom Y n z D + exactCount Y n z (D+1) := by
  unfold atom
  rw [bill,Nat.sub_self,Nat.pow_zero,Nat.one_mul,← scale]
  apply congrArg (fun x => x + _)
  apply sumEq
  intro t ht
  rw [show D+1-t=D-t+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]

theorem poolAtom (Y z s k : Nat) (a : Band (s+1) z) (cap : 2^(k+1)≤Y) :
    pool (fresh z) k ≤ atom Y (s+1) z k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [pool,atomSucc]
    have p := ih (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) cap)
    have g := freshCount Y z s k a cap
    omega

theorem poolBound (F : Nat → Nat → Nat) (C s k z : Nat) (a : Band (s+1) z)
    (h : Tables F C (s+1)) :
    C * pool (fresh z) k ≤ 2^k * F (s+1) z := by
  let Y := 2^(k+1) + 2^k*z + 1
  have p := poolAtom Y z s k a (by unfold Y;omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ p)
    (atomDom F C _ h Y _ z k (Nat.le_refl _) (by unfold Y; exact Nat.lt_succ_of_le (Nat.le_add_left _ _)))

end HeightPool
