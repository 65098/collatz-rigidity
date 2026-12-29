import HeightPool
import Proofs.AtomBridge
namespace PooledCertificate
open CrossScale Clock24 OddCharge FoldShell TernaryBand TernaryEnergy HeightPool Competition WordCover
open Classical

theorem chunk (f : Nat → Nat) (a l Y : Nat) (p : a+2*l≤Y) :
    bill (fun i => f (a+2*i+1)) l ≤ bill f Y := by
  have h (k : Nat) : bill (fun i => f (a+2*i+1)) k ≤ bill f (a+2*k) := by
    induction k with
    | zero => simp [bill]
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,bill,bill,bill]
      omega
  have m (r : Nat) : bill f (a+2*l) ≤ bill f (a+2*l+r) := by
    induction r with
    | zero => exact Nat.le_refl _
    | succ r ih => rw [← Nat.add_assoc,bill];omega
  have g := m (Y-(a+2*l))
  rw [Nat.add_sub_of_le p] at g
  exact Nat.le_trans (h l) g

theorem freshCount (z s d Y : Nat) (p : 0<s) (a : Band s z) (h : 2*2^(d+1)≤Y) :
    fresh z d ≤ exactCount Y s z (d+1) := by
  rw [exactCount,if_neg (by omega)]
  apply Nat.le_trans _ (chunk (cell s z (d+1)) (2^(d+1)) (2^d) Y
    (by rw [Nat.pow_succ] at *;omega))
  apply HubVariance.mono
  intro i q
  let x := 2^(d+1)+2*i+1
  change bit (run x (d+1)=z) ≤ cell s z (d+1) x
  have b : Shell (d+1) x := by unfold x Shell;rw [Nat.pow_succ];omega
  have w : x%2=1 := by unfold x;rw [Nat.pow_succ];omega
  by_cases e : run x (d+1)=z
  · have v := band b
    rw [e] at v
    have u := unique v a
    simp [bit,cell,e,w,u]
  · simp [bit,e]

theorem compare (z s D Y : Nat) (p : 0<s) (a : Band s z) (h : 2*2^D≤Y) :
    pool (fresh z) D ≤ atom Y s z D := by
  induction D with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have c := ih (by rw [Nat.pow_succ] at h;omega)
    have g : atom Y s z (d+1) = 2*atom Y s z d + exactCount Y s z (d+1) := by
      unfold atom
      rw [bill,← TripleAverage.scale]
      have t : bill (fun i => 2^(d+1-i)*exactCount Y s z i) (d+1) =
          bill (fun i => 2*(2^(d-i)*exactCount Y s z i)) (d+1) := by
        apply sumEq
        intro i q
        rw [show d+1-i=d-i+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
      rw [t,Nat.sub_self,Nat.pow_zero,Nat.one_mul]
    rw [g,pool]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ c) (freshCount z s d Y p a h)

theorem certificate (F : Nat → Nat → Nat) (C k D lo : Nat)
    (t : Tables F C (k+1)) (l : ∀ i≤k, layer (F (i+1)) i) :
    let n := 3*3^k
    let M := bill (fun i => weight (n+i) lo D) (2*n)
    let K := bill (fun i => bit (¬ HeightGain.Safe (2^(lo+1)) (n+i))) (2*n)
    7^k*((C*M)*(C*M)) ≤ (8*K*(2^D*2^D))*(3^k*E (F 1) 3) := by
  intro n M K
  have p : 1<n := by have := Nat.pow_pos (by decide : 0<3) (n:=k); unfold n;omega
  let f := fun z => 2^D * F (k+1) z
  have per : Per n f := by
    intro i;unfold f;rw [(l k (by omega)).1]
  have u : (C*M)*(C*M) ≤ 8*K*E f n := by
    unfold M K
    rw [← TripleAverage.scale]
    apply JointEnergy.joint per
    · intro i h
      let z := n+i
      have a : Band (k+1) z := by unfold Band z n;rw [Nat.pow_succ,Nat.pow_succ];unfold n at h;omega
      let Y := 2^D*z+2*2^D+1
      have j := compare z (k+1) D Y (by omega) a (by unfold Y;omega)
      have v := atomDom F C (k+1) t Y (k+1) z D (by omega) (by unfold Y;omega)
      have m := Nat.le_trans (Nat.mul_le_mul_left C j) v
      have r := Nat.mul_le_mul_left C (HeightPool.cap z lo D (by unfold z;omega))
      rw [Nat.mul_left_comm C, Nat.mul_left_comm C 2] at r
      exact Nat.le_trans r (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 m))
    · intro i _;unfold bit;split <;> omega
  have g : E f n=2^D*2^D*E (F (k+1)) n := by
    unfold E
    rw [← TripleAverage.scale]
    apply sumEq
    intro i _
    unfold sq f
    ac_rfl
  rw [g] at u
  apply Nat.le_trans (Nat.mul_le_mul_left _ u)
  rw [← Nat.mul_assoc (8*K),Nat.mul_left_comm (7^k)]
  exact Nat.mul_le_mul_left _ (tableEnergy F C k t l)
#print axioms compare
#print axioms certificate
end PooledCertificate
