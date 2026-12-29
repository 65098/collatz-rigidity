import Proofs.DensityBridge
import Proofs.CoverProgress

namespace DepthBarrier
open CrossScale FoldShell OddCharge Clock24

theorem climb (k x m : Nat) (h : x+1 = 2^k*m) :
    run x k + 1 = 3^k*m := by
  induction k generalizing x m with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at h
    rw [Nat.add_comm k 1,shifted]
    have t : run x 1 + 1 = 2^k*(3*m) := by
      rw [Nat.mul_left_comm]
      simp only [run,T,if_neg (show ¬x%2=0 by omega)]
      omega
    rw [ih _ _ t,Nat.add_comm 1 k,Nat.pow_succ,Nat.mul_assoc]

theorem forced (N d k x m : Nat) (a : N≤x) (b : d≤k) (c : 2≤k)
    (e : x+1=2^k*m) (p : 0<N) : miss (2*N) (run x d)=1 := by
  have g : 2*2^k ≤ 3^k := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le c
    clear e b
    induction i with
    | zero => decide
    | succ i ih => rw [← Nat.add_assoc,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc]; omega
  have u := Nat.mul_le_mul_right m g
  rw [Nat.mul_assoc,← e,← climb k x m e] at u
  unfold miss
  apply if_neg
  intro s
  have w := WordCover.frontAll (by omega : 2≤2*N) s (k-d)
  rw [← shifted,Nat.add_sub_of_le b] at w
  obtain ⟨j,_,f⟩ := w
  have l : run x k ≤ 2*N := f 0 (by omega)
  omega

theorem floorBound (N d k : Nat) (b : d≤k) (c : 2≤k) (p : 0<N) :
    N/2^k ≤ MultiCover.tail N d N N := by
  let f := fun x => miss (2*N) (run x d)
  have t : 0<2^k := Nat.pow_pos (by decide)
  have block (a : Nat) (ha : N≤a) : 1 ≤ sum f a (2^k) := by
    let i := 2^k - a%2^k - 1
    have r := Nat.mod_lt a t
    have l : i<2^k := by unfold i;omega
    have h : f (a+i)=1 := by
      apply forced N d k _ (a/2^k+1) (by omega) b c _ p
      rw [Nat.mul_succ]
      have s := Nat.mod_add_div a (2^k)
      unfold i
      omega
    rw [show 2^k=i+1+(2^k-(i+1)) by omega,join]
    unfold sum
    rw [bill,h];omega
  have many (q : Nat) : q ≤ sum f N (2^k*q) := by
    induction q with
    | zero => omega
    | succ q ih =>
      rw [Nat.mul_succ,join]
      have h := block (N+2^k*q) (by omega)
      omega
  change N/2^k ≤ sum f N N
  have h := many (N/2^k)
  conv => rhs; arg 3; rw [← Nat.div_add_mod N (2^k)]
  rw [join];omega


theorem supportLower (c d : Nat)
    (h : 2^d ≤ c * MultiCover.tail (2^d) d (2^d) (2^d)) :
    3^d ≤ (51*c)^3 * CoverProgress.support (2^d) d (2^d) := by
  have u := CoverProgress.uniform (2^d) d (2^d) (51*c)
  have r := Nat.mul_le_mul_left (51*3^d) h
  rw [← Nat.mul_assoc,Nat.mul_right_comm 51 (3^d) c] at r
  have t := Nat.le_of_mul_le_mul_right (Nat.le_trans r u)
    (Nat.pow_pos (by decide : 0<2))
  omega

end DepthBarrier
