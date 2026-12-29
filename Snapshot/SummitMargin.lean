-- Lean 4.19 / 4.30-rc2. SummitConflict + SummitLift.
import SummitConflict
import SummitLift
import SummitGap
namespace SummitMargin
open GuardSummit SummitConflict GuardSwitch GuardSparse CrossScale Clock24 FloorRoot

theorem small {a n j K : Nat} (f : Family a n)
    (p : 3^(2*(j+K)+1) ∣ 2^j*(2^n-1)+1) :
    2^K*(a+1)≤2^n := by
  let d := 2*(j+K)
  let x := 2^j*(2^n-1)
  obtain ⟨b,g⟩ := p
  change x+1=3^(d+1)*b at g
  rw [Nat.pow_succ,Nat.mul_assoc] at g
  have v : 0<b := by
    by_cases q : b=0
    · rw [q] at g;simp at g
    omega
  let y := 2^d*(3*b)-1
  have u : 0<2^d*(3*b) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have z : y+1=2^d*(3*b) := by unfold y;omega
  have unit : y%3≠0 := by rw [Nat.mul_left_comm] at z;omega
  have near : run y d=x := by have := RiseClock.climb z;omega
  have root : run (2^n-1) n=3^n-1 := by
    have l := Nat.two_pow_pos n
    have t := RiseClock.climb (a:=2^n-1) (k:=n) (q:=1) (by omega)
    omega
  have l := f.2.2.2.2.2.2.2 y unit ⟨d+j+n,by rw [shifted,shifted y d,near]; unfold x;rw [PrimitiveRoots.halve,root]⟩
  have k : 2^(j+K+d)≤3^d := by
    rw [show j+K+d=3*(j+K) by unfold d;omega,Nat.pow_mul]
    unfold d;rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have q : x+1≤2^j*2^n := by
    have w := Nat.two_pow_pos j
    have s := Nat.two_pow_pos n
    unfold x;conv => rhs;arg 2;rw [show 2^n=2^n-1+1 by omega]
    rw [Nat.mul_add,Nat.mul_one];omega
  apply Nat.le_trans (Nat.mul_le_mul_left (2^K) (Nat.succ_le_succ l))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  change 2^j*(2^K*(y+1))≤2^j*2^n
  rw [z,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ k) (by rw [← g];exact q)

theorem margin (K B : Nat) :
    ∃ a>B, Candidates a ∧ BadEnd a ∧ Strong a (a.log2+K) ∧
      ∃ n, Family a n ∧ a.log2+K<n := by
  obtain ⟨L,h⟩ := PairTrace.bound (fun a n => BadEnd a ∧ Family a n) ceiling B
  obtain ⟨k,w,j,v,u⟩ := SummitLift.both K L
  obtain ⟨a,n,e,p,q⟩ := pair k
  have z : 2^K*(a+1)≤2^n := by
    rcases e with e|e
    · subst n;exact small (j:=1) q v
    · subst n;exact small q u
  have b := q.1
  have s : a.log2+K<n := by
    apply SummitGap.exp (by decide : 0<2)
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le (Nat.log2_self_le (by omega : a≠0))) (Nat.two_pow_pos K)) z
  exact ⟨a,Nat.lt_of_not_ge fun l => by have := h _ l n ⟨p,q⟩;omega,
    ⟨q.2.2.2.1,q.2.2.2.2.1⟩,p,fun t l => q.2.2.2.2.2.1 t (by omega),n,q,s⟩
#print axioms small
#print axioms margin
end SummitMargin
