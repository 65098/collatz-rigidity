-- Lean 4.19 / 4.30-rc2. Preserve the common factor 3^(2K).
import SummitRate
namespace SummitExactRate
open SummitRate SummitBudget GuardSummit GuardSparse GuardSwitch
open SummitTripleLocal CrossScale Clock24 StableEntry
theorem weighted {a n j K : Nat} (f : Family a n)
    (p : 3^(2*(j+K)+1) ∣ 2^j*(2^n-1)+1) :
    3^(2*K)*(a+1)≤2^(n+2*K) := by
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
  have q : x+1≤2^j*2^n := by
    have w := Nat.two_pow_pos j
    have s := Nat.two_pow_pos n
    unfold x;conv => rhs;arg 2;rw [show 2^n=2^n-1+1 by omega]
    rw [Nat.mul_add,Nat.mul_one];omega
  have k : 2^(3*j)≤3^(2*j) := by
    rw [Nat.pow_mul,Nat.pow_mul];exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ l))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2*j) (by decide : 0<3))
  change 3^(2*j)*(3^(2*K)*(y+1))≤_
  rw [← Nat.mul_assoc,← Nat.pow_add,show 2*j+2*K=d by unfold d;omega,z,
      Nat.mul_left_comm (3^d),← g]
  apply Nat.le_trans (Nat.mul_le_mul_left _ q)
  rw [← Nat.pow_add,← Nat.pow_add,show d+(j+n)=3*j+(n+2*K) by unfold d;omega,
    Nat.pow_add 2 (3*j)]
  exact Nat.mul_le_mul_right _ k

theorem speed {a n K s : Nat} (e : run a s=3^n-1) (v : 3^(2*K)*(a+1)≤2^(n+2*K)) :
    n+2*K≤s := by
  have g := RiseExact.ceiling a s
  rw [e,Nat.sub_add_cancel (show 1≤3^n from Nat.pow_pos (by decide))] at g
  have h := Nat.mul_le_mul_left (3^(2*K)) g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (3^(2*K)) (3^s),← Nat.pow_add,Nat.add_comm (2*K) n] at h
  have w := Nat.le_trans h (Nat.mul_le_mul_left _ v)
  apply Nat.le_of_not_gt
  intro f
  let t := n+2*K
  have k : 2^(t-s)<3^(t-s) := Nat.pow_lt_pow_left (by decide) (by unfold t;omega)
  have m := Nat.mul_lt_mul_of_pos_left k
    (Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=s)) (Nat.two_pow_pos s))
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt f),
    Nat.mul_comm (3^s) (2^s),Nat.mul_assoc (2^s),← Nat.pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt f)] at m
  exact Nat.not_lt_of_ge w m

theorem matchRate {a n K s : Nat} (p : 1<a) (l : a.log2+K<n) (h : n<SummitRate.ceiling K)
    (e : run a s=3^n-1) (v : 3^(2*K)*(a+1)≤2^(n+2*K)) :
    a.log2+(logs a-9)≤s := by
  have d := speed e v
  have h1 := outer (r:=depth K 3) (x:=a.log2) (by unfold SummitRate.ceiling at h;omega)
  have l1 : K≤depth K 1 := by rw [depth];unfold nextR;omega
  have l2 : K≤depth K 2 := Nat.le_trans l1 (next_ge _ _)
  have h2 := inner l2 h1
  change a.log2.log2.log2<5+2*(2*(2*3^(2*(2*1+K))+K)) at h2
  rw [show 2*(2*1+K)=4+2*K by omega,Nat.pow_add 3 4] at h2
  have z : K<3^(2*K) := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=K))
    (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) K) (Nat.pow_le_pow_right (by decide) (by omega)))
  have u : a.log2.log2.log2<2^10*3^(2*K) := by omega
  have b : 3^(2*K)<2^(s-a.log2) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^a.log2)
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le
      (Nat.log2_self_le (by omega : a≠0))) (Nat.pow_pos (by decide)))
      (Nat.le_trans v (Nat.pow_le_pow_right (by decide) d))
  have w : logs a<10+(s-a.log2) := logStep (by omega) (by
    rw [Nat.pow_add];exact Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left _ (Nat.le_of_lt b)))
  omega
theorem construct (K : Nat) : ∃ a n, Candidates a ∧ Family a n ∧ ¬Guard a a ∧
    a.log2+K<n ∧ n<SummitRate.ceiling K ∧ 3^(2*K)*(a+1)≤2^(n+2*K) := by
  obtain ⟨k,b,q⟩ := SummitBudget.batch K 3 (fun i => 1885+2*i) (by intro i;dsimp;omega)
  obtain ⟨a,n,e,y,u⟩ := SummitTripleLocal.fail k
  have f : SummitFlex.Paid K (depth K 3) n := by
    unfold idx at e
    rcases e with e|e|e
    · rw [e];exact q 0 (by decide)
    · rw [e,Nat.add_right_comm];exact q 1 (by decide)
    · rw [e,Nat.add_right_comm];exact q 2 (by decide)
  obtain ⟨j,_,d⟩ := f
  have z := SummitMargin.small (K:=K) (j:=j) y d
  have s : a.log2+K<n := by
    apply SummitGap.exp (by decide : 0<2)
    rw [Nat.pow_add,Nat.mul_comm]
    have p := y.1
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le (Nat.log2_self_le (by omega : a≠0))) (Nat.two_pow_pos K)) z
  have v : n<SummitRate.ceiling K := by unfold idx at e;unfold SummitRate.ceiling;omega
  exact ⟨a,n,⟨y.2.2.2.1,y.2.2.2.2.1⟩,y,u,s,v,weighted (j:=j) y d⟩

theorem first (B D : Nat) :
    ∃ a>B, Candidates a ∧ ∃ t>a.log2+max D (logs a-9), Strong a (t-1) ∧
      ∃ y<a, y%3≠0 ∧ ∃ i, run y i=run a t := by
  obtain ⟨L,b⟩ := PairTrace.bound (fun a n => SummitConflict.BadEnd a ∧ Family a n)
    SummitConflict.ceiling B
  obtain ⟨a,n,c,f,u,l,g,v⟩ := construct (L+D)
  have z : B<a := Nat.lt_of_not_ge fun x => by
    have := b a x n ⟨.inl u,f⟩;omega
  have h : ∃ t, ∃ y<a, y%3≠0 ∧ ∃ i, run y i=run a t := by
    apply Classical.byContradiction
    intro q
    exact u fun t y i w e => Nat.le_of_not_gt fun r => q ⟨t,y,r,w,i,e⟩
  obtain ⟨t,p,m⟩ := FloorUnion.least h
  obtain ⟨y,r,w,i,e⟩ := p
  obtain ⟨s,q⟩ := f.2.2.2.2.2.2.1
  have lower := matchRate f.1 l g q v
  have len := speed q v
  have st : s<t := by
    apply Nat.lt_of_not_ge
    intro a0
    exact Nat.not_lt_of_ge (f.2.2.2.2.2.2.2 y w
      ⟨i+(s-t),by rw [shifted,e,← shifted,Nat.add_sub_of_le a0,q]⟩) r
  refine ⟨a,z,c,t,by omega,?_,y,r,w,i,e⟩
  intro j x y d o k q
  have := m j ⟨y,d,o,k,q⟩
  omega
#print axioms weighted
#print axioms matchRate
#print axioms construct
#print axioms first
end SummitExactRate
