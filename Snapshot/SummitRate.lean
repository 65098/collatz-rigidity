-- Lean 4.19 / 4.30-rc2. Explicit cost and a root-dependent margin.
import SummitBudget
import SummitMargin
import SummitTriple
namespace SummitRate
open SummitTripleLocal SummitMargin GuardSummit GuardSparse GuardSwitch
open SummitBudget CrossScale StableEntry

def ceiling (K : Nat) := 1889+16384*3^(depth K 3)
def logs (x : Nat) := x.log2.log2.log2.log2

theorem logStep {x t : Nat} (p : 0<t) (h : x<2^t) : x.log2<t := by
  by_cases b : x=0
  · simpa [b]
  exact (Nat.log2_lt b).mpr h

theorem outer {x r : Nat} (h : x<1889+16384*3^r) : x.log2<16+2*r := by
  apply logStep (by omega)
  rw [Nat.pow_add,Nat.pow_mul]
  have v := Nat.pow_le_pow_left (by decide : 3≤2^2) r
  have u : 0<3^r := Nat.pow_pos (by decide)
  omega

theorem inner {K x r : Nat} (l : K≤r) (h : x<16+2*nextR K r) :
    x.log2<5+2*r := by
  apply logStep (by omega)
  rw [Nat.pow_add,Nat.pow_mul]
  have v := Nat.pow_le_pow_left (by decide : 3≤2^2) r
  have u := Nat.lt_two_pow_self (n:=r)
  have w := Nat.pow_le_pow_left (by decide : 2≤3) r
  unfold nextR at h
  omega

theorem convert {a n K : Nat} (l : a.log2+K<n) (h : n<ceiling K) :
    logs a<13+4*K := by
  have h1 := outer (r:=depth K 3) (x:=a.log2) (by unfold ceiling at h;omega)
  have l1 : K≤depth K 1 := by rw [depth];unfold nextR;omega
  have l2 : K≤depth K 2 := Nat.le_trans l1 (next_ge _ _)
  have h2 := inner l2 h1
  have h3 := inner l1 (x:=a.log2.log2.log2) (by
    change a.log2.log2.log2<5+2*nextR K (depth K 1) at h2
    omega)
  change logs a<5+2*(2*(2*1+K)) at h3
  omega

theorem explicit (K : Nat) : ∃ a n, Candidates a ∧ Family a n ∧ ¬Guard a a ∧
    a.log2+K<n ∧ n<ceiling K ∧ logs a<13+4*K := by
  obtain ⟨k,b,q⟩ := SummitBudget.batch K 3 (fun i => 1885+2*i) (by intro i;dsimp;omega)
  obtain ⟨a,n,e,y,u⟩ := SummitTripleLocal.fail k
  have f : SummitFlex.Paid K (depth K 3) n := by
    unfold idx at e
    rcases e with e|e|e
    · rw [e];exact q 0 (by decide)
    · rw [e,Nat.add_right_comm];exact q 1 (by decide)
    · rw [e,Nat.add_right_comm];exact q 2 (by decide)
  obtain ⟨j,_,d⟩ := f
  have z := small (K:=K) (j:=j) y d
  have s : a.log2+K<n := by
    apply SummitGap.exp (by decide : 0<2)
    rw [Nat.pow_add,Nat.mul_comm]
    have p := y.1
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le (Nat.log2_self_le (by omega : a≠0))) (Nat.two_pow_pos K)) z
  have v : n<ceiling K := by unfold idx at e;unfold ceiling;omega
  exact ⟨a,n,⟨y.2.2.2.1,y.2.2.2.2.1⟩,y,u,s,v,convert s v⟩
#print axioms convert
#print axioms explicit

def extra (a : Nat) := (logs a-9)/4

theorem first (B D : Nat) :
    ∃ a>B, Candidates a ∧ ∃ t>a.log2+max D (extra a), Strong a (t-1) ∧
      ∃ y<a, y%3≠0 ∧ ∃ i, run y i=run a t := by
  obtain ⟨L,b⟩ := PairTrace.bound (fun a n => SummitConflict.BadEnd a ∧ Family a n)
    SummitConflict.ceiling B
  obtain ⟨a,n,c,f,u,l,_,g⟩ := explicit (L+D)
  have z : B<a := Nat.lt_of_not_ge fun v => by
    have := b a v n ⟨.inl u,f⟩;omega
  have h : ∃ t, ∃ y<a, y%3≠0 ∧ ∃ i, run y i=run a t := by
    apply Classical.byContradiction
    intro q
    exact u fun t y i w e => Nat.le_of_not_gt fun r => q ⟨t,y,r,w,i,e⟩
  obtain ⟨t,p,m⟩ := FloorUnion.least h
  obtain ⟨y,r,w,i,e⟩ := p
  have s : n<t := Nat.lt_of_not_ge fun v => f.2.2.2.2.2.1 t v y r w i e
  refine ⟨a,z,c,t,by unfold extra;omega,?_,y,r,w,i,e⟩
  intro j v x d o k q
  have := m j ⟨x,d,o,k,q⟩
  omega

theorem grows (D a : Nat)
    (h : 2^(2^(2^(2^(4*D+9))))≤a) : D≤extra a := by
  have one {x y : Nat} (e : 2^x≤y) : x≤y.log2 :=
    (Nat.le_log2 (by have := Nat.two_pow_pos x;omega : y≠0)).mpr e
  have q : 4*D+9≤logs a := one (one (one (one h)))
  unfold extra;omega
#print axioms first
#print axioms grows
end SummitRate
