-- Lean 4.19 / 4.30-rc2. Sharpens SummitRate via the actual ascent duration.
import SummitRate
namespace SummitSpeed
open SummitRate GuardSummit GuardSwitch GuardSparse CrossScale Clock24

theorem five (r : Nat) : (3^r)^5≤2^(8*r) := by
  rw [← Nat.pow_mul,Nat.mul_comm r 5,Nat.pow_mul,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem logarithm {x K r : Nat} (l : K≤r) (h : x<16+2*SummitBudget.nextR K r) :
    5*x.log2<25+8*r := by
  by_cases b : x=0
  · rw [b,Nat.log2_zero];omega
  have z : x<2^5*3^r := by
    have := Nat.lt_two_pow_self (n:=r)
    have := Nat.pow_le_pow_left (by decide : 2≤3) r
    unfold SummitBudget.nextR at h;omega
  have w := Nat.pow_lt_pow_left (Nat.lt_of_le_of_lt (Nat.log2_self_le b) z) (by decide : 5≠0)
  rw [← Nat.pow_mul,Nat.mul_comm x.log2,Nat.mul_pow,← Nat.pow_mul] at w
  apply SummitGap.exp (by decide : 0<2)
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le w (Nat.mul_le_mul_left _ (five r))

theorem scale {K a n : Nat} (l : a.log2+K<n) (h : n<SummitRate.ceiling K) :
    5*logs a<57+16*K := by
  have h1 := outer (r:=SummitBudget.depth K 3) (x:=a.log2)
    (by unfold SummitRate.ceiling at h;omega)
  have l1 : K≤SummitBudget.depth K 1 := by
    rw [SummitBudget.depth];unfold SummitBudget.nextR;omega
  have l2 := Nat.le_trans l1 (SummitBudget.next_ge K (SummitBudget.depth K 1))
  have h2 := inner l2 h1
  have h3 := logarithm l1 (x:=a.log2.log2.log2) (by
    change a.log2.log2.log2<5+2*SummitBudget.nextR K (SummitBudget.depth K 1) at h2
    omega)
  change 5*logs a<25+8*(2*(2*1+K)) at h3
  omega

theorem ascent {a n s : Nat} (e : run a s=3^n-1) (l : a.log2<n) :
    8*n≤3*s+5*(a.log2+1) := by
  have z := RiseExact.ceiling a s
  rw [e,Nat.sub_add_cancel (show 1≤3^n from Nat.pow_pos (by decide))] at z
  have w := Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.lt_log2_self (n:=a)))
  have d : n≤s := by
    apply Nat.le_of_not_gt
    intro g
    have f := Nat.le_trans w (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) l))
    have k : 2^(n-s)<3^(n-s) := Nat.pow_lt_pow_left (by decide) (by omega)
    have t := Nat.mul_lt_mul_of_pos_left k
      (Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=s)) (Nat.two_pow_pos s))
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega),
      Nat.mul_comm (3^s) (2^s),Nat.mul_assoc (2^s),← Nat.pow_add,Nat.add_sub_of_le (by omega)] at t
    exact Nat.not_lt_of_ge f t
  have y : 2^s≤3^(s-n)*2^(a.log2+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=n) (by decide : 0<3))
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le d,Nat.mul_comm (3^n)]
    exact w
  have k := Nat.pow_le_pow_left y 5
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul 2 (a.log2+1)] at k
  have c := Nat.le_trans k (Nat.mul_le_mul_right _ (five (s-n)))
  rw [← Nat.pow_add] at c
  by_cases r : 8*n≤3*s+5*(a.log2+1)
  · exact r
  have p := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 8*(s-n)+(a.log2+1)*5+1≤s*5)
  rw [Nat.pow_succ] at p
  have := Nat.two_pow_pos (s*5)
  omega

def bonus (a : Nat) := (5*logs a-50)/6

theorem atPeak {K a n s : Nat} (f : Family a n) (l : a.log2+K<n)
    (h : n<SummitRate.ceiling K) (e : run a s=3^n-1) :
    a.log2+max K (bonus a)≤s ∧ Strong a s := by
  have w := scale l h
  have d := ascent e (by omega)
  refine ⟨by unfold bonus;omega,?_⟩
  intro t b y r u i q
  exact Nat.not_lt_of_ge (f.2.2.2.2.2.2.2 y u
    ⟨i+(s-t),by rw [shifted,q,← shifted,Nat.add_sub_of_le b,e]⟩) r

theorem first (B D : Nat) :
    ∃ a>B, Candidates a ∧ ∃ t>a.log2+max D (bonus a), Strong a (t-1) ∧
      ∃ y<a, y%3≠0 ∧ ∃ i, run y i=run a t := by
  obtain ⟨L,b⟩ := PairTrace.bound (fun a n => SummitConflict.BadEnd a ∧ Family a n)
    SummitConflict.ceiling B
  obtain ⟨a,n,c,f,u,l,g,_⟩ := explicit (L+D)
  have z : B<a := Nat.lt_of_not_ge fun v => by
    have := b a v n ⟨.inl u,f⟩;omega
  have h : ∃ t, ∃ y<a, y%3≠0 ∧ ∃ i, run y i=run a t := by
    apply Classical.byContradiction
    intro q
    exact u fun t y i w e => Nat.le_of_not_gt fun r => q ⟨t,y,r,w,i,e⟩
  obtain ⟨t,p,m⟩ := FloorUnion.least h
  obtain ⟨y,r,w,i,e⟩ := p
  obtain ⟨s,q⟩ := f.2.2.2.2.2.2.1
  obtain ⟨lower,v⟩ := atPeak f l g q
  have := Nat.lt_of_not_ge fun j => v t j y r w i e
  refine ⟨a,z,c,t,by omega,?_,y,r,w,i,e⟩
  intro j b x d o k y
  have := m j ⟨x,d,o,k,y⟩
  omega

theorem grows (D a : Nat)
    (h : 2^(2^(2^(2^(4*D+13))))≤a) : D≤bonus a := by
  have t := SummitRate.grows (D+1) a (by rw [show 4*(D+1)+9=4*D+13 by omega];exact h)
  unfold SummitRate.extra at t
  unfold bonus
  omega
#print axioms ascent
#print axioms first
#print axioms grows
end SummitSpeed
