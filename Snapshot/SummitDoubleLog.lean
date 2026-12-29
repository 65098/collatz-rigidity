-- Lean 4.19 / 4.30-rc2. One simultaneous ternary lift for all three peaks.
import SummitSharedWord
import SummitExactRate
namespace SummitDoubleLog
open SummitTripleLocal SummitSharedWord GuardSummit GuardSparse GuardSwitch
open CrossScale Clock24 StableEntry

theorem lift (r : Nat) :
    ∃ k<3^r, ∃ b, 2^(1911+16384*k)=120455405+3^(r+1)*b := by
  have h : SummitFlex.Fits (2^1911) 120455406 0 0 := by
    exact ⟨(2^1911-120455405)/3,by decide +kernel⟩
  obtain ⟨t,⟨a,e⟩,p⟩ := SummitFlex.more (SummitLift.powUnit _) h r
  rw [Nat.zero_add,e] at p
  let k := a%3^r
  have l : k≤a := Nat.mod_le _ _
  have u : 2*3^r ∣ 16384*a-16384*k := by
    have d : a-k=3^r*(a/3^r) := by
      have := Nat.mod_add_div a (3^r)
      unfold k;omega
    rw [← Nat.mul_sub,d]
    refine ⟨8192*(a/3^r),?_⟩
    rw [show (16384:Nat)=2*8192 by decide];ac_rfl
  have g := Nat.le_mul_of_pos_right (2^1911) (Nat.two_pow_pos (16384*k))
  obtain ⟨b,f⟩ := SummitBudget.shorten p (by omega : 16384*k≤16384*a) u
    (Nat.le_trans (by decide +kernel : 120455406≤2^1911) (Nat.le_trans g (Nat.le_succ _)))
  refine ⟨k,Nat.mod_lt _ (Nat.pow_pos (by decide)),b,?_⟩
  rw [Nat.pow_add];omega

def limit (K : Nat) := 1889+16384*3^(68+2*K)

theorem construct (K : Nat) :
    ∃ a n, Candidates a ∧ Family a n ∧ ¬Guard a a ∧ a.log2+K<n ∧ n<limit K ∧
      3^(2*K)*(a+1)≤2^(n+2*K) := by
  obtain ⟨k,b,q⟩ := lift (68+2*K)
  obtain ⟨a,n,e,f,u⟩ := SummitTripleLocal.fail k
  unfold idx at e
  have v : 3^(2*K)*(a+1)≤2^(n+2*K) := by
    rcases e with l|l|l
    · exact weighted f words.1 (by omega) (by rw [show n+26=1911+16384*k by omega];exact q)
    · exact weighted f words.2.1 (by omega) (by rw [show n+24=1911+16384*k by omega];exact q)
    · exact weighted f words.2.2 (by omega) (by rw [show n+22=1911+16384*k by omega];exact q)
  have j : 2^(3*K)≤3^(2*K) := by
    rw [Nat.pow_mul,Nat.pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have z := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le (Nat.log2_self_le (by have := f.1;omega : a≠0)))
    (Nat.two_pow_pos (3*K))) (Nat.le_trans (Nat.mul_le_mul_right _ j) v)
  rw [← Nat.pow_add] at z
  have := SummitGap.exp (by decide : 0<2) z
  exact ⟨a,n,⟨f.2.2.2.1,f.2.2.2.2.1⟩,f,u,by omega,by unfold limit;omega,v⟩

theorem rate {a n K s : Nat} (p : 1<a) (l : a.log2+K<n) (h : n<limit K)
    (e : run a s=3^n-1) (v : 3^(2*K)*(a+1)≤2^(n+2*K)) :
    a.log2+(a.log2.log2-121)≤s := by
  have d := SummitExactRate.speed e v
  have b : 3^(2*K)<2^(s-a.log2) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^a.log2)
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le (Nat.log2_self_le (by omega : a≠0))) (Nat.pow_pos (by decide)))
      (Nat.le_trans v (Nat.pow_le_pow_right (by decide) d))
  have w : a.log2.log2<122+(s-a.log2) := SummitRate.logStep (by omega) (by
    rw [Nat.pow_add]
    unfold limit at h
    rw [Nat.pow_add 3 68,← Nat.mul_assoc] at h
    omega)
  omega
theorem first (B D : Nat) :
    ∃ a>B, Candidates a ∧ ∃ t>a.log2+max D (a.log2.log2-121), Strong a (t-1) ∧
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
  have lower := rate f.1 l g q v
  have len := SummitExactRate.speed q v
  have st : s<t := by
    apply Nat.lt_of_not_ge
    intro a0
    exact Nat.not_lt_of_ge (f.2.2.2.2.2.2.2 y w
      ⟨i+(s-t),by rw [shifted,e,← shifted,Nat.add_sub_of_le a0,q]⟩) r
  refine ⟨a,z,c,t,by omega,?_,y,r,w,i,e⟩
  intro j x y d o k q
  have := m j ⟨y,d,o,k,q⟩
  omega
#print axioms lift
#print axioms construct
#print axioms rate
#print axioms first
end SummitDoubleLog
