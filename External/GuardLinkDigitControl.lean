-- Lean 4.30.0-rc2. Every interior cell of a macroscopic contiguous interval is attained.
import GuardLinkDigitLift
namespace GuardLinkDigitControl
open ForestGateFamily StripNearTest StripPreSpan ForestTernaryCut GuardLinkOrbitTail
open GuardLinkOrbitCover GuardLinkDigitLift Finset
variable {n k w : ℕ}
def RealDigit (n k w : ℕ) :=
  ∃ z∈shell n,z%3≠0 ∧ ∃ x d,Tail n k x z d ∧ x%3≠0 ∧ x%2=1 ∧
    3*k≤d ∧ d≤6*k ∧ bits n≤d ∧ x/2^(d-bits n)=w

theorem room (a : 2^128≤n) (b : k≤height n) :
    2^bits n*(k+2)<2^height n ∧ 10≤bits n ∧ bits n≤height n := by
  have h := (StripPoolRates.room a).1
  have v : 2^20*(g n-26+1)≤2^(g n-6) := by
    apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=g n-26))).trans
    rw [←pow_add,show 20+(g n-26)=g n-6 by unfold g;omega]
  have t : g n=height n/200 := rfl
  refine ⟨?_,by unfold bits;omega,by unfold bits;omega⟩
  apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (show k+2<2^(g n-6) by omega) (Nat.two_pow_pos _))
  rw [←pow_add,show bits n+(g n-6)=height n by unfold bits;omega]

theorem inside (a : 2^128≤n) (b : k≤height n) (p : 2^height n<3^k)
    (l : 2^bits n*2^height n ≤ 2*(3^k*w))
    (u : 3^k*(w+1)≤2^bits n*2^height n) : RealDigit n k w := by
  let r := 3^k*w/2^bits n
  obtain ⟨z,h,s,t⟩ : ∃ z : ℕ,z%3≠0 ∧ r+k+1≤z ∧ z≤r+k+2 := by
    by_cases y : (r+k+1)%3=0
    · exact ⟨r+k+2,by omega,by omega,by omega⟩
    exact ⟨r+k+1,y,by omega,by omega⟩
  have R := room a b
  have A : 0<2^bits n := Nat.two_pow_pos _
  have T : 0<3^k := by positivity
  have lo : 3^k*w+2^bits n*k<2^bits n*z := by
    have e : 3^k*w<2^bits n*(r+1) := Nat.lt_mul_div_succ _ A
    linarith only [e,Nat.mul_le_mul_left (2^bits n) s]
  have hi : 2^bits n*z<3^k*(w+1) := by
    have e : 2^bits n*r≤3^k*w := Nat.mul_div_le _ _
    linarith only [e,Nat.mul_le_mul_left (2^bits n) t,R.1,p]
  have Hz : 2^height n<2*z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^bits n)
    linarith only [lo,l,Nat.zero_le (2^bits n*k)]
  have zy := Nat.le_of_mul_le_mul_left (hi.le.trans u) A
  obtain ⟨x,d,L,o,f,g,c,e,_⟩ := lift h Hz zy k
  have v : 0 < k := by
    by_contra! q
    rw [show k=0 by omega,pow_zero] at p
    exact p.not_ge (Nat.two_pow_pos _)
  have B : 2^(height n-1)<z := by
    have := (StripPoolRates.room a).1
    rw [show height n=height n-1+1 by omega,pow_succ] at Hz;omega
  have M : Tail n k x z d := ⟨L,o⟩
  obtain ⟨i,j,_⟩ := ForestTailBlock.read M p R.2.2
  refine ⟨z,mem_Ioc.mpr ⟨B,zy⟩,h,x,d,M,f,g v,c,e,i,?_⟩
  rw [←j]
  obtain ⟨q,y⟩ := interval M (bits n)
  have e1 := Nat.lt_of_mul_lt_mul_left (q.trans_lt hi)
  have e2 : w<label (bits n) x d+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
    omega
  omega

def start (n k : ℕ) := 2^bits n*2^height n/(2*3^k)+1
theorem consecutive (a : 2^128≤n) (b : k≤height n) (p : 2^height n<3^k)
    (q : 3^k≤3*2^height n) {i : ℕ} (v : i<2^(bits n-3)) :
    RealDigit n k (start n k+i) := by
  let r := 2^bits n*2^height n/(2*3^k)
  have t : start n k=r+1 := rfl
  have c : 2*3^k*r≤2^bits n*2^height n := Nat.mul_div_le _ _
  have h : 2^bits n*2^height n<2*3^k*(r+1) := Nat.lt_mul_div_succ _ (by positivity)
  have g := (room a b).2.1
  have y : 2^bits n=2^(bits n-3)*8 := by
    rw [show bits n=bits n-3+3 by omega,pow_add,Nat.add_sub_cancel];rfl
  have f : 6*(i+2)≤2^bits n := by
    have : 8≤2^(bits n-3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤bits n-3)
    omega
  rw [t]
  apply inside a b p
  · linarith only [h,Nat.zero_le (3^k*i)]
  linarith only [c,Nat.mul_le_mul_right (i+2) q,Nat.mul_le_mul_left (2^height n) f]
#print axioms consecutive
end GuardLinkDigitControl
