-- Lean 4.30.0-rc2. A control family with an arbitrary exact number of odd steps.
-- This tests height width alone. Its centre is deliberately outside the central band.
import StripPoolWeighted
import IslandPortRatioAbsoluteLayers
import IslandPortRatioProduct
namespace StripPoolExtend
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical
open GateTest

theorem choose (y d : ℕ) (h : y%3≠0) (e : d≤3) :
    ∃ k x,0<k ∧ 4≤k+d ∧ k+d≤7 ∧ x%2=1 ∧ x%3≠0 ∧ 3*x+1=2^k*y := by
  let b := 2^(3-d)*y
  have u : b%3≠0 := by
    unfold b
    have : 3-d≤3 := by omega
    interval_cases (3-d) <;> norm_num <;> omega
  have c : ∃ i≤3,(2*(2^i*b))%9=4 ∨ (2*(2^i*b))%9=7 := by
    by_cases g : b%9=2 ∨ b%9=8
    · exact ⟨0,by decide,by simp only [pow_zero,one_mul];omega⟩
    by_cases r : b%9=1 ∨ b%9=4
    · exact ⟨1,by decide,by simp only [pow_one];omega⟩
    by_cases q : b%9=5
    · exact ⟨2,by decide,by rw [show (2:ℕ)^2=4 by decide];omega⟩
    have rem : b%9≠6 := by
      intro e
      apply u
      rw [←Nat.mod_mod_of_dvd b (by decide : 3 ∣ 9),e]
    exact ⟨3,by decide,by rw [show (2:ℕ)^3=8 by decide];omega⟩
  obtain ⟨i,I,R⟩ := c
  refine ⟨1+(i+(3-d)),(2*(2^i*b)-1)/3,by omega,by omega,by omega,by omega,by omega,?_⟩
  rw [pow_add,pow_one,mul_assoc,pow_add,mul_assoc]
  change _=2*(2^i*b)
  omega

theorem front {k : ℕ} (e : x%2=1) (h : 3*x+1=2^(k+1)*y) :
    run x (k+1)=y ∧ odds x (k+1)=1 ∧ toll x (k+1)=1/(3*(x:ℝ)+1) ∧
    ∀ i,0 < i → i<k+1 → 2*y≤run x i := by
  induction k generalizing y with
  | zero =>
    rw [pow_one] at h
    refine ⟨?_,?_,?_,by intro i l u;omega⟩
    · rw [run,run];unfold T;rw [if_neg (by omega : ¬x%2=0)];omega
    · simp [odds,run,e]
    simp [toll,run,e]
  | succ k ih =>
    rw [pow_succ,mul_assoc] at h
    obtain ⟨m,d,w,s⟩ := ih (y:=2*y) h
    refine ⟨?_,?_,?_,?_⟩
    · rw [run,m];unfold T;rw [if_pos (by omega : 2*y%2=0)];omega
    · rw [odds,m,d];omega
    · unfold toll at *
      rw [sum_range_succ,w,m,if_pos (by omega : 2*y%2=0),add_zero]
    intro i l u
    by_cases t : i=k+1
    · rw [t,m]
    have := s i l (by omega)
    omega

theorem join (x k t : ℕ) : toll x (k+t)=toll x k+toll (run x k) t := by
  unfold toll
  rw [sum_range_add]
  simp only [shifted]

def RealPath (n z A x d : ℕ) :=
  d≤3 ∧ x%3≠0 ∧ (0<A → x%2=1) ∧ Landing (2^height n) x z (4*A+d) ∧
  odds x (4*A+d)=A ∧
  2^(4*A+d)*(z-1)+2^d*3^A ≤ 3^A*x ∧
  (z:ℝ)*toll x (4*A+d) ≤ 1-1/2^A

theorem grow {A d : ℕ} (u : 2≤z) (p : 0<A)
    (q : 2^(4*A+d)*(z-1)+2^d*3^A≤3^A*x) : 2^A*z≤x := by
  have h : (3:ℕ)^A*2^A*2≤2^(4*A+d) := by
    rw [←mul_pow]
    have e := Nat.pow_le_pow_left (by decide : 3*2≤2^3) A
    rw [←pow_mul] at e
    exact (Nat.mul_le_mul_right _ e).trans (by rw [←pow_succ];exact Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^A)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_left _ (by omega : z≤2*(z-1))).trans
    (by rw [←mul_assoc];exact (Nat.mul_le_mul_right _ h).trans ((Nat.le_add_right ..).trans q))
theorem construct (h : 2≤z) (v : 2^height n<2*z) (w : z≤2^height n)
    (r : z%3≠0) (A : ℕ) : ∃ x d, RealPath n z A x d := by
  induction A with
  | zero =>
    refine ⟨z,0,by decide,r,by omega,⟨rfl,w,by simp⟩,rfl,by simp;omega,by simp [toll]⟩
  | succ A ih =>
    obtain ⟨y,d,D,Y,_,L,E,G,U⟩ := ih
    obtain ⟨k,x,p,q,r,o,m,e⟩ := choose y d Y D
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    change 3*x+1=2^(b+1)*y at e
    obtain ⟨f,l,c,s⟩ := front o e
    let i := b+1+d-4
    have he : b+1+d=4+i := by unfold i;omega
    have hy : 2^height n < 2*y := by
      by_cases e0 : 4*A+d=0
      · have a := L.1
        rw [e0,run] at a;omega
      have a := L.2.2 0 (by omega)
      rw [run] at a;omega
    have eq : 4*(A+1)+i=b+1+(4*A+d) := by omega
    have H : 2^(4*(A+1)+i)*(z-1)+2^i*3^(A+1)≤3^(A+1)*x := by
      have g := Nat.mul_le_mul_left (2^(b+1)) G
      rw [mul_add,←mul_assoc,←pow_add,←mul_assoc _ (2^d),←pow_add,he] at g
      rw [pow_add 2 4 i] at g
      have u := Nat.le_mul_of_pos_left (3^A) (Nat.two_pow_pos i)
      rw [eq,pow_succ]
      rw [show (2:ℕ)^4=16 by decide] at g
      linarith only [g,u,congrArg (fun q => 3^A*q) e,Nat.zero_le (3^A)]
    have size := grow h (by omega : 0<A+1) H
    have y0 : 2^height n < x :=
      v.trans_le ((Nat.mul_le_mul_right z (Nat.pow_le_pow_right (n:=2) (by decide)
        (show 1≤A+1 by omega))).trans size)
    refine ⟨x,i,by omega,m,fun _ => o,?_,?_,H,?_⟩
    · rw [eq]
      refine ⟨by rw [shifted,f,L.1],w,?_⟩
      intro j J
      by_cases B : j<b+1
      · rcases Nat.eq_zero_or_pos j with rfl|j0
        · exact y0
        exact hy.trans_le (s j j0 B)
      rw [show j=b+1+(j-(b+1)) by omega,shifted,f]
      exact L.2.2 _ (by omega)
    · rw [eq,ChargeLanding.splitOdds,l,f,E,add_comm]
    rw [eq,join,c,f,mul_add]
    have g : (z:ℝ)*(1/(3*x+1:ℝ)) ≤ 1/(2:ℝ)^(A+1) := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      have x0 : (2:ℝ)^(A+1)*z≤x := by exact_mod_cast size
      linarith only [x0,Nat.cast_nonneg (α:=ℝ) x]
    have j : 1/(2:ℝ)^A=2*(1/(2:ℝ)^(A+1)) := by rw [pow_succ];field_simp
    linarith only [g,U,j]
#print axioms construct
#print axioms choose
#print axioms front
#print axioms grow
end
end StripPoolExtend
