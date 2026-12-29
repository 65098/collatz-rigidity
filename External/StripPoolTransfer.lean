-- Lean 4.30.0-rc2. The effect of changing the two suffixes on a narrow-window test.
import StripPoolSeam
namespace StripPoolTransfer
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
variable {n K x y z v t u r s p q : ℕ}
open StripPoolSeam
variable {l m a : ℕ}

def chip (n : ℕ) := 2^(height n-(g n-10)+2-early n)
def almost (n : ℕ) := 4*prec n-chip n
theorem chipEq (a0 : 2^128≤n) :
    0<chip n ∧ 2^early n*chip n=4*prec n ∧ 0<almost n ∧ almost n+chip n=4*prec n := by
  have := (StripPoolRates.room a0).1
  have eq : 2^early n*chip n=4*prec n := by
    unfold chip StripPoolClock.early prec StripPreSpan.g
    rw [←pow_add,Nat.add_sub_of_le (by omega : height n / 400 ≤ height n - (height n / 200 - 10) + 2),pow_add,mul_comm]
    rfl
  have p : 0<chip n := Nat.two_pow_pos _
  have q : 2≤2^early n := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤early n by unfold StripPoolClock.early;omega)
  have := Nat.mul_le_mul_right (chip n) q
  unfold almost
  exact ⟨p,eq,by omega,by omega⟩

theorem extra (a0 : 2^128≤n) (Z : z∈shell n) (V : v∈shell n) :
    2^early n*(4*prec n*(2*M n)) ≤ min z v := by
  have b := (limits a0).1
  have h := Nat.mul_le_mul_left (2^early n) (Nat.mul_le_mul_left (4*prec n) (show 2*M n≤horizon n by omega))
  rw [mul_assoc 4 (prec n) (horizon n)] at h
  exact (h.trans (StripPoolMotion.spare a0)).trans (le_min (mem_Ioc.mp Z).1.le (mem_Ioc.mp V).1.le)

theorem widen {c H b D w T : ℕ}
    (c0 : 0<c) (H0 : 0<H) (e : H*c=p) (p0 : q+c=p) (A : a≤T) (B : b≤T)
    (g : H*(p*(2*T))≤w) (d : p*D≤w+p*a) :
    q*D+(q+1)*b≤w := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤H from H0)
  have k := Nat.mul_le_mul_left r d
  have i := Nat.mul_le_mul_left (1+r) (Nat.mul_le_mul_left p (by omega : a+b≤2*T))
  have j := Nat.mul_le_mul_left (1+r) (Nat.mul_le_mul_right b (show q+1≤p by omega))
  have eq : (1+r)*q = r*p := by
    have v := congrArg (fun z : ℕ => (1+r)*z) p0
    dsimp at v
    linarith only [e,v]
  apply Nat.le_of_mul_le_mul_left _ (show 0<1+r by omega)
  rw [mul_add (1+r),←mul_assoc (1+r) q,eq,mul_assoc r p]
  linarith only [k,i,g,j,Nat.zero_le (p*a)]

theorem enough (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (A : odds x t=a) (B : odds y u=a) (E : t+l=u+m) (h : K*distance z v+(K+1)*a≤min z v) :
    Close (K) (2^l*x) (2^m*y) := by
  constructor
  · apply back L R A B E
    have y0 := h.trans (min_le_right ..)
    have c := Nat.mul_le_mul_left (K) (show z≤v+distance z v by unfold distance;omega)
    linarith only [y0,c]
  apply back R L B A E.symm
  have y0 := h.trans (min_le_left ..)
  have c := Nat.mul_le_mul_left (K) (show v≤z+distance z v by unfold distance;omega)
  linarith only [y0,c]

theorem transfer {x' y' : ℕ} (a0 : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (c : u≤M n) (E : odds x t=odds y u)
    (lo : z+rad n<2^height n) (hi : v+rad n<2^height n)
    (h : Close (4*prec n) (2^l*x) (2^m*y))
    (L' : Landing (2^height n) x' z r) (R' : Landing (2^height n) y' v s)
    (b' : r≤M n) (c' : s≤M n) (E' : odds x' r=odds y' s) :
    Close (almost n) (2^(M n-r)*x') (2^(M n-s)*y') := by
  obtain ⟨u0,eq,_,rest⟩ := chipEq a0
  have d := outer a0 Z V L R b c rfl E.symm lo hi h
  apply enough L' R' rfl E'.symm (by omega)
  exact widen u0 (Nat.two_pow_pos _) eq rest ((ForestGateFiber.oddCount x t).trans b)
    ((ForestGateFiber.oddCount x' r).trans b') (extra a0 Z V) d

theorem gap (a0 : 2^128≤n) (Z : z∈shell n) (A : a≤M n) (h : Outer n a z v) :
    4*distance z v ≤ rad n + 4*a ∧ ¬StripPoolSample.Apart n z v := by
  have room := (StripPoolRates.room a0).1
  have p : 0<prec n := Nat.two_pow_pos _
  have k : prec n*rad n=2^height n := by
    unfold prec rad StripPreSpan.g
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have h0 : min z v ≤ prec n*rad n := k.symm ▸ (min_le_left z v).trans (mem_Ioc.mp Z).2
  unfold Outer at h
  have d : 4*distance z v ≤ rad n + 4*a := by
    apply Nat.le_of_mul_le_mul_left _ p
    linarith only [h,h0]
  have g0 : horizon n≤rad n := by
    unfold horizon rad speed StripPreSpan.g
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have d0 : rad n<tol n := by
    unfold tol rad StripPreSpan.g
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have := (limits a0).1
  refine ⟨d,?_⟩
  unfold distance at d
  unfold StripPoolSample.Apart StripFuzzySpan.Around
  omega

#print axioms gap
#print axioms chipEq
#print axioms transfer
end
end StripPoolTransfer
