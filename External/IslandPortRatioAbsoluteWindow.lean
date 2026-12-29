-- Lean 4.30.0-rc2. All inverse paths of one landing at one odd level in a canonical finite window.
import IslandPortRatioAbsoluteSolo
namespace IslandPortRatioAbsoluteWindow
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolDynamic StripPoolVisit FloorVisits CrossScale Clock24 Finset Classical
noncomputable section
variable {n x y t u q z : ℕ}
def Join (n z q s : ℕ) :=
  ∃ x t, Landing (2^height n) x z t ∧ t≤M n ∧ odds x t=q ∧ s=2^(M n-t)*x
def win (n z q : ℕ) :=
  (range (2^(M n)*z+1)).filter (Join n z q)
theorem here (b : Landing (2^height n) x z t) (h : t≤M n) (e : odds x t=q) :
    2^(M n-t)*x∈win n z q := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),x,t,b,h,e,rfl⟩
  have a := OddCharge.ordered x t
  unfold OddCharge.base OddCharge.top at a
  rw [b.1] at a
  have r : x≤2^t*z := (Nat.le_mul_of_pos_left x (by positivity : 0<3^odds x t)).trans a
  exact (Nat.mul_le_mul_left _ r).trans (by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h])
theorem side (a : 2^128≤n) (Z : z∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y z u)
    (b : t≤M n) (c : u≤M n) (eq : odds x t=odds y u) :
    4*prec n*(2^(M n-t)*x)≤(4*prec n+1)*(2^(M n-u)*y) := by
  have high := StripPoolMotion.whole (p:=0) a Z R c (Nat.zero_le _)
  rw [Nat.add_zero] at high
  have k : 0<prec n := Nat.two_pow_pos _
  have r := loss (by omega : 1≤4*prec n) high
  have l := OddCharge.ordered x t
  unfold OddCharge.base OddCharge.top at l
  rw [eq,L.1] at l
  rw [R.1] at r
  have g := Nat.mul_le_mul_left (2^(M n-t)) l
  have d := Nat.mul_le_mul_left (2^(M n-u)) r
  rw [←mul_assoc _ (2^t),←pow_add,Nat.sub_add_cancel b] at g
  rw [mul_left_comm _ (4*prec n),←mul_assoc _ (2^u),←pow_add,Nat.sub_add_cancel c] at d
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds y u)
  linarith only [Nat.mul_le_mul_left (4*prec n) g,d]
theorem narrow (a : 2^128≤n) (Z : z∈shell n) (q : ℕ) : Narrow n (win n z q) := by
  intro i I j J
  obtain ⟨x,t,L,b,e,rfl⟩ := (mem_filter.mp I).2
  obtain ⟨y,u,R,c,f,rfl⟩ := (mem_filter.mp J).2
  exact ⟨side a Z L R b c (e.trans f.symm),side a Z R L c b (f.trans e.symm)⟩
theorem hit (b : Landing (2^height n) x z t) (h : t≤M n) (e : odds x t=q) :
    Hits n (win n z q) z q := ⟨x,t,M n-t,b,h,here b h e,e⟩
#print axioms narrow
#print axioms hit
end
end IslandPortRatioAbsoluteWindow
