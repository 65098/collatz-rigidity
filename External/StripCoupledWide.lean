-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledKey
import StripInterval
namespace StripCoupledWide
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripNoise StripMany
def X (j t : ℕ) := 2^(40000*j)+2^(4*j)*t
def pool (j : ℕ) := StripInterval.good (39996*j) (4*j) (2^(40000*j)) (2^(40000*j)+1)
theorem large (p : 2^48≤j) : 2^(39996*j)≤2*(pool j).card := by
  have k := StripInterval.weight (39996*j) (4*j) (2^(40000*j)) (2^(40000*j)+1)
  have h : (2:ℝ)≤((39996*j:ℕ):ℝ)+1 := by
    exact_mod_cast (by omega : 2≤39996*j+1)
  have u : (4:ℝ)/(((39996*j:ℕ):ℝ)+1)^6 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h 6]
  have r := (le_div_iff₀ (by positivity)).mp (show (1:ℝ)/2≤_ from (show (1:ℝ)/2≤
    1-4/(((39996*j:ℕ):ℝ)+1)^6 by linarith only [u]).trans k)
  have g : (2:ℝ)^(39996*j)≤2*(pool j).card := by unfold pool;linarith only [r]
  exact_mod_cast g

theorem room (p : 2^48≤j) : 40000*j+4<2^j := by
  have w : ∀ i≥256,40000*i+4<2^i := by
    intro i H
    induction i,H using Nat.le_induction with
    | base => decide
    | succ k l ih => rw [pow_succ];omega
  exact w j (by omega)

theorem slim (p : 2^48≤j) : 4*radius (39996*j)≤j := by
  have s : ∀ i≥48, 2^42*(i+1)≤2^i := by
    intro i H
    induction i,H using Nat.le_induction with
    | base => decide
    | succ k l ih => rw [pow_succ];omega
  let n := 39996*j
  have h : 0<n := by unfold n;omega
  have b : 48≤n.log2 := by
    have := Nat.lt_log2_self (n:=n)
    by_contra! m
    have w := Nat.pow_le_pow_right (by decide : 0<2) (show n.log2+1≤48 by omega)
    unfold n at *;omega
  have a := (s _ b).trans (Nat.log2_self_le h.ne')
  have v : 2^42*(n.log2+1)≤40000*j := by unfold n at *;omega
  have t := Nat.sqrt_le ((n+1)*(n.log2+1))
  have u : (n+1)*(n.log2+1) ≤ (40000*j)*(n.log2+1) :=
    Nat.mul_le_mul_right _ (by unfold n;omega)
  have m := Nat.mul_le_mul_left (40000*j) v
  change 4*(7*((Nat.sqrt ((n+1)*(n.log2+1)))+1))≤j
  by_contra! c
  let r := Nat.sqrt ((n+1)*(n.log2+1))
  have g : j≤32*r := by unfold r;omega
  have k := Nat.mul_le_mul g g
  unfold r at k
  linarith only [m,k,t,u,show 0<j*j by positivity]
theorem init (c : a≤1) (l : t<2^(39996*j)) :
    2^(40000*j)≤X j t+a ∧ X j t+a≤2^(40000*j)+2^(40000*j) ∧ odds (X j t+a) (4*j)≤2*j := by
  have p := Nat.mul_le_mul_left (2^(4*j)) (show t+1≤2^(39996*j) from l)
  rw [Nat.mul_succ,←pow_add,show 4*j+39996*j=40000*j by omega] at p
  have := Nat.two_pow_pos (4*j)
  unfold X
  refine ⟨by omega,by omega,?_⟩
  rw [show 2^(40000*j)+2^(4*j)*t+a=a+2^(4*j)*(2^(39996*j)+t) by
    rw [mul_add,←pow_add,show 4*j+39996*j=40000*j by omega];omega,(DeepFork.shadow ..).1]
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · rw [(ExplicitStart.zeroPair _).2];omega
  rw [show 4*j=2*(2*j) by omega,(ExplicitStart.onePair _).2]


theorem regular (s : t∈pool j) (c : a≤1) : Normal (39996*j) (4*j) (X j t+a) := by
  obtain ⟨_,l,r⟩ := StripInterval.normal s
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact l
  rw [X,add_right_comm]
  exact r

theorem balanced (p : 2^48≤j) (s : t∈pool j) (c : a≤1) (h : m≤40000*j) :
    8*odds (X j t+a) m≤4*m+16*j ∧ 4*m≤8*odds (X j t+a) m+17*j := by
  have l := (init c (StripInterval.normal s).1).2.2
  by_cases b : m≤4*j
  · have e := ChargeLanding.splitOdds (X j t+a) m (4*j-m)
    rw [Nat.add_sub_of_le b] at e
    omega
  have v := balance (regular s c) (by omega : m-4*j≤39996*j)
  rw [Nat.add_sub_of_le (by omega : 4*j≤m)] at v
  have := slim p
  omega

theorem last (p : 2^48≤j) (s : t∈pool j) (c : a≤1) :
    3^odds (X j t+a) (40000*j)≤2^(31720*j-2) := by
  have h := balance (regular s c) (le_refl (39996*j))
  rw [show 4*j+39996*j=40000*j by omega] at h
  have := (init c (StripInterval.normal s).1).2.2
  have := slim p
  apply (Nat.pow_le_pow_iff_left (by decide : 41≠0)).mp
  rw [←pow_mul,←pow_mul,mul_comm (odds _ _),pow_mul 3]
  apply (Nat.pow_le_pow_left (by decide : 3^41≤2^65) _).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms last
#print axioms large
#print axioms balanced
end
end StripCoupledWide
