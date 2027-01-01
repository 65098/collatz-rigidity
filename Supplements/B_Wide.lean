import GuardLinkTopResult
namespace BWide
open ForestGateFamily GuardDualTable GuardDualFuture StripNearTest
open FloorVisits CrossScale Clock24 GuardLinkTopWindow GuardLinkTopPair

/-- Read the timing comparison with only first landings and the two time caps.
Both start values are positive. Even the right landing is in the shell. -/
theorem missing_shell {n : ℕ} (a : 2^128 ≤ n) :
    ∃ x y z v t u l m : ℕ,
      0<x ∧ 0<y ∧ Landing (2^height n) x z t ∧ Landing (2^height n) y v u ∧
      t≤M n ∧ u≤M n ∧ Close (K n) (2^l*x) (2^m*y) ∧
      z∉shell n ∧ v∈shell n ∧ u+m<t+l ∧ odds x t < odds y u ∧
      v+margin n<2^height n := by
  have H := (StripPoolRates.room a).1
  let q := 2^(height n-2)
  have qpos : 0<q := Nat.two_pow_pos _
  have e : 2^height n = 4*q := by
    unfold q
    rw [show 4=(2:ℕ)^2 by decide, ←pow_add, Nat.add_sub_of_le (by omega : 2≤height n)]
  have e' : 2^(height n-1) = 2*q := by
    unfold q
    rw [←pow_succ',show height n-2+1=height n-1 by omega]
  have hK : K n ≤ 2^height n :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have mpos : 0 < (n+2)^6 := by positivity
  have hM : 2 ≤ M n := by unfold M;omega
  obtain ⟨_,_,cost,_,lim⟩ := scales a
  have hq : 2≤q := by
    have : 1≤height n-2 := by omega
    exact Nat.pow_le_pow_right (by decide : 0<2) this
  have r1 : run (4*q+1) 1 = 6*q+2 := by
    rw [run,run]; unfold T; split <;> omega
  have r2 : run (4*q+1) 2 = 3*q+1 := by
    rw [run,r1]; unfold T; split <;> omega
  refine ⟨1,4*q+1,1,3*q+1,0,2,height n,0,by omega,by omega,?_,?_,by omega,hM,?_,?_,?_,by omega,?_,?_⟩
  · exact ⟨rfl,by omega,fun j J => by omega⟩
  · refine ⟨r2,by omega,?_⟩
    intro j J
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · rw [run];omega
    · rw [r1];omega
  · rw [mul_one,pow_zero,one_mul,e]
    unfold Close
    constructor <;> simp only [mul_add,add_mul,one_mul,mul_one] <;> omega
  · rw [shell, Finset.mem_Ioc];omega
  · rw [shell, Finset.mem_Ioc];omega
  · rw [odds,odds,odds,odds,r1,run];omega
  · unfold margin;omega

theorem positive_shell {n x z t : ℕ} (a : 2^128≤n) (p : 0<t)
    (L : Landing (2^height n) x z t) : z ∈ shell n := by
  have H := (StripPoolRates.room a).1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  have low := L.2.2 j (Nat.lt_succ_self _)
  rw [show 2^height n=2*2^(height n-1) by
    rw [←pow_succ',Nat.sub_add_cancel (by omega)]] at low
  have e := L.1
  rw [run] at e
  exact Finset.mem_Ioc.mpr ⟨by unfold T at e;split at e <;> omega,L.2.1⟩

theorem repaired {n x y z v t u l m : ℕ} (a : 2^128≤n) (p : 0<t)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (h : Close (K n) (2^l*x) (2^m*y)) (e : u+m≤t+l) :
    odds y u ≤ odds x t :=
  timeOrder a (positive_shell a p L) L R b h e

#print axioms missing_shell
#print axioms positive_shell
#print axioms repaired
end BWide
