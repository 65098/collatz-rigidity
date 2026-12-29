-- Lean 4.30.0-rc2. One landing, many real histories. Remove repeated even-only stretches.
import StripPoolScale
namespace StripPoolDepth
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
variable {n K x y z v t u r s p q : ℕ}
open StripPoolScale
variable {l m a b : ℕ}
theorem discrete (g : x<K) (c : Close K x y) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · have := Nat.mul_le_mul_left K (show x+1≤y from h)
    exfalso; linarith only [this,c.2,g]
  · exact h
  have := Nat.mul_le_mul_left K (show y+1≤x from h)
  exfalso; linarith only [this,c.1,g,h]

theorem lock (g : 3^a<K) (c : Close K (3^a*2^l) (2^m)) : a=0 ∧ l=m := by
  have p : l≤m := by
    by_contra! h
    have t : 2^m*2≤2^l := Nat.pow_le_pow_right (by decide : 0<2) h
    have b := t.trans (Nat.le_mul_of_pos_left _ (show 0<3^a by positivity))
    have k : 1<K := lt_of_le_of_lt (by exact Nat.pow_pos (by decide : 0<3) : 1≤3^a) g
    linarith only [Nat.mul_le_mul_left K b,c.1,Nat.mul_lt_mul_of_pos_right k (Nat.two_pow_pos m)]
  rw [show 2^m=2^l*2^(m-l) by rw [←pow_add,Nat.add_sub_of_le p],mul_comm (3^a)] at c
  have e := discrete g (cancel (Nat.two_pow_pos l) c)
  have u : m-l=0 := by
    by_contra! z
    obtain ⟨d,b⟩ := Nat.exists_eq_succ_of_ne_zero z
    have w := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=a)
    rw [e,b,pow_succ] at w
    obtain ⟨i,h⟩ := w
    omega
  rw [u,pow_zero] at e
  exact ⟨(Nat.pow_right_injective (by decide : 1<3)) (e.trans (pow_zero 3).symm),by omega⟩

theorem diff (p : a≤b) (g : 3^(b-a)<K)
    (c : Close K (3^b*2^l) (3^a*2^m)) : a=b ∧ l=m := by
  rw [show 3^b=3^a*3^(b-a) by rw [←pow_add,Nat.add_sub_of_le p],mul_assoc] at c
  have d := lock g (cancel (by positivity) c)
  exact ⟨by omega,d.2⟩

def band (n : ℕ) := height n/3+1
theorem small (a0 : 2^128≤n) (h : b<band n) : 3^b<prec n := by
  have := (StripPoolRates.room a0).1
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 3≤2^2) b)
  rw [←pow_mul]
  unfold prec StripPreSpan.g
  unfold band at h
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem rigid (a0 : 2^128≤n) (Z : z∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y z u)
    (d : t≤M n) (e : u≤M n) (h : Close (4*prec n) (2^l*x) (2^m*y))
    (p : odds x t≤odds y u) (s : odds y u-odds x t<band n) :
    odds x t=odds y u ∧ t+l=u+m := by
  have v := StripPoolScale.compare a0 Z Z L R d e h
  rw [mul_comm _ z,mul_comm _ z] at v
  exact diff p (small a0 s) (cancel (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp Z).1) v)
theorem capacity (a0 : 2^128≤n) : M n < 183*band n := by
  obtain ⟨h,b⟩ := StripPoolRates.room a0
  unfold IslandPortRatioPoolWord.bits IslandPortRatioPoolWord.cut at b
  unfold M band height
  unfold height at h b
  omega
#print axioms lock
#print axioms rigid
#print axioms capacity
end
end StripPoolDepth
