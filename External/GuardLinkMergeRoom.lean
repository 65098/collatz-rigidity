-- Lean 4.30.0-rc2. The price of an entire vector of common destinations.
import GuardLinkMergeCode
namespace GuardLinkMergeRoom
open ForestGateFamily GuardDualTable GuardLinkMergeArm GuardLinkMergeCode
open Finset Classical
def fee (n : ℕ) := width n+(6*(n+2)+4)*(11*(n+1))
theorem algebra (w m c n : ℕ) (b : 2*m≤2^c) :
    2^w*(m^(5*(n+1))*(((2*m*(2*m*(2*m)))^2)^(n+1)))≤2^(w+c*(11*(n+1))) := by
  have u : m≤2^c := by omega
  rw [pow_add 2 w]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left u (5*(n+1)))
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul b (Nat.mul_le_mul b b)) 2) (n+1))).trans
  simp only [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by ring_nf;omega)

theorem price (n : ℕ) : Fintype.card (Key n) ≤ 2^fee n := by
  let c := 6*(n+2)+4
  have b : 2*M n ≤ 2^c := by
    unfold c M
    rw [pow_add,pow_mul',show (2:ℕ)^4=16 by decide]
    have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have z : 0<(2^(n+2):ℕ)^6 := by positivity
    omega
  have u : M n≤2^c := by omega
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,GuardDualSync.size]
  simp only [Slot,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,GuardDualSync.cost]
  exact algebra (width n) (M n) c n b

theorem room {n : ℕ} (a : 2^128≤n) (V : Finset ℕ)
    (h : StripPoolPolicy.count n*StripPoolPolicy.num n ≤ V.card+2^(987*height n/1000)+1) :
    Fintype.card (Key n)*2^(78*height n/1000)<V.card := by
  have g := (StripPoolRates.room a).1
  have w : 100000*((n+2)^6+1+(6*(n+2)+4)*(11*(n+1)))≤100001*(n+1)^6 := by
    have s : 10000000≤n := by omega
    clear a g h
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le s
    ring_nf;omega
  have e : fee n+78*height n/1000≤9885*height n/10000 := by
    have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
    unfold fee width cut low height at *
    omega
  have p := Nat.mul_le_mul_right (2^(78*height n/1000)) (price n)
  rw [←pow_add] at p
  by_contra! r
  have m := (r.trans p).trans (Nat.pow_le_pow_right (by decide : 0<2) e)
  have i : 2^(987*height n/1000)≤2^(9885*height n/10000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  unfold StripPoolPolicy.count StripPoolPolicy.num at h
  rw [←pow_add] at h
  have k : 2^(9885*height n/10000+2) ≤ 2^(52*height n/1000+937*height n/1000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add,show (2:ℕ)^2=4 by decide] at k
  have := Nat.two_pow_pos (9885*height n/10000)
  omega
#print axioms room
end GuardLinkMergeRoom
