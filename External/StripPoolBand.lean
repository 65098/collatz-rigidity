-- Lean 4.30.0-rc2. One common record and one common shift bin across all terminal batches.
import StripPoolCross
namespace StripPoolBand
open ForestGateFamily ForestPoolPairs StripPoolBatches GuardDualStrip GuardPackShape
open IslandPortDigitAfter IslandPortRatioPoolWord Finset Classical
noncomputable section
variable {n : ℕ}
def precision (n : ℕ) := height n/20000
def bulk (n : ℕ) := 2^(944*height n/1000)
theorem prices (a : 2^128≤n) :
    precision n≤cut n ∧ extraFee n+(precision n+1)+944*height n/1000+1≤945*height n/1000 := by
  have c : clock ((n+2)^6) ≤ 6*(n+2)+3 := by
    apply (Nat.log2_lt (by positivity : 7*(n+2)^6≠0)).mpr
    rw [pow_add,pow_mul']
    have z := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have := Nat.pow_pos (show 0<n+2 by omega) (n:=6)
    omega
  have b : 2000*((n+2)^6-(n+1)^6 + 10 + (3*(6*(n+2)+3)+1)*(n+1)) ≤ height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 10000000≤n := by omega
    clear a c
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  have e := Nat.mul_le_mul_right (n+1) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 c) 1)
  constructor
  · unfold precision cut height;omega
  unfold precision extraFee width base;omega
theorem chooseKey {S : Finset ℕ} (a : 2^128≤n) (h : total n<S.card)
    (q : ℕ → GuardDualStrip.Key n) (f : ℕ → ℤ) (v : ∀ x∈S,|f x|<(2:ℤ)^cut n) :
    ∃ W⊆S,2*bulk n<W.card ∧ ∀ x∈W,∀ y∈W,q x=q y ∧
      (2:ℤ)^precision n*|f x-f y|<2^cut n := by
  let d := precision n
  let b := cut n
  let M := (2:ℤ)^(b-d)
  let t := fun x => ((f x+2^b)/M).toNat
  have l : d≤b := (prices a).1
  have H : 0<M := by unfold M;positivity
  have J : (2:ℤ)^d*M=2^b := by unfold M;rw [←pow_add,Nat.add_sub_of_le l]
  have eq (x) (p : x∈S) : (t x:ℤ)=(f x+2^b)/M :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by have := abs_lt.mp (v x p);unfold b;omega) H.le)
  have mem (x) (p : x∈S) : t x<2^(d+1) := by
    zify
    rw [eq x p,Int.ediv_lt_iff_lt_mul H,pow_succ,mul_right_comm,J]
    have := abs_lt.mp (v x p);unfold b;omega
  let tag := fun x => (q x,t x)
  let V := (univ : Finset (GuardDualStrip.Key n)) ×ˢ range (2^(d+1))
  have cost : V.card*(2*bulk n)<S.card := by
    apply lt_of_le_of_lt _ h
    unfold V;rw [card_product,card_univ,card_range]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (GuardDualStrip.price n))).trans
    rw [bulk,←pow_succ',←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := (prices a).2;unfold d;omega)
  have ex : ∃ c∈V,2*bulk n<(S.filter fun x => tag x=c).card := by
    by_contra! u
    have sub : S⊆V.biUnion (fun c => S.filter fun x => tag x=c) := fun x p =>
      mem_biUnion.mpr ⟨tag x,mem_product.mpr ⟨mem_univ _,mem_range.mpr (mem x p)⟩,mem_filter.mpr ⟨p,rfl⟩⟩
    apply cost.not_ge
    apply (card_le_card sub).trans
    exact card_biUnion_le.trans (by rw [←smul_eq_mul,←sum_const];exact sum_le_sum u)
  obtain ⟨c,_,u⟩ := ex
  refine ⟨_,filter_subset ..,u,?_⟩
  intro x p y r
  obtain ⟨v1,v2⟩ := Prod.mk.inj ((mem_filter.mp p).2.trans (mem_filter.mp r).2.symm)
  refine ⟨v1,?_⟩
  have z := eq x (mem_filter.mp p).1
  rw [v2,eq y (mem_filter.mp r).1] at z
  have g := Int.emod_add_mul_ediv (f x+2^b) M
  have k := Int.emod_add_mul_ediv (f y+2^b) M
  rw [z] at k
  have m1 := Int.emod_nonneg (f x+2^b) H.ne'
  have m2 := Int.emod_nonneg (f y+2^b) H.ne'
  have m3 := Int.emod_lt_of_pos (f x+2^b) H
  have m4 := Int.emod_lt_of_pos (f y+2^b) H
  exact (mul_lt_mul_of_pos_left (show |f x-f y|<M by rw [abs_lt];omega)
    (by positivity : (0:ℤ)<2^d)).trans_eq J
#print axioms prices
#print axioms chooseKey
end
end StripPoolBand
