-- Lean 4.30.0-rc2. A whole pivot row including all clocks and residues costs O(n²) bits.
import ForestPoolPairs
import IslandPortRatioDouble
namespace IslandPortRatioPalette
open ForestPoolPairs GuardLinkFan GuardDualTable StripTriStamp ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ}
abbrev Key (n : ℕ) := (Fin (n+1) × Fin (n+1) × Fin (n+1)) × (Fin (n+1) → ℕ × Tag)
def key (P : Pair n) : Key n :=
  let D := P.D P.v
  ((D.a,D.b,D.c),fun j => ((row P).h j, tag (row P) j))
def colors (n : ℕ) : Finset (Key n) :=
  univ ×ˢ Fintype.piFinset (fun _ => range ((n+2)^6+1) ×ˢ tags n)
theorem member {P : Pair n} (a : 2^128≤n) (p : real P) : key P∈colors n := by
  have g := p.1.2.2.2.2.2.2.1 P.v p.2.2
  have o : Ok (row P) := g.2.2.1.1
  apply mem_product.mpr
  refine ⟨mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro j
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (o.2 j).1.2),
    StripTriStamp.mem (by omega) o j⟩
theorem size (a : 2^128≤n) : (colors n).card≤2^(height n/200) := by
  let J := (n+2)^6
  have b : 0<J := by unfold J;positivity
  have z : radix n ≤ 48*J := by
    have t := Nat.log2_self_le (show 6*J≠0 by omega)
    change 2^((6*J).log2+1+2) ≤ _
    rw [pow_add,pow_succ];omega
  let d := 6*(n+2)+6
  have y : 48*J≤2^d := by
    have u := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    unfold d J;rw [pow_add,pow_mul'];omega
  have r : (tags n).card≤2^(7*d) := by
    simp only [tags,StripGateFixed.stamps,card_product,card_range]
    change ((6*J+1)*(6*J+1)*((6*J+1)*(6*J+1)))*(2*3*(radix n*radix n)) ≤ _
    have e : 6*J+1≤2^d := by omega
    have m := Nat.mul_le_mul e e
    have s := Nat.mul_le_mul (Nat.mul_le_mul m m)
      (Nat.mul_le_mul (show 2*3≤2^d by omega) (Nat.mul_le_mul (z.trans y) (z.trans y)))
    exact s.trans_eq (by rw [pow_mul'];ring)
  have u : (J+1)*(tags n).card≤2^(8*d) :=
    (Nat.mul_le_mul (show J+1≤2^d by omega) r).trans_eq (by rw [←pow_add];congr 1;omega)
  have p : n+1≤2^(n+1) := Nat.lt_two_pow_self.le
  have c : 3*(n+1)+8*d*(n+1)≤height n/200 := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<200),Nat.le_div_iff_mul_le (by decide : 0<10)]
    unfold d
    have l : 1000≤n := by omega
    clear a b y z r u p
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  simp only [colors,card_product,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_piFinset,card_range,prod_const]
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul p (Nat.mul_le_mul p p)) (Nat.pow_le_pow_left u _))
  rw [← pow_mul,←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms size
end
end IslandPortRatioPalette
