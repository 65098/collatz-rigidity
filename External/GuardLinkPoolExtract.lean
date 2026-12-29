-- Lean 4.30.0-rc2. Apply to IslandPortRatioPoolJoint.alignment without a common left pivot.
import GuardLinkPoolOrder
namespace GuardLinkPoolExtract
open GuardLinkPoolPhase GuardLinkPoolOrder ForestPoolPairs GuardDualSlope IslandPortRatioPoolWord
open IslandPortRatioPoolMatch IslandPortRatioPoolJoint IslandPortRatioPalette IslandPortRatioRelay
open ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ} {V : Finset ℕ} {f : ℕ → Pair n}
def fee (n r : ℕ) := 2^((n+1)*2*r*r)
def Uniform (f : ℕ → Pair n) (V : Finset ℕ) (r : ℕ) :=
  ∃ E : Finset ℕ, E.card=r ∧ ∃ i : ℕ → ℕ → ℕ,
    (∀ x∈V,Set.InjOn (i x) E ∧ ∀ y∈E,i x y∈rows (f x)) ∧
    ∀ x∈V,∀ z∈V,∀ y∈E,∀ w∈E,∀ j b,
      let P := f x
      let Q := f z
      let d := ((baseX P (i x y):ℤ)-baseX Q (i z y))-((baseX P (i x w):ℤ)-baseX Q (i z w))
      value P j b (i x y)=value Q j b (i z y) ∧
      disp P j b (i x y) (i x w)/(m P j b:ℤ)=disp Q j b (i z y) (i z w)/(m Q j b:ℤ) ∧
      (a P j b:ℤ)*|d| < m P j b
theorem extract {r s : ℕ} (h : alignment f V r) (p : ∀ x∈V,real (f x))
    (k : ∀ x∈V,∀ z∈V,key (f x)=key (f z)) (l : fee n r*s<V.card) :
    ∃ W⊆V,s<W.card ∧ Uniform f W r := by
  obtain ⟨E,e,i,v,t⟩ := h
  let T := Col n × Bool × ↥E × ↥E
  let label : ℕ → T → Bool := fun x u =>
    order (f x) u.1 u.2.1 (i x u.2.2.1) (i x u.2.2.2)
  let B := (univ : Finset (T → Bool))
  have count : B.card=fee n r := by
    simp [B,T,fee,Col,e,mul_assoc]
  have ex : ∃ y∈B,s<(V.filter fun x => label x=y).card := by
    by_contra! H
    apply l.not_ge
    rw [←count]
    calc
      V.card≤(B.biUnion fun y => V.filter fun x => label x=y).card :=
        card_le_card (fun x q => mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨q,rfl⟩⟩)
      _ ≤ _ := card_biUnion_le.trans (by rw [←smul_eq_mul,←sum_const];exact sum_le_sum H)
  obtain ⟨o,_,u⟩ := ex
  refine ⟨_,filter_subset ..,u,E,e,i,fun x q => v x (mem_filter.mp q).1,?_⟩
  intro x q z d y Y w W j b P Q l0
  obtain ⟨X,g⟩ := mem_filter.mp q
  obtain ⟨Z,g'⟩ := mem_filter.mp d
  have A (y) (y0 : y∈E) : value (f x) j b (i x y)=value (f z) j b (i z y) := by
    cases b
    · exact (t x X z Z y y0 j).1
    exact (t x X z Z y y0 j).2
  exact ⟨A y Y,GuardLinkPoolOrder.compare (p x X) (p z Z) (k x X z Z)
    ((v x X).2 y Y) ((v x X).2 w W) ((v z Z).2 y Y) ((v z Z).2 w W)
    (A y Y) (A w W) (congrFun (g.trans g'.symm) (j,b,⟨y,Y⟩,⟨w,W⟩))⟩
theorem room (a : 2^128≤n) {r : ℕ} (h : r≤24) :
    fee n r*2^((97-4*r)*height n/100)≤2^((98-4*r)*height n/100) := by
  have G := Nat.mul_le_mul (Nat.mul_le_mul_left ((n+1)*2) h) h
  have L : 100*((n+1)*2*24*24)≤height n := by
    unfold height
    have := Nat.mul_le_mul_right (n+1)
      ((by decide : 1152000≤5000^5).trans (Nat.pow_le_pow_left (by omega : 5000≤n+1) 5))
    rw [←pow_succ,show 5+1=6 from rfl] at this
    omega
  unfold fee
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 98-4*r=97-4*r+1 by omega,add_mul (97-4*r) 1,one_mul]
  omega
#print axioms extract
#print axioms room
end
end GuardLinkPoolExtract
