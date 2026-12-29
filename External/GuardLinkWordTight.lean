-- Lean 4.30.0-rc2. All fractional remainders move together on an exponentially large ordered family.
import GuardLinkWordBand
namespace GuardLinkWordTight
open GuardLinkWordBand GuardLinkPoolPhase ForestGateFamily ForestGateUniversal ForestPoolPairs
open IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioRelay
open GuardDualTable GuardDualSlope StripTriStamp Finset Classical Filter GateTest
open StripFuzzySpan StripPreSpan IslandPortRatioPoolSplit
noncomputable section
variable {n : ℕ} {P Q : Pair n}
def err (P Q : Pair n) (j : Col n) (b : Bool) (x y : ℕ) :=
  (rem0 P j b x:ℤ)-rem0 Q j b y
theorem line (p : real P) (q : real Q) (k : key P=key Q)
    {x y X Y} (s : x∈rows P) (t : y∈rows P) (S : X∈rows Q) (T : Y∈rows Q)
    {j : Col n} {b : Bool} (h : value P j b x=value Q j b X)
    (g : value P j b y=value Q j b Y) :
    err P Q j b x X-err P Q j b y Y=(a P j b:ℤ)*(delta P Q x X-delta P Q y Y) := by
  have K : tag (row P) j=tag (row Q) j := congrArg (fun c : Key n => (c.2 j).2) k
  have A : a P j b=a Q j b := by
    cases b
    · exact congrArg (fun v : Tag => 3^v.1.1.2) K
    exact congrArg (fun v : Tag => 3^v.1.2.2) K
  have M : m P j b=m Q j b := by
    cases b
    · exact congrArg (fun v : Tag => 2^v.1.1.1) K
    exact congrArg (fun v : Tag => 2^v.1.2.1) K
  have L := GuardLinkPoolPhase.identity p s t j b
  have R := GuardLinkPoolPhase.identity q S T j b
  unfold disp at L R
  rw [h,g] at L
  rw [←M,←A] at R
  unfold err delta
  linarith only [L,R]
theorem slope (h : 2^128≤n) (p : real P) (j : Col n) (b : Bool) :
    (a P j b:ℤ)*2^cut n≤m P j b := by
  have g := p.1.2.2.2.2.2.2.1 P.v p.2.2
  have d : Ok (row P) := g.2.2.1.1
  have t := (d.2 j).1.1
  have v : a P j b*2^(row P).h j≤m P j b*2^height n := by
    cases b
    · exact (ForestCoreSlope.left h d j).2
    exact (ForestCoreSlope.right h d j).2
  suffices z : a P j b*2^cut n≤m P j b by exact_mod_cast z
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (height n))
  rw [mul_assoc,←pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold cut height;omega))).trans v
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ P Q : Pair n, real P ∧ real Q ∧ key P=key Q ∧
      ¬Around P.v Q.v (tol n) ∧
      (∀ j b, (2:ℤ)^keep n < |(atCol P j b:ℤ)-atCol Q j b|) ∧
      ∃ W⊆words P∩words Q,2^(height n/4)<W.card ∧ ∃ x y : ℕ → ℕ,
      (∀ e∈W,x e∈rows P ∧ y e∈rows Q ∧ word (atRow P (x e))=e ∧ word (atRow Q (y e))=e ∧
        ∀ j b,value P j b (x e)=value Q j b (y e)) ∧
      let f := fun e => delta P Q (x e) (y e)
      (MonotoneOn f W ∨ AntitoneOn f W) ∧
      ∀ i∈W,∀ o∈W,∀ j b,
        let D := err P Q j b (x i) (y i)-err P Q j b (x o) (y o)
        D=(a P j b:ℤ)*(f i-f o) ∧ (2:ℤ)^(4*height n/10)*|D|<m P j b := by
  apply ((ForestWordPair.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨P,Q,p,q,k,e,u,g,s⟩,h⟩
  choose! x X y Y A B Z using g
  let f := fun i => delta P Q (x i) (y i)
  have H : 1000≤height n := by
    have := Nat.pow_le_pow_left (show 5000≤n+1 by omega) 6
    unfold height;omega
  have L : 4*height n/10≤cut n := by unfold cut height;omega
  have C : 2^(4*height n/10+1)*(2^(height n/4)*2^(height n/4))<(words P∩words Q).card := by
    rw [←pow_add,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans_lt u
  have M (i) (v : i∈words P∩words Q) : |f i|<(2:ℤ)^cut n :=
    window ((A i v).trans (B i v).symm)
  obtain ⟨W,t,l,r,b⟩ := thin M L C
  have R (i) (v : i∈W) (j) (c) : value P j c (x i)=value Q j c (y i) := by
    cases c
    · exact (Z i (t v) j).1
    exact (Z i (t v) j).2
  refine ⟨P,Q,p,q,k,e,s,W,t,l,x,y,fun i v => ⟨X i (t v),Y i (t v),A i (t v),B i (t v),R i v⟩,r,?_⟩
  intro i v o w j c
  have U := line p q k (X i (t v)) (X o (t w)) (Y i (t v)) (Y o (t w)) (R i v j c) (R o w j c)
  refine ⟨U,?_⟩
  dsimp only
  have AP : 0<(a P j c:ℤ) := by unfold a mult;split <;> positivity
  rw [U,abs_mul,abs_of_pos AP,mul_left_comm]
  exact (mul_lt_mul_of_pos_left (b i v o w) AP).trans_le (slope h p j c)
#print axioms forced
end
end GuardLinkWordTight
