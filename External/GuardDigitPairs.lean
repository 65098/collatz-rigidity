-- Lean 4.30.0-rc2. Separate adaptive gates, approximate ratios.
import GuardDigitSpread
import GuardDigitForce
namespace GuardDigitPairs
open GuardDigitSharp GuardDigitGate GuardDigitOdd GuardDigitIndex GuardMassReduce GuardMassDigit
open StripGateClock StripGatePixel ForestSmallFraction GuardMissEnergy Clock24 CrossScale FloorVisits
open Finset Classical Filter GuardMassCube
noncomputable section
def survey (w d j y : ℕ) (Z : Finset ℝ) :=
  ∃ b f z v i t, valid (j-d) b (w+8) ∧ valid j f (w+8) ∧
    Landing (2^b) (value d j y) z i ∧ Landing (2^f) y v t ∧
    ∃ a∈Z, 0≤a ∧ near (prec w) v (a*z)
theorem relative : ∃ C : ℝ, 0<C ∧ ∀ {P U : Family} (_ : ∀ j,P j⊆DepthPool.pool j)
    (_ : ∀ j,P j⊆Good j) {d j b w : ℕ} (_ : 0<d) (_ : d+w≤j/2)
    {Z : Finset ℝ}, (∀ y∈U j, y∈word (pair P d) d b j ∧ survey w d j y Z) →
    2^(d+w)*fraction U j ≤ C*Z.card*(12*j+2) := by
  obtain ⟨C,c,h⟩ := GuardDigitSpread.relative
  refine ⟨C,c,?_⟩
  intro P U s g d j b w p l Z u
  apply le_trans (h (U:=U) s (b:=b) (Z:=labels Z (diffs j)) p l ?_)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ c.le
    exact_mod_cast (show (labels Z (diffs j)).card≤Z.card*(12*j+2) by
      exact card_image_le.trans ((card_product ..).le.trans (Nat.mul_le_mul_left _ (size j))))
  intro y e
  obtain ⟨r,B,F,z,v,i,t,m,n,a,q,A,k,pa,eq⟩ := u y e
  obtain ⟨y0,_,x0⟩ := mem_filter.mp (mem_filter.mp r).1
  have X := g _ x0
  have Y := g _ y0
  have l1 := (Competition.oddsBound (value d j y) i).trans (entry X m a).2.1
  have l2 := (Competition.oddsBound y t).trans (entry Y n q).2.1
  suffices ∃ K∈diffs j, odds (value d j y) i+K.2=odds y t+K.1 by
    obtain ⟨K,T,O⟩ := this
    exact ⟨r,_,mem_image.mpr ⟨(A,K),mem_product.mpr ⟨k,T⟩,rfl⟩,
      GuardDigitSharp.decode m n X Y a q pa eq O⟩
  let S := odds (value d j y) i
  let o := odds y t
  change S≤_ at l1
  change o≤_ at l2
  change ∃ K∈diffs j,S+K.2=o+K.1
  rcases le_total o S with b|b
  · exact ⟨(S-o,0),mem_union_left _ (mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩),
      by simp only;omega⟩
  exact ⟨(0,o-S),mem_union_right _ (mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩),
    by simp only;omega⟩
#print axioms relative
open GuardDigitForce
variable (P : Family)
def spread (T : Finset ℕ) (b j : ℕ) (δ : ℝ) :=
  ∀ a∈T, ∀ c∈T, a<c → ∀ r : ℕ, r≤j/10 →
    ∀ Z : Finset ℝ, (∀ y∈projected P T b a (j-a), survey r (c-a) (j-a) y Z) →
        δ*2^(c+r) ≤ Z.card*(12*(j:ℝ)+2)

theorem joint (s : ∀ j,P j⊆DepthPool.pool j) :
    ∃ B : ℝ, 0<B ∧ ∀ T b, ∀ᶠ j in atTop, GuardDigitPairs.spread P T b j (fraction (group P T b) j/B) := by
  obtain ⟨C,p,g⟩ := GuardDigitIndex.compare
  obtain ⟨D,e,h⟩ := GuardDigitPairs.relative

  refine ⟨C*D,by positivity,fun T b => ?_⟩
  filter_upwards [eventually_ge_atTop (5*T.sup id)] with j l
  intro a v c w t r u Z z
  have ac : a≤T.sup id := le_sup (f:=id) v
  have cc : c≤T.sup id := le_sup (f:=id) w
  have y : j-a-(c-a)=j-c := by omega
  have m := h (P:=clean P) (U:=projected P T b a)
    (fun i => inter_subset_left.trans (s i)) (fun _ => inter_subset_right)
    (d:=c-a) (j:=j-a) (w:=r) (by omega) (by omega) (Z:=Z)
    (b:=b/2^(T.sup id-c)%2^(c-a)) (fun _ v0 => ⟨pairAt P v w t (by omega) v0,z _ v0⟩)
  have k := lift P C p g (b:=b) v (j:=j) (by omega)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    show c+r=a+(c-a+r) by omega,pow_add]
  have d : 12*((j-a:ℕ):ℝ)+2≤12*(j:ℝ)+2 := by gcongr;exact Nat.sub_le _ _
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d
    (Nat.cast_nonneg (α:=ℝ) Z.card)) (by positivity : 0≤C*D))
  linarith only [mul_le_mul_of_nonneg_left k (by positivity : 0≤(2:ℝ)^(c-a+r)),
    mul_le_mul_of_nonneg_left m p.le]
theorem forced (s : ∀ j,P j⊆DepthPool.pool j) (p : ¬Small P) (W n : ℕ) :
    ∃ T, Cube W n T ∧ T.card=2^n ∧ ∃ b<2^(T.sup id), ∃ δ B : ℝ, 0<δ ∧ 0<B ∧
      (∀ᶠ j in atTop, δ < fraction (group P T b) j → GuardDigitPairs.spread P T b j (δ/B)) ∧
      ∃ᶠ q : ℕ in atTop, δ*q^2 <
        (((range (q^2)).filter fun j => δ < fraction (group P T b) j).card:ℝ) := by
  obtain ⟨T,h,t,b,o,δ,e,f⟩ := ForestCubeDensity.forced (clean P)
    (fun i => inter_subset_left.trans (s i)) (retain P s p) W n
  obtain ⟨B,c,g⟩ := GuardDigitPairs.joint P s
  refine ⟨T,h,t,b,o,δ,B,e,c,?_,f⟩
  filter_upwards [g T b] with j a
  intro q i m k u d r l Z z
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right q.le c.le)
    (by positivity)).trans (a i m k u d r l Z z)
#print axioms GuardDigitPairs.joint
#print axioms GuardDigitPairs.forced
end
end GuardDigitPairs
