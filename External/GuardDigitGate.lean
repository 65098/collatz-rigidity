-- Lean 4.30.0-rc2. Actual ratios at a common gate, with no labels for absolute odd counts.
import GuardDigitOdd
import StripGateClock
namespace GuardDigitGate
open GuardDigitOdd GuardDigitIndex GuardMassReduce GuardMassDigit GuardMissEnergy
open StripGateClock IslandPortDigitLong GuardBloomCost GuardSourceTower ForestSmallFraction
open Clock24 FloorVisits CrossScale Finset Classical Filter
noncomputable section
def diffs (j : ℕ) := ((range (6*j+1)).image (fun t => (t,0))) ∪
  ((range (6*j+1)).image (fun t => (0,t)))
theorem size (j : ℕ) : (diffs j).card≤12*j+2 := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_range];omega
def seen (d j L y : ℕ) (Z : Finset ℝ) :=
  ∀ z v i t, Landing L (value d j y) z i → Landing L y v t → ∃ a∈Z, (v:ℝ)=a*z
def ready (j : ℕ) := 1000000≤j ∧ StripGateClock.gap j+2≤j/40
theorem useGate {d j b y : ℕ} (a : ready j) (g : ready (j-d))
    (r : j/20≤b) (w : b≤(j-d)/10)
    (p : y∈Good j) (q : value d j y∈Good (j-d))
    {Z : Finset ℝ} (h : seen d j (2^b) y Z) :
    covered d j (2^b) y Z (diffs j) := by
  obtain ⟨i,z,e,l,u,_⟩ := work g.1 g.2 (by omega) w q
  obtain ⟨t,v,f,m,n,_⟩ := work a.1 a.2 r (by omega) p
  obtain ⟨x,k,y0⟩ := h z v i t e f
  have l1 := Competition.oddsBound (value d j y) i
  have l2 := Competition.oddsBound y t
  let s := odds (value d j y) i
  let o := odds y t
  change s ≤ i at l1
  change o≤t at l2
  rcases le_total o s with b|b
  · refine ⟨x,k,(s-o,0),mem_union_left _ (mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩),
      z,v,i,t,e,f,y0,?_⟩
    change s+0=o+(s-o);omega
  refine ⟨x,k,(0,o-s),mem_union_right _ (mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩),
      z,v,i,t,e,f,y0,?_⟩
  change s+(o-s)=o+0;omega

set_option maxRecDepth 8192 in
theorem relative : ∃ C : ℝ, 0<C ∧ ∀ {P U : Family} (_ : ∀ j,P j⊆DepthPool.pool j)
    (_ : ∀ j, P j⊆Good j) {d j b r : ℕ} (_ : 0<d) (_ : d≤j/4)
    (_ : ready j) (_ : ready (j-d)) (_ : j/20≤r) (_ : r≤(j-d)/10)
    {Z : Finset ℝ}, (∀ y∈U j, y∈word (pair P d) d b j ∧ seen d j (2^r) y Z) →
    2^(d+j/4096)*fraction U j ≤ C*Z.card*(12*j+2) := by
  obtain ⟨C,c,h⟩ := GuardDigitOdd.relative
  refine ⟨C,c,?_⟩
  intro P U s t d j b r v e a g l f Z u
  have n := a.1
  have y : StripLandingCell.floor (j/4096+5)≤2^r := by
    unfold StripLandingCell.floor StripLandingTail.level
    have o : 9*(16*(j/4096+5+18)) ≤ r := by clear * - n l; omega
    exact Nat.pow_le_pow_right (by decide) o
  apply le_trans (h (U:=U) s (b:=b) (Z:=Z) (G:=diffs j) v (by omega) y ?_)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast size j) (by positivity)
  intro x m
  obtain ⟨k,w⟩ := u x m
  obtain ⟨p,_,q⟩ := mem_filter.mp (mem_filter.mp k).1
  exact ⟨k,useGate a g l f (t j p) (t _ q) w⟩
#print axioms useGate
#print axioms relative
end
end GuardDigitGate
