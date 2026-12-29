-- Lean 4.30.0-rc2. A first-landing ratio and an odd-step difference suffice for both clocks.
import GuardDigitPhase
namespace GuardDigitOdd
open GuardDigitRatio GuardDigitIndex GuardDigitPhase GuardMassReduce GuardMassDigit
open FloorVisits CrossScale Clock24 GuardMissEnergy ForestSmallFraction Finset Classical
noncomputable section
def Signed (d j L y : ℕ) (a : ℝ) (k : ℕ × ℕ) :=
  let x := value d j y
  ∃ z v i t, Landing L x z i ∧ Landing L y v t ∧ (v:ℝ)=a*z ∧
    odds x i+k.2=odds y t+k.1
theorem decode {d j L y : ℕ} {a : ℝ} {k : ℕ × ℕ} (p : Signed d j L y a k) :
    phase d j L y (a*3^k.1/3^k.2) := by
  let x := value d j y
  obtain ⟨z,v,i,t,m,n,e,h⟩ := p
  have g : x+(y-x)=y := Nat.add_sub_of_le (Nat.mod_le _ _)
  refine ⟨(2:ℝ)^t*(a*3^k.1/3^k.2)/2^i,?_,i,t,by field_simp⟩
  change Label L (y-x) x _
  refine ⟨z,v,i,t,m,by rw [g];exact n,?_⟩
  rw [g]
  have o : (3:ℝ)^odds x i*3^k.2=3^odds y t*3^k.1 := by rw [← pow_add,← pow_add,h]
  change run x i=z ∧ _ at m
  unfold GuardDigitRatio.norm OddCharge.top
  rw [m.1,n.1]
  push_cast
  rw [e]
  field_simp
  linear_combination a*(z:ℝ)*o
def labels (Z : Finset ℝ) (G : Finset (ℕ × ℕ)) :=
  (Z ×ˢ G).image (fun a => a.1*3^a.2.1/3^a.2.2)
def covered (d j L y : ℕ) (Z : Finset ℝ) (G : Finset (ℕ × ℕ)) :=
    ∃ a∈Z, ∃ k∈G, Signed d j L y a k
theorem relative : ∃ C : ℝ, 0<C ∧ ∀ {P U : Family} (_ : ∀ j,P j⊆DepthPool.pool j)
    {d j w b L : ℕ} (_ : 0<d) (_ : d+w≤j/2) (_ : StripLandingCell.floor (w+5)≤L)
    {Z : Finset ℝ} {G : Finset (ℕ × ℕ)},
    (∀ y∈U j, y∈word (pair P d) d b j ∧ covered d j L y Z G) →
    2^(d+w)*fraction U j ≤ C*Z.card*G.card := by
  obtain ⟨C,c,h⟩ := GuardDigitPhase.relative
  refine ⟨C,c,?_⟩
  intro P U s d j w b L p a l Z G u
  apply le_trans (h (U:=U) s (b:=b) (Z:=labels Z G) p a l ?_)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ c.le
    exact_mod_cast (show (labels Z G).card≤Z.card*G.card by rw [← card_product];exact card_image_le)
  intro y m
  obtain ⟨e,r,v,k,t,z⟩ := u y m
  exact ⟨e,_,mem_image.mpr ⟨(r,k),mem_product.mpr ⟨v,t⟩,rfl⟩,decode z⟩
#print axioms decode
#print axioms relative
end
end GuardDigitOdd
