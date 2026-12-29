-- Lean 4.30.0-rc2. Quotient out all powers of two, including arbitrary time shifts.
import GuardDigitIndex
namespace GuardDigitPhase
open GuardDigitRatio GuardDigitIndex GuardMassDigit GuardMassReduce GuardMissEnergy
open ForestSmallFraction GuardBloomCost IslandPortDigitLong Finset Classical
noncomputable section
def Dyadic (r a : ℝ) := ∃ n m : ℕ, 2^n*r=2^m*a
def band (d : ℕ) (r : ℝ) := (2:ℝ)^d ≤ 4*r ∧ r≤4*2^d
def phase (d j L y : ℕ) (a : ℝ) := ∃ r, tag d j L y r ∧ Dyadic r a
theorem bounds {P : Family} (s : ∀ i,P i⊆DepthPool.pool i) {d j y w L : ℕ} {r : ℝ}
    (p : y∈pair P d j) (l : StripLandingCell.floor (w+5)≤L) (t : tag d j L y r) : band d r := by
  obtain ⟨u,h,k⟩ := mem_filter.mp p
  let x := value d j y
  have a : x≤y := Nat.mod_le _ _
  obtain ⟨z,v,i,n,m,e,b⟩ := t
  change FloorVisits.Landing L (x+(y-x)) v n at e
  change GuardDigitRatio.norm (x+(y-x)) n = r*GuardDigitRatio.norm x i at b
  rw [Nat.add_sub_of_le a] at e b
  have g {w x z i : ℕ} (q : FloorVisits.Landing L x z i) (l : StripLandingCell.floor (w+5)≤L) :
      (x:ℝ)≤GuardDigitRatio.norm x i ∧ GuardDigitRatio.norm x i≤2*x := by
    obtain ⟨t,f⟩ := normBounds l q
    have a : 1≤scale w := one_le_pow₀ (by norm_num)
    exact ⟨t,le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) x)]) (by linarith : 0<scale w)⟩
  have bx : (2:ℝ)^(j-d)≤x := by exact_mod_cast (source (s _ k)).1
  have ax : (x:ℝ)<2^(j-d+1) := by exact_mod_cast mem_range.mp (fitsPool _ (s _ k))
  have by0 : (2:ℝ)^j≤y := by exact_mod_cast (source (s _ u)).1
  have ay : (y:ℝ)<2^(j+1) := by exact_mod_cast mem_range.mp (fitsPool _ (s _ u))
  obtain ⟨ex,hx⟩ := g m l
  obtain ⟨ey,hy⟩ := g e l
  change (x:ℝ)≤GuardDigitRatio.norm x i at ex
  change GuardDigitRatio.norm x i≤2*x at hx
  rw [b] at ey hy
  rw [pow_succ] at ax ay
  have pos : 0<GuardDigitRatio.norm x i := lt_of_lt_of_le (by positivity : 0<(2:ℝ)^(j-d)) (bx.trans ex)
  have f : (2:ℝ)^d*2^(j-d)=2^j := by rw [← pow_add,Nat.add_sub_of_le h]
  constructor
  · apply le_of_mul_le_mul_right _ pos
    linarith only [mul_le_mul_of_nonneg_left (show GuardDigitRatio.norm x i≤4*2^(j-d) by linarith)
      (by positivity : (0:ℝ)≤2^d),ey,by0,f]
  apply le_of_mul_le_mul_right _ pos
  linarith only [mul_le_mul_of_nonneg_left (bx.trans ex) (by positivity : (0:ℝ)≤2^d),hy,ay,f]

theorem shift {d : ℕ} {r t : ℝ} (p : band d r) (q : band d t)
    {n m : ℕ} (e : (2:ℝ)^n*r=2^m*t) (l : n≤m) :
    ∃ k∈range 5,r=2^k*t := by
  have a : r=2^(m-n)*t := by
    apply mul_left_cancel₀ (show (2:ℝ)^n≠0 by positivity)
    rw [e,← mul_assoc,← pow_add,Nat.add_sub_of_le l]
  refine ⟨m-n,mem_range.mpr ?_,a⟩
  by_contra! b
  have v : (32:ℝ)≤2^(m-n) := by
    exact (by norm_num : (32:ℝ)≤2^5).trans (pow_le_pow_right₀ (by norm_num) b)
  have z : 0<(2:ℝ)^d := by positivity
  linarith only [a,p.2,q.1,z,mul_le_mul_of_nonneg_right v (by linarith [q.1] : 0≤t)]
theorem list (d : ℕ) (a : ℝ) : ∃ Z : Finset ℝ,Z.card≤10 ∧ ∀ r,band d r → Dyadic r a → r∈Z := by
  by_cases b : ∃ t,band d t ∧ Dyadic t a
  · obtain ⟨t,q,n,m,e⟩ := b
    refine ⟨(range 5).image (fun k => 2^k*t) ∪ (range 5).image (fun k => t/2^k),
      (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by decide)),?_⟩
    rintro r p ⟨u,v,h⟩
    have f : (2:ℝ)^(m+u)*r=2^(v+n)*t := by
      rw [pow_add,pow_add,mul_assoc,h,mul_assoc,e];ring
    rcases le_total (m+u) (v+n) with z|z
    · obtain ⟨k,l,y⟩ := shift p q f z
      exact mem_union_left _ (mem_image.mpr ⟨k,l,y.symm⟩)
    obtain ⟨k,l,y⟩ := shift q p f.symm z
    exact mem_union_right _ (mem_image.mpr ⟨k,l,by rw [y,mul_div_cancel_left₀ _ (by positivity)]⟩)
  exact ⟨∅,by simp,fun r p t => (b ⟨r,p,t⟩).elim⟩
theorem relative : ∃ C : ℝ, 0<C ∧ ∀ {P U : Family} (_ : ∀ j,P j⊆DepthPool.pool j)
    {d j w b L : ℕ} (_ : 0<d) (_ : d+w≤j/2) (_ : StripLandingCell.floor (w+5)≤L)
    {Z : Finset ℝ}, (∀ y∈U j, y∈word (pair P d) d b j ∧ ∃ r∈Z, phase d j L y r) →
    2^(d+w)*fraction U j ≤ C*Z.card := by
  obtain ⟨C,c,h⟩ := GuardDigitIndex.relative
  refine ⟨C*10,by positivity,?_⟩
  intro P U s d j w b L p a l Z u
  choose F g using list d
  have k : ((Z.biUnion F).card:ℝ) ≤ Z.card*(10:ℝ) := by
    exact_mod_cast (card_biUnion_le.trans
      ((sum_le_card_nsmul _ _ 10 (fun r _ => (g r).1)).trans_eq (smul_eq_mul ..)))
  apply le_trans (h (U:=U) s (b:=b) (Z:=Z.biUnion F) p a l ?_)
  · exact (mul_le_mul_of_nonneg_left k c.le).trans_eq (by ring)
  intro y m
  obtain ⟨e,r,i,t,v,z⟩ := u y m
  exact ⟨e,t,mem_biUnion.mpr ⟨r,i,(g r).2 _ (bounds s (mem_filter.mp e).1 l v) z⟩,v⟩
#print axioms bounds
#print axioms relative
end
end GuardDigitPhase
