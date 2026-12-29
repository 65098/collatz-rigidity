import OddVisitHeavy
namespace OddVisitLanding
open Finset Classical PortResidualBand PortResidualSpan PortResidualSum
open OddVisitBlock OddVisitHeavy DensityDescent DensityFast LandingTotal
noncomputable section
variable {n c H s : ℕ}

def depth (c n s : ℕ) := min (2*(n*n)) (2*s+clock c n)

def large (c n H : ℕ) := (bands c n).filter fun s =>
  1 ≤ 25392*(E c:ℝ)*n*LandingRefined.cost (depth c n s) H s

theorem layerCost (b : 2^40 ≤ s) (g : 2^(6*bits s) ≤ H) (d : ℕ) :
    ((layer d H s).card:ℝ)/3^s ≤ 18/((s:ℝ)+1)^4 + 2116*LandingRefined.cost d H s := by
  have z : (layer d H s).card = (fast d H s).card + (exceptional d H s).card :=
    (card_sdiff_add_card_eq_card (show exceptional d H s ⊆ layer d H s from filter_subset ..)).symm
  have a : ((exceptional d H s).card:ℝ)/3^s ≤ 6/((s:ℝ)+1)^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast small d H s
  rw [z,Nat.cast_add,add_div]
  have eq : 18/((s:ℝ)+1)^4 = 12/((s:ℝ)+1)^4 + 6/((s:ℝ)+1)^4 := by ring
  rw [eq]
  linarith only [a,LandingRefined.layer (d:=d) b g]

theorem included (a : 2^40+4+2*c+216*E c ≤ n) (big : HeightOK c n H) :
    heavy c n H ⊆ large c n H := by
  intro s S
  obtain ⟨j,u⟩ := mem_filter.mp S
  refine mem_filter.mpr ⟨j,?_⟩
  obtain ⟨_,d,D,h⟩ := mem_filter.mp j
  have q : 2*c*(2*(n*n)) ≤ clock c n * clock c n := by
    unfold clock
    nlinarith [Nat.zero_le (c*c*(n*n)), Nat.zero_le (c*(n*n))]
  have v : 2*n+clock c n ≤ n*n := by unfold clock;nlinarith
  have x := (mem_Icc.mp (centerRange h (mem_Icc.mp D).2 q)).2
  have y := (mem_Icc.mp D).1
  have w : n ≤ s := by omega
  have g := layerCost (by omega : 2^40 ≤ s) (big s j) (depth c n s)
  have fee : 12*(E c:ℝ)*n*(18/((s:ℝ)+1)^4) ≤ 1 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    have r : 216*(E c:ℝ) ≤ s+1 := by exact_mod_cast (by omega : 216*E c ≤ s+1)
    have t : (n:ℝ) ≤ s+1 := by exact_mod_cast (by omega : n ≤ s+1)
    have z := pow_le_pow_right₀ (by simp : (1:ℝ) ≤ s+1) (by decide : 2 ≤ 4)
    linarith only [z,mul_le_mul r t (by positivity) (by positivity)]
  change 1 ≤ 6*(E c:ℝ)*n*(((layer (depth c n s) H s).card:ℝ)/3^s) at u
  linarith only [u,fee,mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ E c*n)]

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ c L : ℕ, ∀ n > L, ∀ H, HeightOK c n H → n*n < 16*c*(large c n H).card := by
  obtain ⟨c,L,g⟩ := OddVisitHeavy.necessary bad
  refine ⟨c,L+2^40+4+2*c+216*E c,?_⟩
  intro n t H big
  exact (g n (by omega) H).trans_le
    (Nat.mul_le_mul_left _ (card_le_card (included (by omega) big)))

def Bound := ∀ c L : ℕ, ∃ n > L, ∃ H, HeightOK c n H ∧
    16*c*(large c n H).card ≤ n*n

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨c,L,f⟩ := necessary ⟨x,h,e⟩
  obtain ⟨n,N,H,g,b⟩ := p c L
  exact (f n N H g).not_ge b
#print axioms sufficient
end
end OddVisitLanding
